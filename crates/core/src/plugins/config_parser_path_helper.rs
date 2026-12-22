//! Calls in a path expression: module-level path helpers and `process.cwd()`.

use std::cell::RefCell;
use std::ops::ControlFlow;

use oxc_ast::ast::*;
use oxc_semantic::{Scoping, SemanticBuilder};
use rustc_hash::FxHashMap;

use super::const_inline::{ProgramKey, program_key};
use super::{PathScope, expression_to_string, path_string_in};

/// Whether `call` is `process.cwd()`.
pub(super) fn is_process_cwd_call(call: &CallExpression<'_>) -> bool {
    matches!(&call.callee, Expression::StaticMemberExpression(member)
        if member.property.name == "cwd"
            && matches!(&member.object, Expression::Identifier(id) if id.name == "process"))
}

/// A module-level path helper of one program.
#[derive(Clone, Copy)]
enum HelperEntry {
    /// The helper has one value. `statement` is its index in the program body.
    /// `declarator` is its index in a variable declaration, and zero for a
    /// function declaration.
    Stable {
        statement: usize,
        declarator: usize,
    },
    Reassigned,
}

type HelperIndex = FxHashMap<String, HelperEntry>;

thread_local! {
    /// The helpers of the last program that [`local_helper_call_path`] read. A
    /// config can call helpers many times, so one read of the program serves
    /// all of the calls.
    static HELPERS: RefCell<Option<(ProgramKey, HelperIndex)>> = const { RefCell::new(None) };
}

/// The cache key includes arena addresses. Clear it before the arena is freed.
pub(super) fn clear_path_helpers() {
    HELPERS.set(None);
}

#[cfg(test)]
thread_local! {
    /// The number of helper indexes that this thread built.
    static HELPER_INDEX_BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The number of helper indexes that this thread built since the last call.
/// The count starts again at zero.
#[cfg(test)]
pub fn take_helper_index_builds() -> usize {
    HELPER_INDEX_BUILDS.replace(0)
}

/// Evaluate a call to a module-level path helper with one literal argument.
///
/// Configs often declare a small helper such as
/// `const p = (rel) => fileURLToPath(new URL(rel, import.meta.url))` and call
/// it as `p("./src/main.ts")`. The helper body is evaluated with its parameter
/// bound to the literal argument. The body can not call another helper.
///
/// `Break` holds the final result of the call. It is `None` for a helper that
/// the program assigns again, because its path is not known. `Continue` means
/// that the name is not a helper, or that the source does not show its path.
pub(super) fn local_helper_call_path(
    program: &Program,
    name: &str,
    call: &CallExpression,
) -> ControlFlow<Option<String>> {
    match find_helper(program, name) {
        Some(HelperEntry::Stable {
            statement,
            declarator,
        }) => program
            .body
            .get(statement)
            .and_then(|statement| declared_helper(statement, declarator))
            .and_then(|helper| helper.evaluate(call))
            .map_or(ControlFlow::Continue(()), |path| {
                ControlFlow::Break(Some(path))
            }),
        Some(HelperEntry::Reassigned) => ControlFlow::Break(None),
        None => ControlFlow::Continue(()),
    }
}

fn find_helper(program: &Program<'_>, name: &str) -> Option<HelperEntry> {
    let key = program_key(program);
    HELPERS.with_borrow_mut(|cached| {
        if cached
            .as_ref()
            .is_none_or(|(cached_key, _)| *cached_key != key)
        {
            *cached = Some((key, index_helpers(program)));
        }
        cached.as_ref()?.1.get(name).copied()
    })
}

fn index_helpers(program: &Program<'_>) -> HelperIndex {
    #[cfg(test)]
    HELPER_INDEX_BUILDS.set(HELPER_INDEX_BUILDS.get() + 1);
    let mut scoping = None;
    let mut index = HelperIndex::default();
    for (statement, node) in program.body.iter().enumerate() {
        for declarator in 0..declarator_count(node) {
            let Some(helper) = declared_helper(node, declarator) else {
                continue;
            };
            let scoping = scoping.get_or_insert_with(|| {
                SemanticBuilder::new()
                    .build(program)
                    .semantic
                    .into_scoping()
            });
            let entry = if has_one_value(scoping, helper.id) {
                HelperEntry::Stable {
                    statement,
                    declarator,
                }
            } else {
                HelperEntry::Reassigned
            };
            index.insert(helper.id.name.to_string(), entry);
        }
    }
    index
}

/// Whether the program declares `id` one time and never assigns to it. A
/// binding of the same name in an inner scope is a different symbol.
fn has_one_value(scoping: &Scoping, id: &BindingIdentifier<'_>) -> bool {
    id.symbol_id.get().is_some_and(|symbol| {
        !scoping.symbol_is_mutated(symbol) && scoping.symbol_redeclarations(symbol).is_empty()
    })
}

/// A function with one simple parameter and a body that only returns one
/// expression.
struct DeclaredHelper<'a> {
    id: &'a BindingIdentifier<'a>,
    param: &'a str,
    body: &'a Expression<'a>,
}

impl DeclaredHelper<'_> {
    fn evaluate(&self, call: &CallExpression) -> Option<String> {
        let [argument] = call.arguments.as_slice() else {
            return None;
        };
        let value = expression_to_string(argument.as_expression()?)?;
        path_string_in(
            self.body,
            PathScope::Param {
                name: self.param,
                value: &value,
            },
        )
    }
}

/// The function or variable declaration of a top-level statement, also when the
/// statement exports it.
enum TopLevelDeclaration<'a> {
    Function(&'a Function<'a>),
    Variables(&'a VariableDeclaration<'a>),
}

fn top_level_declaration<'a>(statement: &'a Statement<'a>) -> Option<TopLevelDeclaration<'a>> {
    match statement {
        Statement::FunctionDeclaration(func) => Some(TopLevelDeclaration::Function(func)),
        Statement::VariableDeclaration(variables) => {
            Some(TopLevelDeclaration::Variables(variables))
        }
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::FunctionDeclaration(func) => Some(TopLevelDeclaration::Function(func)),
            Declaration::VariableDeclaration(variables) => {
                Some(TopLevelDeclaration::Variables(variables))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The number of declarators of a top-level statement. A function declaration
/// counts as one.
fn declarator_count(statement: &Statement<'_>) -> usize {
    match top_level_declaration(statement) {
        Some(TopLevelDeclaration::Function(_)) => 1,
        Some(TopLevelDeclaration::Variables(variables)) => variables.declarations.len(),
        None => 0,
    }
}

/// The helper that declarator `declarator` of a top-level statement declares.
fn declared_helper<'a>(
    statement: &'a Statement<'a>,
    declarator: usize,
) -> Option<DeclaredHelper<'a>> {
    match top_level_declaration(statement)? {
        TopLevelDeclaration::Function(func) => {
            let (param, body) = function_helper_body(func)?;
            Some(DeclaredHelper {
                id: func.id.as_ref()?,
                param,
                body,
            })
        }
        TopLevelDeclaration::Variables(variables) => {
            variable_helper(variables.declarations.get(declarator)?)
        }
    }
}

fn variable_helper<'a>(declarator: &'a VariableDeclarator<'a>) -> Option<DeclaredHelper<'a>> {
    let BindingPattern::BindingIdentifier(id) = &declarator.id else {
        return None;
    };
    let (param, body) = match declarator.init.as_ref()?.without_parentheses() {
        Expression::ArrowFunctionExpression(arrow) => {
            let body = match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => single_returned_expression(body)?,
                body => body.as_expression()?,
            };
            (single_simple_param(&arrow.params)?, body)
        }
        Expression::FunctionExpression(func) => function_helper_body(func)?,
        _ => return None,
    };
    Some(DeclaredHelper { id, param, body })
}

fn function_helper_body<'a>(func: &'a Function<'a>) -> Option<(&'a str, &'a Expression<'a>)> {
    let param = single_simple_param(&func.params)?;
    let body = single_returned_expression(func.body.as_ref()?)?;
    Some((param, body))
}

fn single_simple_param<'a>(params: &'a FormalParameters<'a>) -> Option<&'a str> {
    let [param] = params.items.as_slice() else {
        return None;
    };
    if params.rest.is_some() || param.initializer.is_some() {
        return None;
    }
    match &param.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn single_returned_expression<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    match body.statements.as_slice() {
        [Statement::ReturnStatement(ret)] => ret.argument.as_ref(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::super::ParsedConfigAst;
    use super::take_helper_index_builds;

    /// One index serves every call, so the work stays linear in the size of
    /// the config.
    #[test]
    fn a_reassigned_helper_gives_no_path() {
        let calls = "fromHere('src/main.ts'), ".repeat(50);
        let source = format!(
            r"
            import path from 'node:path';

            let folder = (x) => path.join(import.meta.dirname, 'stale', x);
            folder = (x) => path.join(import.meta.dirname, 'real', x);
            let resolve = (x) => path.join(import.meta.dirname, 'stale', x);
            ({{ resolve }} = helpers);
            let fromHere = (x) => path.join(import.meta.dirname, x);
            const names = ['a'].map((fromHere) => {{ fromHere += 'b'; return fromHere; }});

            export default {{ input: [folder('a.ts'), resolve('b.ts'), {calls}] }};
            "
        );
        // A large source can parse on another thread, and the count is
        // thread-local, so the closure reads it.
        let (mut paths, builds) =
            ParsedConfigAst::with(&source, Path::new("/project/vite.config.ts"), |ast| {
                take_helper_index_builds();
                (ast.string_or_array(&["input"]), take_helper_index_builds())
            });
        assert_eq!(paths.len(), 50, "{paths:?}");
        paths.dedup();
        assert_eq!(paths, ["src/main.ts"]);
        assert_eq!(builds, 1);
    }
}
