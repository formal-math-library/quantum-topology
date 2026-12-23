import Mathlib.Computability.TuringMachine.Computable

/-!
# The step function of an oracle machine

An oracle machine is one of Mathlib's multi-stack machines `Turing.FinTM2` together with a query
stack `kq`, an answer stack `ka`, a query state `qs` and an answer state `as` (two labels).

* `Complexity.oracleStep`: its step function for a given oracle, a partial function from query
  words to answer words; a total oracle is the case without `none`. An answered query is one step
  from the query state to the answer state. A query word outside the domain of the oracle is not
  answered, and the step is then the ordinary step of the machine.
* `Complexity.strictOracleStep`: the step function of a machine that may ask only what its
  oracle answers: a query word outside the domain of the oracle blocks the run.
-/

namespace Complexity

open Turing

open Classical in
/-- One step of the stack machine `tm` with query stack `kq`, answer stack `ka` (which may be the
same stack), query state `qs` and answer state `as`, run with the oracle `O`, a partial function
from query words to answer words. A halted configuration has no successor. At the query state,
when the oracle gives the answer `u` to the word on the query stack (top letter first), the query
stack is emptied, `u` replaces the content of the answer stack (first letter on top) and control
passes to the answer state; the register and the other stacks stay as they are, and no statement
is carried out in this step. Every other step is the ordinary step of `tm`: the statement of the
label is carried out.

See more: standard textbooks
Convention: a tape is a stack and a state a label of Mathlib's `TM2`; the answer stack may be the query stack (one query tape) or another stack, the query being erased; a query outside the domain of a partial oracle gets no answer, and that step is the ordinary transition of the query state; a call is one step.
-/
noncomputable def oracleStep (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
    (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) : tm.Cfg → Option tm.Cfg
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ =>
    if l = qs then
      match O (S kq) with
      | some u => some ⟨some as, v, Function.update (Function.update S kq []) ka u⟩
      | none => some (TM2.stepAux (tm.m l) v S)
    else some (TM2.stepAux (tm.m l) v S)

open Classical in
/-- One step of an oracle machine that may ask only what its oracle answers: at the query state,
when the word on the query stack lies outside the domain of `O`, the successor is the
configuration itself, so that the run never halts. Every other step is that of
`Complexity.oracleStep`. -/
noncomputable def strictOracleStep (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
    (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) (c : tm.Cfg) : Option tm.Cfg :=
  if c.l = some qs ∧ O (c.stk kq) = none then some c else oracleStep tm kq ka qs as O c

end Complexity
