import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# The closed up complex at `v = 1`

At `v = 1` the complex `BorderedKnot.closeUp` is the box tensor product of the terminal module with
the type D structure.

## Main results

* `BorderedKnot.atOne_box_op`
-/

namespace BorderedKnot

open SliceAlgebra Polynomial

variable {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)

/-- The complex that closes up a type D structure by the terminal module has the generators of their
box tensor product, and at `v = 1` its differential is the operation of the product without
inputs. -/
theorem atOne_box_op (p q : (closeUp hS X).Gen) :
    ((terminalModule S hS).atOne.box X).op p [] q =
      ((closeUp hS X).coefficient p q).eval 1 • 1 := by
  refine (DAOperations.box_op_of_length_one (X := (terminalModule S hS).atOne) (Y := X)
    (fun g as g' h => ?_) p q []).trans ?_
  · match as, h with
    | _ :: _ :: _, _ => simp [DifferentialModule.op]
  · have h0 : (terminalModule S hS).atOne.op p.1.1 [] q.1.1 = 0 := by
      simp [DifferentialModule.op]
    rw [h0, ite_self, zero_add]
    change _ = eval 1 ((terminalModule S hS).actOn p.1.1 (X.op p.1.2 [] q.1.2) q.1.1) • 1
    generalize X.op p.1.2 [] q.1.2 = u
    induction u using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv, add_smul]
    | single b r =>
      simp only [map_smul, extend_basisElem, DifferentialModule.actOn, DifferentialModule.op,
        Finsupp.smul_apply, eval_smul, smul_assoc]

end BorderedKnot
