/-
Invariant forms of the permutation representation on two points.
-/
import Canon.Agreement.Hopf.IndicatorProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The permutation representation on two points

Over a field in which `2 ≠ 0` the permutation representation of `Equiv.Perm (Fin 2)` on two
points has no non-degenerate skew invariant form: the exchange of the two basis vectors has
determinant `-1`, and a skew form of the plane is multiplied by the determinant.

* `RefAgreement.Hopf.not_hasSkewInvariantForm_perm_two`
-/

open scoped TensorProduct

namespace RefAgreement.Hopf

/-- An invariant form of a representation of a group is preserved by each group element. -/
theorem apply_apply_of_isInvariantForm {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] {σ : Representation k G V} {β : LinearMap.BilinForm k V}
    (h : _root_.Hopf.IsInvariantForm σ.asAlgebraHom β) (g : G) (v w : V) :
    β (σ g v) (σ g w) = β v w := by
  simpa [_root_.Hopf.tensorRep, Module.endTensorEndAlgHom_apply] using
    h (MonoidAlgebra.single g 1) v w

variable (k : Type*) [Field k]

/-- The permutation representation on two points has no non-degenerate skew invariant form. -/
theorem not_hasSkewInvariantForm_perm_two (h2 : (2 : k) ≠ 0) :
    ¬ HasSkewInvariantForm
        (Representation.ofMulAction k (Equiv.Perm (Fin 2)) (Fin 2)).asAlgebraHom := by
  rintro ⟨β, hn, hs, hi⟩
  have half : ∀ c : k, c = -c → c = 0 := fun c hc =>
    (mul_eq_zero.1 (show (2 : k) * c = 0 by linear_combination hc)).resolve_left h2
  let e (i : Fin 2) : MonoidAlgebra k (Fin 2) := MonoidAlgebra.single i 1
  have h00 : β (e 0) (e 0) = 0 := half _ (hs (e 0) (e 0))
  have h := apply_apply_of_isInvariantForm hi (Equiv.swap 0 1) (e 0) (e 1)
  simp only [e, Representation.ofMulAction_single, Equiv.Perm.smul_def,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  have h01 : β (e 0) (e 1) = 0 := half _ (h.symm.trans (hs (e 0) (e 1)))
  have he0 : e 0 = 0 := hn.1 _ fun w => by
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single i c =>
      rw [show MonoidAlgebra.single i c = c • e i by simp [e], map_smul]
      fin_cases i
      · exact (congrArg (c • ·) h00).trans (smul_zero c)
      · exact (congrArg (c • ·) h01).trans (smul_zero c)
  exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 he0)

end RefAgreement.Hopf
