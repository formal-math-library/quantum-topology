import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.LusztigBilinearForm
import Canon.Lemmas.QuantumGroup.GabberKac.Main

/-!
# Lusztig's form and the algebra presented by the quantum Serre relations
-/

namespace Export

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The form with Lusztig's four laws is the form given by its recursion on monomials. -/
theorem lusztigBilinearForm_eq : lusztigBilinearForm C = LusztigFree.form C := by
  classical
  set c : I → RatFunc ℚ := fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹
  have h : lusztigBilinearForm C = LusztigFree.formOf C c :=
    ((LusztigFree.existsUnique_form_laws C c).choose_spec.2 _
      (LusztigFree.formOf_laws C c)).symm
  rw [h]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [LusztigFree.formOf_apply]
  have hres : LusztigFree.rescale (fun i => c i * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) =
      AlgHom.id (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    have hne : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) ≠ 0 := fun e => by
      rw [sub_eq_zero, ← pow_mul, eq_comm] at e
      exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero) e
    simp [c, inv_mul_cancel₀ hne]
  rw [hres]
  rfl

/-- The radical of Lusztig's form is the kernel of the passage to the quantum Serre relations. -/
theorem forall_lusztigBilinearForm_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    (∀ y, lusztigBilinearForm C x y = 0) ↔
      RingQuot.mkAlgHom (RatFunc ℚ)
        (Uq.SerreRel (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C) x = 0 := by
  rw [← LusztigAlgebraB.mk_eq_zero_iff_mkAlgHom_serreRel_eq_zero, lusztigBilinearForm_eq]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := LusztigFree.formRadical C)).symm

end Export
