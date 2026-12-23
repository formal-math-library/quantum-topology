/-
The frame of the relative positions as a basis.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.StdBasis

/-!
# The frame of the relative positions

`BVBFV.relativeFrame` is a basis of the space of relative positions.
-/

open Module

noncomputable section

namespace BVBFV

variable (n k' m : ℕ)

/-- The basis of coordinate vectors of the relative positions. -/
def coordinateBasis : Basis (Fin (k' * (n + 1) + m * n)) ℝ (ConfigurationVector n k' m) :=
  ((((Pi.basis fun _ : Fin k' => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).reindex
      (Equiv.sigmaEquivProd _ _)).prod
    ((Pi.basis fun _ : Fin m => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
      (Equiv.sigmaEquivProd _ _))).reindex (coordinateIndex n k' m).symm)

theorem exists_basis_eq_relativeFrame :
    ∃ b : Basis (Fin (k' * (n + 1) + m * n)) ℝ (ConfigurationVector n k' m),
      ⇑b = relativeFrame := by
  let s : Fin (k' * (n + 1) + m * n) → ℝˣ := fun i => match coordinateIndex n k' m i with
    | Sum.inl (_, a) => if a = 0 then -1 else 1
    | Sum.inr _ => 1
  refine ⟨(coordinateBasis n k' m).unitsSMul s, funext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (coordinateIndex n k' m).symm.surjective i
  rw [Basis.unitsSMul_apply, coordinateBasis, Basis.reindex_apply]
  rcases j with ⟨v, a⟩ | ⟨v, a⟩
  · simp only [relativeFrame, s, Equiv.apply_symm_apply, Equiv.symm_symm]
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, Basis.prod_apply_inl_fst, Basis.reindex_apply, Pi.basis_apply]
      funext w
      by_cases hw : w = v
      · subst hw
        by_cases ha : a = 0
        · simp only [ha, if_true, Units.smul_def, Units.val_neg, Units.val_one]
          ext l
          by_cases hl : l = 0 <;> simp [hl]
        · simp [ha]
      · by_cases ha : a = 0 <;> simp [ha, hw]
    · rw [Prod.smul_snd, Basis.prod_apply_inl_snd, smul_zero]
  · simp only [relativeFrame, s, Equiv.apply_symm_apply, Equiv.symm_symm]
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, Basis.prod_apply_inr_fst, smul_zero]
    · rw [Prod.smul_snd, Basis.prod_apply_inr_snd, Basis.reindex_apply, Pi.basis_apply]
      simp

end BVBFV
