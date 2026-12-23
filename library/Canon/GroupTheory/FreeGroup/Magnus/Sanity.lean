import Canon.GroupTheory.FreeGroup.Magnus
import Mathlib.Tactic.NoncommRing

noncomputable section

/-- `M(1) = 1`, the constant series. -/
theorem FreeGroup.magnusExpansion_one (X : Type*) : FreeGroup.magnusExpansion ℤ X 1 = 1 :=
  _root_.map_one _

/-- `M(x) = 1 + X` modulo degree `≥ 2`. -/
theorem FreeGroup.magnusExpansion_of_two {X : Type*} (x : X) :
    ((FreeGroup.magnusExpansion ℤ X (FreeGroup.of x) : FreeAlgebra.completion ℤ X) :
      ∀ n, FreeAlgebra.Truncation ℤ X n) 2 =
        Ideal.Quotient.mk _ (1 + FreeAlgebra.ι ℤ x) := by
  rw [FreeGroup.magnusExpansion, FreeGroup.lift_apply_of]; rfl

/-- `M(x⁻¹) = 1 - X + X²` modulo degree `≥ 3`. -/
theorem FreeGroup.magnusExpansion_inv_three {X : Type*} (x : X) :
    ((FreeGroup.magnusExpansion ℤ X (FreeGroup.of x)⁻¹ : FreeAlgebra.completion ℤ X) :
      ∀ n, FreeAlgebra.Truncation ℤ X n) 3 =
      Ideal.Quotient.mk _ (1 - FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ x ^ 2) := by
  rw [_root_.map_inv, FreeGroup.magnusExpansion, FreeGroup.lift_apply_of]
  show Ideal.Quotient.mk _ (∑ j ∈ Finset.range 3, (-FreeAlgebra.ι ℤ x) ^ j) = _
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  noncomm_ring

end
