/-
Ranks of the neutral component of a spherical crossed category.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant

/-!
# Ranks in the spherical case

* `DefectTQFT.isNeutralRank_iff_sum_sq`: in a spherical category a rank squares to the sum of the
  squared dimensions.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

namespace DefectTQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- In a spherical category a rank squares to the sum of the squared dimensions. -/
theorem isNeutralRank_iff_sum_sq (hC : IsSpherical C) (S : BraidedGCrossed k G C) (D : k) :
    IsNeutralRank S D ↔ ∀ (N : ℕ) (I : Fin N → C), S.grading.IsRepresentativeSimples k 1 I →
      D ^ 2 = ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 := by
  have h : ∀ X : C, TensorCat.endScalar k (PivotalCategoryB.rightTrace (𝟙 X)) =
      PivotalCategoryB.scalarDim k X := fun X => by
    rw [← hC.leftTrace_eq_rightTrace]
    rfl
  simp only [IsNeutralRank, h, pow_two]

end DefectTQFT
