/-
Two algebras that admit both crossings centralize each other.
-/
import Canon.TensorCat.SurfaceDefects.BimodulePairAction

/-!
# Both crossings force centralizing

* `DefectTQFT.double_braiding_of_both_crossings`: if a morphism out of the square of `A ⊗ B`
  that is injective on `x ↦ x ⊗ 1` lets `A` cross the first factor both over and under, then `A`
  and `B` centralize each other.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B]

/-- If `p` lets `A` cross both over and under, and `p` followed by `q` is a retraction of
`x ↦ x ⊗ 1`, the double braiding of `A` and `B` is trivial. -/
theorem double_braiding_of_both_crossings {Z : E} (p : (A ⊗ B) ⊗ (A ⊗ B) ⟶ Z)
    (q : Z ⟶ A ⊗ B)
    (hq : (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ pairUnitElement A B ≫ p ≫ q = 𝟙 _)
    (hover : (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ p = (β_ A (A ⊗ B)).hom ▷ (A ⊗ B) ≫
      (α_ (A ⊗ B) A (A ⊗ B)).hom ≫ (A ⊗ B) ◁ (pairUnit A B).actLeft ≫ p)
    (hunder : (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ p = (β_ (A ⊗ B) A).inv ▷ (A ⊗ B) ≫
      (α_ (A ⊗ B) A (A ⊗ B)).hom ≫ (A ⊗ B) ◁ (pairUnit A B).actLeft ≫ p) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  have hd : ((β_ A (A ⊗ B)).hom ≫ (β_ (A ⊗ B) A).hom) ≫ (pairUnit A B).actLeft =
      (pairUnit A B).actLeft := by
    have h₁ : ((β_ A (A ⊗ B)).hom ≫ (β_ (A ⊗ B) A).hom) ▷ (A ⊗ B) ≫
        (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ p = (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ p := by
      rw [hunder, comp_whiskerRight_assoc, hom_inv_whiskerRight_assoc, ← hover, hunder]
    have h₄ := congrArg
      (fun f => (ρ_ (A ⊗ (A ⊗ B))).inv ≫ (A ⊗ (A ⊗ B)) ◁ pairUnitElement A B ≫ f ≫ q) h₁
    have hu : (ρ_ (A ⊗ (A ⊗ B))).inv ≫ (A ⊗ (A ⊗ B)) ◁ pairUnitElement A B ≫
        (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ p ≫ q = (pairUnit A B).actLeft := by
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hq, Category.comp_id]
    simp only [Category.assoc] at h₄
    rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hu] at h₄
    simpa only [Category.assoc] using h₄
  have hj : A ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ (pairUnit A B).actLeft = 𝟙 (A ⊗ B) := by
    change _ ≫ (α_ A A B).inv ≫ μ[A] ▷ B = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  have h₅ := congrArg (fun f => A ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ f) hd
  simp only [Category.assoc] at h₅
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, hj] at h₅
  exact ((Category.comp_id _).symm.trans (Category.assoc _ _ _)).trans h₅

end DefectTQFT
