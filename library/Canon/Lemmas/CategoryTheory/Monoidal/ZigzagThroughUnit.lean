/-
A zigzag whose pairing is a tensor product of two morphisms to the unit object.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# A pairing which is a tensor product is degenerate

In a monoidal category, let `η : 𝟙 ⟶ S ⊗ S` be a morphism and let the pairing `S ⊗ S ⟶ 𝟙` be the
tensor product of two morphisms `u₁ u₂ : S ⟶ 𝟙`.  Then the zigzag composite of `η` and the
pairing factors through the unit object: it is `u₂` followed by a morphism `𝟙 ⟶ S`.  So such a
pairing is non-degenerate only if the identity of `S` factors through the unit object.

## Main results

* `CategoryTheory.MonoidalCategory.zigzag_tensorHom`: the zigzag composite is `u₂` followed by
  `η ≫ (S ◁ u₁) ≫ ρ`.
-/

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The zigzag composite of a morphism `η : 𝟙 ⟶ S ⊗ S` and a pairing which is the tensor product
of `u₁ u₂ : S ⟶ 𝟙` factors through the unit object: it is `u₂` followed by `η`, `u₁` on the
second factor and the unit isomorphism. -/
theorem zigzag_tensorHom {S : C} (η : 𝟙_ C ⟶ S ⊗ S) (u₁ u₂ : S ⟶ 𝟙_ C) :
    (λ_ S).inv ≫ (η ▷ S) ≫ (α_ S S S).hom ≫
        (S ◁ ((u₁ ⊗ₘ u₂) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ S).hom =
      u₂ ≫ η ≫ (S ◁ u₁) ≫ (ρ_ S).hom := by
  rw [tensorHom_def', whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  simp [unitors_inv_equal]

end CategoryTheory.MonoidalCategory
