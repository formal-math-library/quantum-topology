import Canon.CategoryTheory.Monoidal.Fusion.ExactPair

namespace CategoryTheory.ExactPairProbe

open MonoidalCategory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Uniqueness: a morphism `d : M* ⊗ A → M*` with `(d ⊗ id_M) ≫ ev_M = α ≫ (id ⊗ p) ≫ ev_M`
is `dualRightAction p`, since `f ↦ (f ⊗ id_M) ≫ ev_M` is injective on morphisms into `M*`. -/
theorem dualRightAction_unique {A M : C} [HasRightDual M] (p : A ⊗ M ⟶ M) (d : Mᘁ ⊗ A ⟶ Mᘁ)
    (h : d ▷ M ≫ ε_ M Mᘁ = (α_ Mᘁ A M).hom ≫ Mᘁ ◁ p ≫ ε_ M Mᘁ) :
    d = dualRightAction p := by
  have key : d = tensorRightHomEquiv _ M Mᘁ (𝟙_ C) (d ▷ M ≫ ε_ M Mᘁ) ≫ (λ_ _).hom := by
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [key, h]
  rfl

end CategoryTheory.ExactPairProbe
