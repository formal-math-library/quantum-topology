import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Naturality of the left action `e_p X = λ⁻¹ ≫ p ▷ X ≫ λ` of `p : 𝟙 ⟶ 𝟙`. -/
theorem leftUnitAction_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ (λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom = ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ f := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

/-- Naturality of the right action `e'_q X = ρ⁻¹ ≫ X ◁ q ≫ ρ` of `q : 𝟙 ⟶ 𝟙`. -/
theorem rightUnitAction_naturality (q : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ (ρ_ Y).inv ≫ Y ◁ q ≫ (ρ_ Y).hom = ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) ≫ f := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- The left action of `a : 𝟙 ⟶ 𝟙` on `𝟙` is `a`. -/
theorem leftUnitAction_tensorUnit (a : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = a := by
  rw [unitors_inv_equal, unitors_equal, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The right action of `a : 𝟙 ⟶ 𝟙` on `𝟙` is `a`. -/
theorem rightUnitAction_tensorUnit (a : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ a ≫ (ρ_ (𝟙_ C)).hom = a := by
  rw [← unitors_inv_equal, ← unitors_equal, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The left action is the identity on `X` iff `p ▷ X = 𝟙`. -/
theorem leftUnitAction_eq_id_iff (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X ↔ p ▷ X = 𝟙 _ := by
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.cancel_iso_hom_right (p ▷ X) (𝟙 _) (λ_ X),
    Category.id_comp]

end CategoryTheory.MonoidalCategory
