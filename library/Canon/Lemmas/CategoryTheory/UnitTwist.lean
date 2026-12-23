/-
The unitor of the unit object of a monoidal category followed by endomorphisms of the unit.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The unitor of the unit object followed by endomorphisms of the unit

In a monoidal category the unitor `λ : 𝟙 ⊗ 𝟙 ⟶ 𝟙` of the unit object is an associative product
on the unit object.  When it is followed by endomorphisms `x`, `y`, `z`, `w` of the unit, the
associativity square of the four products `λ ≫ x`, `λ ≫ y`, `λ ≫ z`, `λ ≫ w` commutes exactly
when `x ≫ y = z ≫ w`.
-/

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The associativity square of the unitor of the unit object followed by endomorphisms of the
unit: `((λ ≫ x) ▷ 𝟙) ≫ λ ≫ y = α ≫ (𝟙 ◁ (λ ≫ z)) ≫ λ ≫ w` exactly when `x ≫ y = z ≫ w`. -/
theorem leftUnitor_comp_whiskerRight_comp_eq_iff (x y z w : 𝟙_ C ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).hom ≫ x) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ y =
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).hom ≫ z) ≫ (λ_ (𝟙_ C)).hom ≫ w ↔
      x ≫ y = z ≫ w := by
  have h1 : x ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ x := by
    rw [unitors_equal, rightUnitor_naturality]
  have h2 : 𝟙_ C ◁ z ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ z := leftUnitor_naturality z
  have h3 : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    simp [unitors_equal]
  have hl : ((λ_ (𝟙_ C)).hom ≫ x) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ y =
      ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ x ≫ y := by
    rw [comp_whiskerRight, Category.assoc, ← Category.assoc (x ▷ 𝟙_ C), h1]
    simp only [Category.assoc]
  have hr : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).hom ≫ z) ≫
      (λ_ (𝟙_ C)).hom ≫ w = ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ z ≫ w := by
    rw [← h3, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Category.assoc (𝟙_ C ◁ z), h2]
    simp only [Category.assoc]
  rw [hl, hr, cancel_epi]

end CategoryTheory.MonoidalCategory
