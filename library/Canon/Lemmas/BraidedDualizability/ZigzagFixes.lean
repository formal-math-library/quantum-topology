import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Zigzags fixing points and copoints

When a unit and a counit take points and copoints of the two objects to each other up to one
scalar on each side, both zigzags fix the points and the copoints.

* `BraidedDualizability.zigzag_fixes_right`, `zigzag_fixes_left`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x y : C} {p : 𝟙_ C ⟶ x}
  {q : x ⟶ 𝟙_ C} {p' : 𝟙_ C ⟶ y} {q' : y ⟶ 𝟙_ C} {g : 𝟙_ C ⟶ y ⊗ x} {e : x ⊗ y ⟶ 𝟙_ C}
  {r l : 𝟙_ C ≅ 𝟙_ C}

/-- The zigzag on the first object fixes its point and its copoint. -/
theorem zigzag_fixes_right (h₁ : x ◁ p' ≫ e = (ρ_ x).hom ≫ q ≫ r.hom)
    (h₂ : p ▷ y ≫ e = (λ_ y).hom ≫ q' ≫ l.hom)
    (h₃ : g ≫ y ◁ q = r.inv ≫ p' ≫ (ρ_ y).inv)
    (h₄ : g ≫ q' ▷ x = l.inv ≫ p ≫ (λ_ x).inv) :
    p ≫ (ρ_ x).inv ≫ x ◁ g ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom = p ∧
      ((ρ_ x).inv ≫ x ◁ g ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom) ≫ q = q := by
  constructor
  · calc p ≫ (ρ_ x).inv ≫ x ◁ g ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom
        = 𝟙 _ ⊗≫ (p ▷ 𝟙_ C ≫ x ◁ g) ⊗≫ e ▷ x ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ p ▷ (y ⊗ x)) ⊗≫ e ▷ x ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = g ⊗≫ (p ▷ y ≫ e) ▷ x ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (g ≫ q' ▷ x) ⊗≫ l.hom ▷ x ⊗≫ 𝟙 _ := by rw [h₂]; monoidal
      _ = l.inv ⊗≫ (𝟙_ C ◁ p ≫ l.hom ▷ x) ⊗≫ 𝟙 _ := by rw [h₄]; monoidal
      _ = l.inv ⊗≫ (l.hom ▷ 𝟙_ C ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = (l.inv ≫ l.hom) ≫ p := by monoidal
      _ = p := by rw [Iso.inv_hom_id, Category.id_comp]
  · calc ((ρ_ x).inv ≫ x ◁ g ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom) ≫ q
        = 𝟙 _ ⊗≫ x ◁ g ⊗≫ (e ▷ x ≫ 𝟙_ C ◁ q) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ x ◁ g ⊗≫ ((x ⊗ y) ◁ q ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ x ◁ (g ≫ y ◁ q) ⊗≫ e ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ x ◁ r.inv ⊗≫ (x ◁ p' ≫ e) ⊗≫ 𝟙 _ := by rw [h₃]; monoidal
      _ = 𝟙 _ ⊗≫ (x ◁ r.inv ≫ q ▷ 𝟙_ C) ⊗≫ r.hom ⊗≫ 𝟙 _ := by rw [h₁]; monoidal
      _ = 𝟙 _ ⊗≫ (q ▷ 𝟙_ C ≫ 𝟙_ C ◁ r.inv) ⊗≫ r.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = q ≫ (r.inv ≫ r.hom) := by monoidal
      _ = q := by rw [Iso.inv_hom_id, Category.comp_id]

/-- The zigzag on the second object fixes its point and its copoint. -/
theorem zigzag_fixes_left (h₁ : x ◁ p' ≫ e = (ρ_ x).hom ≫ q ≫ r.hom)
    (h₂ : p ▷ y ≫ e = (λ_ y).hom ≫ q' ≫ l.hom)
    (h₃ : g ≫ y ◁ q = r.inv ≫ p' ≫ (ρ_ y).inv)
    (h₄ : g ≫ q' ▷ x = l.inv ≫ p ≫ (λ_ x).inv) :
    p' ≫ (λ_ y).inv ≫ g ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom = p' ∧
      ((λ_ y).inv ≫ g ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom) ≫ q' = q' := by
  constructor
  · calc p' ≫ (λ_ y).inv ≫ g ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ p' ≫ g ▷ y) ⊗≫ y ◁ e ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ C ≫ (y ⊗ x) ◁ p') ⊗≫ y ◁ e ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = g ⊗≫ y ◁ (x ◁ p' ≫ e) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (g ≫ y ◁ q) ⊗≫ y ◁ r.hom ⊗≫ 𝟙 _ := by rw [h₁]; monoidal
      _ = r.inv ⊗≫ (p' ▷ 𝟙_ C ≫ y ◁ r.hom) ⊗≫ 𝟙 _ := by rw [h₃]; monoidal
      _ = r.inv ⊗≫ (𝟙_ C ◁ r.hom ≫ p' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = (r.inv ≫ r.hom) ≫ p' := by monoidal
      _ = p' := by rw [Iso.inv_hom_id, Category.id_comp]
  · calc ((λ_ y).inv ≫ g ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom) ≫ q'
        = 𝟙 _ ⊗≫ g ▷ y ⊗≫ (y ◁ e ≫ q' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g ▷ y ⊗≫ (q' ▷ (x ⊗ y) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (g ≫ q' ▷ x) ▷ y ⊗≫ e ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ l.inv ▷ y ⊗≫ (p ▷ y ≫ e) ⊗≫ 𝟙 _ := by rw [h₄]; monoidal
      _ = 𝟙 _ ⊗≫ (l.inv ▷ y ≫ 𝟙_ C ◁ q') ⊗≫ l.hom ⊗≫ 𝟙 _ := by rw [h₂]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ q' ≫ l.inv ▷ 𝟙_ C) ⊗≫ l.hom ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = q' ≫ (l.inv ≫ l.hom) := by monoidal
      _ = q' := by rw [Iso.inv_hom_id, Category.comp_id]

end BraidedDualizability
