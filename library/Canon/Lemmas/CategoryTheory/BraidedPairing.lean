import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Sliding a strand across a pairing in a braided monoidal category

In a braided monoidal category a strand `Z` slides across a pairing `e : X ⊗ Y ⟶ 𝟙`: crossing
one leg of the pairing is the same as crossing the other leg with the opposite crossing.  These
are the relations (T5) and (T5') of Turaev's presentation of the category of tangles, for a
pairing in place of the cap.

## Main results

* `CategoryTheory.braiding_whiskerRight_comp_pairing`: the strand crosses under the first leg
  on the left exactly when it crosses under the second leg on the right.
* `CategoryTheory.braiding_inv_whiskerRight_comp_pairing`: the same with the two crossings
  exchanged.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- A strand slides across a pairing `e : X ⊗ Y ⟶ 𝟙`: crossing the first leg and then pairing is
the inverse crossing of the second leg and then pairing. -/
theorem braiding_whiskerRight_comp_pairing {X Y : D} (e : X ⊗ Y ⟶ 𝟙_ D) (Z : D) :
    (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ e ≫ (ρ_ Z).hom ≫ (λ_ Z).inv =
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv ≫ e ▷ Z := by
  have h := BraidedCategory.braiding_naturality_left e Z
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  have h' : (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ e =
      (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv := by
    rw [h]; simp
  rw [reassoc_of% h']; simp

/-- A strand slides across a pairing `e : X ⊗ Y ⟶ 𝟙`, with the crossings of the other sign. -/
theorem braiding_inv_whiskerRight_comp_pairing {X Y : D} (e : X ⊗ Y ⟶ 𝟙_ D) (Z : D) :
    (β_ Z X).inv ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ e ≫ (ρ_ Z).hom ≫ (λ_ Z).inv =
      (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫ e ▷ Z := by
  have h := BraidedCategory.braiding_inv_naturality_left e Z
  rw [BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at h
  have h' : (β_ Z X).inv ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ e =
      (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv := by
    rw [h]; simp
  rw [reassoc_of% h']; simp

end CategoryTheory
