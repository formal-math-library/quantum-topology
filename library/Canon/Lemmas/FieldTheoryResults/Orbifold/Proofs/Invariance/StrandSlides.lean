/-
Maps on one of three lines that slide through layers.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Maps that slide along three lines

A layer on three lines is a map of the first two or of the last two.  A map of one line joins a
layer at an end of that line, or passes it when the line is the third one.

## Main results

* `FieldTheoryResults.Orbifold.layer_pre_fst` and its partners: a map at an end of a layer.
* `FieldTheoryResults.Orbifold.layer_third`: a map on the line beside a layer.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' Y Y' Z Z' W : C}

/-- A map before the first leg of a layer. -/
@[reassoc]
theorem layer_pre_fst (h : W ⟶ X) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (α_ W Y Z).inv ≫ (h ▷ Y ≫ f) ▷ Z ≫ (α_ X' Y' Z).hom =
      h ▷ (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ X' Y' Z).hom := by
  monoidal

/-- A map before the second leg of a layer. -/
@[reassoc]
theorem layer_pre_snd (h : W ⟶ Y) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (α_ X W Z).inv ≫ (X ◁ h ≫ f) ▷ Z ≫ (α_ X' Y' Z).hom =
      X ◁ h ▷ Z ≫ (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ X' Y' Z).hom := by
  monoidal

/-- A map after the first leg of a layer. -/
@[reassoc]
theorem layer_post_fst (h : X' ⟶ W) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (α_ X Y Z).inv ≫ (f ≫ h ▷ Y') ▷ Z ≫ (α_ W Y' Z).hom =
      (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ X' Y' Z).hom ≫ h ▷ (Y' ⊗ Z) := by
  monoidal

/-- A map after the second leg of a layer. -/
@[reassoc]
theorem layer_post_snd (h : Y' ⟶ W) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (α_ X Y Z).inv ≫ (f ≫ X' ◁ h) ▷ Z ≫ (α_ X' W Z).hom =
      (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ X' Y' Z).hom ≫ X' ◁ h ▷ Z := by
  monoidal

/-- A map on the third line passes a layer of the first two. -/
@[reassoc]
theorem layer_third (h : Z ⟶ Z') (f : X ⊗ Y ⟶ X' ⊗ Y') :
    X ◁ Y ◁ h ≫ (α_ X Y Z').inv ≫ f ▷ Z' ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).inv ≫ f ▷ Z ≫ (α_ X' Y' Z).hom ≫ X' ◁ Y' ◁ h := by
  calc
    _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ h ≫ f ▷ Z') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map on the first line passes a layer of the last two. -/
@[reassoc]
theorem layer_first (h : X ⟶ X') (f : Y ⊗ Z ⟶ Y' ⊗ Z') :
    h ▷ (Y ⊗ Z) ≫ X' ◁ f = X ◁ f ≫ h ▷ (Y' ⊗ Z') :=
  (whisker_exchange h f).symm

variable [BraidedCategory C]

/-- A map passes a braiding on the last two lines. -/
@[reassoc]
theorem layer_braiding_left (h : Y ⟶ Y') :
    X ◁ h ▷ Z ≫ X ◁ (β_ Y' Z).hom = X ◁ (β_ Y Z).hom ≫ X ◁ Z ◁ h := by
  simp only [← MonoidalCategory.whiskerLeft_comp, braiding_naturality_left]

/-- The same on the other line. -/
@[reassoc]
theorem layer_braiding_right (h : Z ⟶ Z') :
    X ◁ Y ◁ h ≫ X ◁ (β_ Y Z').hom = X ◁ (β_ Y Z).hom ≫ X ◁ h ▷ Y := by
  simp only [← MonoidalCategory.whiskerLeft_comp, braiding_naturality_right]

/-- A map passes a braiding back on the last two lines. -/
@[reassoc]
theorem layer_braiding_inv_left (h : Y ⟶ Y') :
    X ◁ h ▷ Z ≫ X ◁ (β_ Z Y').inv = X ◁ (β_ Z Y).inv ≫ X ◁ Z ◁ h := by
  simp only [← MonoidalCategory.whiskerLeft_comp, braiding_inv_naturality_left]

/-- The same on the other line. -/
@[reassoc]
theorem layer_braiding_inv_right (h : Z ⟶ Z') :
    X ◁ Y ◁ h ≫ X ◁ (β_ Z' Y).inv = X ◁ (β_ Z Y).inv ≫ X ◁ h ▷ Y := by
  simp only [← MonoidalCategory.whiskerLeft_comp, braiding_inv_naturality_right]

end FieldTheoryResults.Orbifold

end
