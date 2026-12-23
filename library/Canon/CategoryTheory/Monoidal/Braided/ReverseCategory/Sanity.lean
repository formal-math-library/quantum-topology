import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.Models.RibbonTargets
import Canon.PrTensor.Cells

/-!
# Tests for the reverse of a braided monoidal category

The reversed braiding and its inverse, the hexagon identities in terms of the original
braiding, the double braiding, reversing twice, the symmetric case, and a category of graded
vector spaces whose reverse is a different braided category.
-/

namespace CategoryTheory.ReverseBraidedCategorySanity

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The reversed braiding `c̄_{X,Y}` is the inverse of `c_{Y,X}`. -/
theorem braiding_hom (X Y : C) :
    (@BraidedCategory.braiding C _ _ (reverseBraidedCategory C) X Y).hom = (β_ Y X).inv :=
  rfl

/-- The inverse of the reversed braiding `c̄_{X,Y}` is `c_{Y,X}`. -/
theorem braiding_inv (X Y : C) :
    (@BraidedCategory.braiding C _ _ (reverseBraidedCategory C) X Y).inv = (β_ Y X).hom :=
  rfl

/-- It is Mathlib's reverse braiding. -/
theorem eq_reverseBraiding : reverseBraidedCategory C = reverseBraiding C :=
  rfl

/-- It is the braiding of the reverse of a braided tensor category. -/
theorem braided_bop {k : Type u} [Field k] (A : PrTensor.BrTensCat k) :
    A.bop.braided = reverseBraidedCategory A.carrier :=
  rfl

/-- The first hexagon identity of `C^rev`, written with the braiding of `C`. -/
theorem hexagon_forward (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ (Y ⊗ Z) X).inv ≫ (α_ Y Z X).hom =
      (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ Z X).inv :=
  @BraidedCategory.hexagon_forward C _ _ (reverseBraidedCategory C) X Y Z

/-- The second hexagon identity of `C^rev`, written with the braiding of `C`. -/
theorem hexagon_reverse (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ Z (X ⊗ Y)).inv ≫ (α_ Z X Y).inv =
      X ◁ (β_ Z Y).inv ≫ (α_ X Z Y).inv ≫ (β_ Z X).inv ▷ Y :=
  @BraidedCategory.hexagon_reverse C _ _ (reverseBraidedCategory C) X Y Z

/-- Reversing twice gives the braided category back. -/
theorem reverse_reverse :
    @reverseBraidedCategory C _ _ (reverseBraidedCategory C) = ‹BraidedCategory C› :=
  rfl

/-- The double braiding of `C^rev` is the inverse of the double braiding of `C`. -/
theorem double_braiding (X Y : C) :
    ((@BraidedCategory.braiding C _ _ (reverseBraidedCategory C) X Y).hom ≫
      (@BraidedCategory.braiding C _ _ (reverseBraidedCategory C) Y X).hom) ≫
        ((β_ X Y).hom ≫ (β_ Y X).hom) = 𝟙 (X ⊗ Y) := by
  rw [braiding_hom, braiding_hom]
  simp

/-- The reverse is the category itself exactly when the braiding is a symmetry. -/
theorem eq_self_iff :
    reverseBraidedCategory C = ‹BraidedCategory C› ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    have h1 : (@BraidedCategory.braiding C _ _ (reverseBraidedCategory C) X Y).hom =
        (β_ X Y).hom := by rw [h]
    rw [braiding_hom] at h1
    rw [← h1, Iso.inv_hom_id]
  · intro h
    have h2 : ∀ X Y : C, (β_ Y X).symm = β_ X Y := fun X Y =>
      Iso.ext (by
        change (β_ Y X).inv = (β_ X Y).hom
        rw [← cancel_mono (β_ Y X).hom, Iso.inv_hom_id, h])
    rename_i B
    cases B
    dsimp only [reverseBraidedCategory]
    congr
    funext X Y
    exact h2 X Y

/-- For a symmetric monoidal category the reverse is the category itself. -/
theorem eq_self_of_symmetric (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [i : SymmetricCategory D] : reverseBraidedCategory D = i.toBraidedCategory :=
  SymmetricCategory.reverseBraiding_eq D

open RibbonTargets in
/-- In the category of `ℤ/3`-graded vector spaces braided by `ω^{ab}`, which is not symmetric,
the reversed braiding of the line of degree `1` with itself is not the braiding. -/
theorem grVec3_braiding_ne :
    (@BraidedCategory.braiding GrVec3 _ _ (reverseBraidedCategory GrVec3) line1 line1).hom ≠
      (β_ line1 line1).hom := by
  rw [braiding_hom]
  intro h
  apply doubleBraiding_line1_ne
  have h1 : (β_ line1 line1).inv ≫ (β_ line1 line1).hom = 𝟙 _ := Iso.inv_hom_id _
  rwa [h] at h1

open RibbonTargets in
/-- So the reverse of that category is another braided category. -/
theorem grVec3_reverse_ne :
    reverseBraidedCategory GrVec3 ≠ (inferInstance : BraidedCategory GrVec3) := by
  intro h
  apply grVec3_braiding_ne
  rw [h]

end CategoryTheory.ReverseBraidedCategorySanity
