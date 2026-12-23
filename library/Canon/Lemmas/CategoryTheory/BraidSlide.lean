/-
A point passing the objects of a word of a braided category, over or under.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A point passing through a word in a braided category

In a braided category `C` a word is a list of objects, read as a right nested product. A word in
front of an object `W` is `BraidSlide.act l W`. A point `S` passes one object over (`o = true`) or
under (`o = false`) by `BraidSlide.pass o S X W`, which is natural in each of the objects; two
passing points commute, a point passes a product as it passes the factors, and two passages back
and forth in opposite senses cancel.

Route: everything follows from the naturality of one passage in the passed object and from the
two hexagon axioms.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidSlide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The word `l` in front of `W`: the right nested product. -/
@[reducible] def act : List C → C → C
  | [], W => W
  | X :: l, W => X ⊗ act l W

/-- A word as an object. -/
abbrev word (l : List C) : C := act l (𝟙_ C)

variable [BraidedCategory C]

/-- The crossing of `X` and `Y` in which `X` goes over (`true`) or under (`false`) `Y`. -/
def crossing : Bool → ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X
  | true, X, Y => β_ X Y
  | false, X, Y => (β_ Y X).symm

/-- Crossings are natural in the second object. -/
theorem crossing_naturality_right (o : Bool) (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (crossing o X Y').hom = (crossing o X Y).hom ≫ f ▷ X := by
  cases o
  · exact BraidedCategory.braiding_inv_naturality_right X f
  · exact BraidedCategory.braiding_naturality_right X f

/-- Crossings are natural in the first object. -/
theorem crossing_naturality_left (o : Bool) {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (crossing o X' Y).hom = (crossing o X Y).hom ≫ Y ◁ f := by
  cases o
  · exact BraidedCategory.braiding_inv_naturality_left f Y
  · exact BraidedCategory.braiding_naturality_left f Y

/-- Crossing a product is crossing its factors in turn. -/
theorem crossing_tensor_right (o : Bool) (X Y Z : C) :
    (crossing o X (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (crossing o X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (crossing o X Z).hom ≫ (α_ Y Z X).inv := by
  cases o
  · exact BraidedCategory.braiding_tensor_left_inv Y Z X
  · exact BraidedCategory.braiding_tensor_right_hom X Y Z

/-- A product crosses an object as its factors do in turn. -/
theorem crossing_tensor_left (o : Bool) (X Y Z : C) :
    (crossing o (X ⊗ Y) Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (crossing o Y Z).hom ≫ (α_ X Z Y).inv ≫
        (crossing o X Z).hom ▷ Y ≫ (α_ Z X Y).hom := by
  cases o
  · exact BraidedCategory.braiding_tensor_right_inv Z X Y
  · exact BraidedCategory.braiding_tensor_left_hom X Y Z

/-- A crossing in one sense is undone by the crossing back in the other sense. -/
theorem crossing_cancel {o o' : Bool} (h : o ≠ o') (X Y : C) :
    (crossing o X Y).hom ≫ (crossing o' Y X).hom = 𝟙 (X ⊗ Y) := by
  cases o <;> cases o' <;> simp [crossing] at h ⊢

/-- The point `S` passes one object `X`. -/
def pass (o : Bool) (S X W : C) : S ⊗ (X ⊗ W) ≅ X ⊗ (S ⊗ W) :=
  (α_ S X W).symm ≪≫ whiskerRightIso (crossing o S X) W ≪≫ α_ X S W

/-- A passage is natural in what stands behind. -/
@[reassoc]
theorem pass_naturality (o : Bool) (S X : C) {W W' : C} (g : W ⟶ W') :
    S ◁ X ◁ g ≫ (pass o S X W').hom = (pass o S X W).hom ≫ X ◁ S ◁ g := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- A passage is natural in the passed object. -/
@[reassoc]
theorem pass_naturality_passed (o : Bool) (S : C) {X X' : C} (f : X ⟶ X') (W : C) :
    S ◁ f ▷ W ≫ (pass o S X' W).hom = (pass o S X W).hom ≫ f ▷ (S ⊗ W) := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    crossing_naturality_right, comp_whiskerRight_assoc, associator_naturality_left]

/-- A passage is natural in the moving point. -/
@[reassoc]
theorem pass_naturality_point (o : Bool) {S S' : C} (f : S ⟶ S') (X W : C) :
    f ▷ (X ⊗ W) ≫ (pass o S' X W).hom = (pass o S X W).hom ≫ X ◁ f ▷ W := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, crossing_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- Passing a product is passing its factors in turn. -/
@[reassoc]
theorem pass_tensor (o : Bool) (S X Y W : C) :
    (pass o S (X ⊗ Y) W).hom =
      S ◁ (α_ X Y W).hom ≫ (pass o S X (Y ⊗ W)).hom ≫ X ◁ (pass o S Y W).hom ≫
        (α_ X Y (S ⊗ W)).inv := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, crossing_tensor_right]
  monoidal

/-- A block of two points passes an object as the points do in turn, the rear one first. -/
@[reassoc]
theorem pass_block (o : Bool) (S T X W : C) :
    (pass o (S ⊗ T) X W).hom =
      (α_ S T (X ⊗ W)).hom ≫ S ◁ (pass o T X W).hom ≫ (pass o S X (T ⊗ W)).hom ≫
        X ◁ (α_ S T W).inv := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, crossing_tensor_left]
  monoidal

/-- The braid relation: a point passes two objects and then these are moved, or the other way
round. Each of the two moves may be over or under. -/
@[reassoc]
theorem pass_pass (o o' : Bool) (S T X W : C) :
    (pass o S T (X ⊗ W)).hom ≫ T ◁ (pass o S X W).hom ≫ (pass o' T X (S ⊗ W)).hom =
      S ◁ (pass o' T X W).hom ≫ (pass o S X (T ⊗ W)).hom ≫ X ◁ (pass o S T W).hom := by
  have h := pass_naturality_passed o S (crossing o' T X).hom W
  rw [pass_tensor, pass_tensor] at h
  calc _ = S ◁ (α_ T X W).inv ≫ (S ◁ (α_ T X W).hom ≫ (pass o S T (X ⊗ W)).hom ≫
        T ◁ (pass o S X W).hom ≫ (α_ T X (S ⊗ W)).inv) ≫
        (crossing o' T X).hom ▷ (S ⊗ W) ≫ (α_ X T (S ⊗ W)).hom := by
        simp [pass]
    _ = _ := by
        rw [Category.assoc, Category.assoc, Category.assoc] at h ⊢
        rw [← reassoc_of% h]
        simp [pass]

/-- A passage there and back in the other sense is the identity. -/
@[reassoc]
theorem pass_cancel {o o' : Bool} (h : o ≠ o') (S T W : C) :
    (pass o S T W).hom ≫ (pass o' T S W).hom = 𝟙 (S ⊗ (T ⊗ W)) := by
  simp only [pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, crossing_cancel h]
  simp

end CategoryTheory.BraidSlide
