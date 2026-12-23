import Mathlib.CategoryTheory.Category.Basic

/-!
# Composites as a relation

The relation `f ≫ g = h` on maps of a category.  Two instances of it are compared part by part,
whereas two equations of composites are compared by unfolding the composition.

## Main definitions

* `CategoryTheory.CompEq`
-/

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

/-- `h` is the composite of `f` and `g`. -/
def CompEq (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) : Prop :=
  f ≫ g = h

theorem CompEq.eq (w : CompEq f g h) : f ≫ g = h :=
  w

end CategoryTheory
