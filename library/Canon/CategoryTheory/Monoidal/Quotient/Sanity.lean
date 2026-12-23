/-
Tests for quotients of monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Quotient
import Canon.CategoryTheory.Monoidal.WhiskerStable.Sanity

/-!
# Tests for monoidal quotients

The quotient identifies whiskered pairs.
-/

namespace CategoryTheory.QuotientMonoidalTests

universe v u

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C)

/-- In the quotient, related morphisms stay equal after tensoring. -/
theorem quotient_whisker {X Y : C} {f g : X ⟶ Y} (h : r f g) (Z : C) :
    (Quotient.functor (HomRel.WhiskerClosure r)).map (Z ◁ f) =
      (Quotient.functor (HomRel.WhiskerClosure r)).map (Z ◁ g) :=
  Quotient.sound _ (.whiskerLeft Z (.of h))

end CategoryTheory.QuotientMonoidalTests
