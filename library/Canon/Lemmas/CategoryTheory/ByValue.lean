import Mathlib.CategoryTheory.Functor.Category

/-!
# Functors given by named values

The value `F.obj X` of a functor is a projection, so a check whether two such values are the same
opens the functor before it looks at `X`. For a functor with long values, `F.byValue` is the same
functor with its values under a name: two of them are compared argument by argument.

## Main definitions and results

* `CategoryTheory.Functor.byValue`: the functor with named values;
* `CategoryTheory.Functor.byValue_eq`: it is the given functor.
-/

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- The value of a functor at an object. -/
def value (X : C) : D := F.obj X

/-- The value of a functor at a map. -/
def valueMap {X Y : C} (f : X ⟶ Y) : F.value X ⟶ F.value Y := F.map f

/-- The functor with named values. -/
def byValue : C ⥤ D where
  obj := F.value
  map := F.valueMap
  map_id := F.map_id
  map_comp := F.map_comp

/-- The functor with named values is the given functor. -/
theorem byValue_eq : F.byValue = F := rfl

end CategoryTheory.Functor
