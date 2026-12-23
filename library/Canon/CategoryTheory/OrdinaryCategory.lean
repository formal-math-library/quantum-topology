import Mathlib.CategoryTheory.Category.Basic

/-!
# Ordinary categories

Next to higher categories one speaks of *ordinary* categories for the classical notion: objects,
a set of morphisms for each ordered pair of objects, identities and an associative, unital
composition. This is Mathlib's `CategoryTheory.Category`; this file records the name.

## Main definition

* `CategoryTheory.OrdinaryCategory obj`: the structure of a category with `obj` as its collection
  of objects.
-/

namespace CategoryTheory

universe v u

/-- The structure of an (ordinary) category on a collection `obj` of objects: for each ordered
pair `X`, `Y` of objects a type `X ⟶ Y` of morphisms from `X` to `Y`; for each object `X` an
identity `𝟙 X : X ⟶ X`; for each ordered triple of objects a composition sending `f : X ⟶ Y` and
`g : Y ⟶ Z` to `f ≫ g : X ⟶ Z`, which classical notation writes `g ∘ f`; subject to the unit laws
`𝟙 X ≫ f = f` and `f ≫ 𝟙 Y = f` and to associativity `(f ≫ g) ≫ h = f ≫ (g ≫ h)`. It is
Mathlib's `CategoryTheory.Category` under another name, with its two universe levels: `u` for
the objects and `v` for the morphisms.

See more: lurie-htt p.19
See more: lurie-htt p.20 -/
abbrev OrdinaryCategory (obj : Type u) : Type max u (v + 1) :=
  Category.{v, u} obj

end CategoryTheory
