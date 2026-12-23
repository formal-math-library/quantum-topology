import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Strict 2-categories

A (strict) 2-category has objects, a category of 1-morphisms and 2-morphisms between any two
objects, identity 1-morphisms and a horizontal composition that is functorial in both variables,
strictly associative and strictly unital. In Mathlib's language this is a bicategory whose
associators and unitors are identities: the composition of 1-morphisms is associative and unital
on the nose, and the associator and unitor 2-morphisms are the identities transported along these
equalities.

## Main definitions

* `CategoryTheory.TwoCategory`: a strict 2-category, bundled with its type of objects.
-/

universe w v u

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- A (strict) 2-category. It consists of a type `Obj` of objects, of a bicategory structure on
it, which provides a category `a ⟶ b` of 1-morphisms and 2-morphisms for any two objects, the
identity 1-morphisms `𝟙 a`, the composition `f ≫ g` of 1-morphisms and the whiskerings `f ◁ η`
and `η ▷ g` making it functorial in both variables, and of the strictness of this bicategory:
`𝟙 a ≫ f = f`, `f ≫ 𝟙 b = f` and `(f ≫ g) ≫ h = f ≫ g ≫ h` hold as equalities of 1-morphisms,
and the unitors and the associator are the isomorphisms induced by these equalities.

Convention: composition is written in diagrammatic order, `f ≫ g` for `f : a ⟶ b` and `g : b ⟶ c`.

See more: standard textbooks -/
structure TwoCategory where
  /-- The type of objects. -/
  Obj : Type u
  /-- The categories of 1-morphisms and 2-morphisms, the identities and the compositions. -/
  [bicategory : Bicategory.{w, v} Obj]
  /-- Horizontal composition is strictly associative and strictly unital. -/
  [strict : Bicategory.Strict Obj]

namespace TwoCategory

instance : CoeSort TwoCategory.{w, v, u} (Type u) :=
  ⟨TwoCategory.Obj⟩

instance (C : TwoCategory.{w, v, u}) : Bicategory.{w, v} C :=
  C.bicategory

instance (C : TwoCategory.{w, v, u}) : Bicategory.Strict C :=
  C.strict

end TwoCategory

end CategoryTheory
