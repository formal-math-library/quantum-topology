/-
Isomorphisms in a category.
-/
import Mathlib.CategoryTheory.Category.Basic

/-!
# Isomorphisms

A morphism of a category is an isomorphism when it has a two-sided inverse, and two objects are
isomorphic when some isomorphism joins them. Mathlib states the first as the class
`CategoryTheory.IsIso` and the second as `CategoryTheory.IsIsomorphic`, through the bundled
isomorphisms `A ≅ B`. Here the first is stated directly in terms of morphisms; the tests prove
that it agrees with Mathlib's, and that the objects joined by such a morphism are the
isomorphic ones.

## Main definitions

* `CategoryTheory.IsIsomorphism f`: the morphism `f` has a two-sided inverse.
-/

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A morphism `f : A ⟶ B` of a category is an isomorphism when some morphism `g : B ⟶ A`
composes with `f` to the identity of `A` on one side and to the identity of `B` on the other:
`f ≫ g = 𝟙 A` (first `f`, then `g`) and `g ≫ f = 𝟙 B`. Such a `g` is unique; it is the inverse
of `f`. Two objects are isomorphic when some morphism between them is an isomorphism.

See more: kitaev-anyons p.96
See more: kitaev-anyons p.96 -/
def IsIsomorphism {A B : C} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B

end CategoryTheory
