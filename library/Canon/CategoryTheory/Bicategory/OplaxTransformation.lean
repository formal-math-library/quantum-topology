import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax

/-!
# Oplax transformations between homomorphisms of bicategories

An oplax transformation between two pseudofunctors is an oplax transformation, in Mathlib's
sense, between their underlying oplax functors.
-/

namespace CategoryTheory.Pseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- An oplax transformation `σ : F ⟶ G` between homomorphisms of bicategories, that is between
pseudofunctors `F` and `G` from `B` to `C`: a 1-morphism `σ.app a : F a ⟶ G a` for every object
`a` of `B` and a 2-morphism `σ.naturality f : F f ≫ σ.app b ⟶ σ.app a ≫ G f` for every
1-morphism `f : a ⟶ b`, not required to be invertible, natural in `f` and compatible with the
identities and the composition of 1-morphisms through the structure 2-isomorphisms of `F` and
`G`. Composition `≫` is written in diagrammatic order, so `F f ≫ σ.app b` is `F f` followed
by `σ.app b`. This is Mathlib's `Oplax.OplaxTrans` of the underlying oplax functors.

See more: schommer-pries-thesis-2d-extended-tqft p.277
See more: schommer-pries-thesis-2d-extended-tqft p.276 -/
abbrev OplaxTrans (F G : Pseudofunctor B C) : Type max u₁ v₁ v₂ w₂ :=
  Oplax.OplaxTrans F.toOplax G.toOplax

end CategoryTheory.Pseudofunctor
