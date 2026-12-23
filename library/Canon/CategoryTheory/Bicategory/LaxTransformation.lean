import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax

/-!
# Lax transformations between homomorphisms of bicategories

A lax transformation between two homomorphisms of bicategories (pseudofunctors) has the data and
the axioms of a pseudonatural transformation, except that the 2-morphisms that it attaches to
the 1-morphisms need not be invertible.

## Main definition

* `CategoryTheory.Pseudofunctor.LaxTrans F G`: the lax transformations from `F` to `G`. These
  are the lax transformations of Mathlib, `CategoryTheory.Lax.LaxTrans`, between the lax functors
  that underlie `F` and `G`.
-/

namespace CategoryTheory.Pseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A *lax transformation* `σ : F ⟶ G` between homomorphisms of bicategories, that is between
pseudofunctors `F` and `G` from `B` to `C`: a 1-morphism `σ.app a : F a ⟶ G a` for every object
`a` of `B` and a 2-morphism `σ.naturality f : σ.app a ≫ G f ⟶ F f ≫ σ.app b` for every
1-morphism `f : a ⟶ b`, not required to be invertible, natural in `f` and compatible with the
composition of 1-morphisms and with the identity 1-morphisms through the structure
2-isomorphisms of `F` and `G`, the associators and the unitors.

Convention: 1-morphisms compose in diagrammatic order, so `σ.app a ≫ G f` is `σ.app a` followed by `G f`, and the structure 2-isomorphisms of `F` and `G` enter in the direction `F f ≫ F g ⟶ F (f ≫ g)` and `𝟙 (F a) ⟶ F (𝟙 a)`, the inverses of the stored `F.mapComp f g` and `F.mapId a`, as in `Pseudofunctor.toLax`.

See more: schommer-pries-thesis-2d-extended-tqft p.277
See more: schommer-pries-thesis-2d-extended-tqft p.276 -/
abbrev LaxTrans (F G : Pseudofunctor B C) : Type max u₁ v₁ v₂ w₂ :=
  Lax.LaxTrans F.toLax G.toLax

end CategoryTheory.Pseudofunctor
