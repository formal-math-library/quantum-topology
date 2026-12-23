import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Semi-simplicial objects

A semi-simplicial object of a category `C` is a contravariant functor to `C` from the category
`SemiSimplexCategory` of the ordinals `⦋n⦌ₛ` and their order-preserving injections. Those of the
category of topological spaces are the Δ-complexes `AlgebraicTopology.DeltaComplex`.

## Main definitions

* `CategoryTheory.SemiSimplicialObject C`: semi-simplicial objects of `C`.
* `CategoryTheory.SemiSimplicialObject.restriction C`: the functor that forgets the degeneracies
  of a simplicial object.
-/

universe v u

open Simplicial

namespace CategoryTheory

/-- A semi-simplicial object of a category `C`: a functor to `C` from the opposite of the category
of the finite nonempty ordinals and their order-preserving injections. It has an object for each
`n` and, covariantly in the opposite category, a morphism for each injection; there are no
degeneracies.

See more: dugger-hocolim-primer p.95
Convention: the category Δf of cofaces is Mathlib's `SemiSimplexCategory`, whose objects are the natural numbers `n`, read as `[n] = {0 < ⋯ < n}`, and whose morphisms `n ⟶ k` are exactly the order embeddings `Fin (n + 1) ↪o Fin (k + 1)`, that is the order-preserving injections; the target category is arbitrary, a Δ-complex being the case of topological spaces. -/
abbrev SemiSimplicialObject (C : Type u) [Category.{v} C] : Type (max v u) :=
  SemiSimplexCategoryᵒᵖ ⥤ C

/-- The restriction of simplicial objects of `C` to the order-preserving injections: it forgets
the degeneracies and keeps objects and faces. -/
abbrev SemiSimplicialObject.restriction (C : Type u) [Category.{v} C] :
    SimplicialObject C ⥤ SemiSimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj SemiSimplexCategory.toSimplexCategory.op

end CategoryTheory
