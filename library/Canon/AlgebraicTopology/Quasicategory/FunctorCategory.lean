/-
The functor ∞-category `Fun(X, C)` of a simplicial set into an ∞-category.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The functor ∞-category `Fun(X, C)`

For simplicial sets `X` and `C`, the simplicial set `SSet.Fun X C` is the internal hom from `X`
to `C` in the cartesian closed category of simplicial sets: its `n`-simplices are the maps
`X ⊗ Δ[n] ⟶ C`, so that its vertices are the maps `X ⟶ C`.  When `C` is an ∞-category (a
quasi-category) this is the ∞-category of functors from `X` to `C`; Mathlib proves that it is
again a quasi-category, for every simplicial set `X`.

## Main definitions

* `SSet.Fun X C`: the simplicial set of maps from `X` to `C`, Mathlib's `(ihom X).obj C`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace SSet

/-- The functor ∞-category `Fun(X, C)` of a simplicial set `X` into an ∞-category `C`: the
internal hom from `X` to `C` in the category of simplicial sets, that is, the simplicial set with
the universal property that maps `K ⟶ Fun X C` correspond to maps `X ⊗ K ⟶ C`; its vertices are
the maps of simplicial sets `X ⟶ C`.  For ∞-categories `D` and `C`, the functor ∞-category
`Fun(D, C)` is `Fun D C` for the underlying simplicial sets.

See more: abghr-infinity-categorical-thom p.7
See more: abghr-infinity-categorical-thom p.7
Convention: this is Mathlib's `(ihom X).obj C`, defined for every simplicial set `C`; it is a quasi-category when `C` is one (Mathlib's instance), which is the case that the source names. -/
abbrev Fun (X C : SSet.{u}) : SSet.{u} :=
  (ihom X).obj C

end SSet
