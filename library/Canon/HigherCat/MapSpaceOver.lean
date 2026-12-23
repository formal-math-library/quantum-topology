import Canon.HigherCat.HomotopyFiberProduct

/-!
# The space of maps over a base

For two maps `φ : M ⟶ X` and `ψ : N ⟶ X` of simplicial sets, the space of maps from `M` to
`N` over `X` is the homotopy fibre, over the point `φ`, of post-composition with `ψ` from the
mapping space `Map(M, N)` to the mapping space `Map(M, X)`. Its points are the maps
`f : M ⟶ N` together with a homotopy from `f ≫ ψ` to `φ`.

## Main definitions

* `HigherCat.mapSpaceOver φ ψ`: the space `Map_{/X}(M, N)` of maps from `M` to `N` over `X`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {M N X : SSet.{u}}

/-- The point of the mapping space `Map(M, X)`, the internal hom of simplicial sets, that is
given by a map `φ : M ⟶ X`. -/
noncomputable def ihomPoint (φ : M ⟶ X) : Δ[0] ⟶ (ihom M).obj X :=
  MonoidalClosed.curry (fst M Δ[0] ≫ φ)

/-- The space `Map_{/X}(M, N)` of maps from `M` to `N` over `X`, for two maps `φ : M ⟶ X` and
`ψ : N ⟶ X` of simplicial sets: the homotopy fibre product of post-composition with `ψ`, from
the mapping space `Map(M, N)` to the mapping space `Map(M, X)`, and of the point `φ` of
`Map(M, X)`. A point of it is a map `f : M ⟶ N` together with a homotopy from `f ≫ ψ` to `φ`.

See more: ayala-francis-primer p.8
Convention: spaces are simplicial sets, meant to be Kan complexes, and mapping spaces are internal homs; the homotopy pullback is the path-space model `hoPullback`, so the homotopy of a point runs from `f ≫ ψ` to `φ`. -/
noncomputable def mapSpaceOver (φ : M ⟶ X) (ψ : N ⟶ X) : SSet.{u} :=
  hoPullback ((ihom M).map ψ) (ihomPoint φ)

end HigherCat
