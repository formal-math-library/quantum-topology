import Canon.AlgebraicGeometry.Adic.PreAdicYoneda
import Canon.AlgebraicGeometry.Adic.SpaInd

/-!
# Pre-adic spaces

A pre-adic space is an object of the category `(V)_ind` that is locally the adic spectrum
`Spa^ind(A, A⁺)` of a complete Huber pair. Its functions form a sheaf of ind-topological rings, and
its morphisms are those of `(V)_ind`: on functions they are maps of ind-topological rings.

## Main definitions

* `ComplementaryLemmas.PreAdic.restrict`: the restriction of an object of `(V)_ind` to an open subset.
* `ComplementaryLemmas.PreAdic.IsPreAdic`: the pre-adic spaces among the objects of `(V)_ind`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace ComplementaryLemmas.PreAdic

/-- The restriction of an object `X` of `(V)_ind` to an open subset `U`: the subspace `U`, the
restricted sheaf of ind-topological rings and the valuations at the points of `U`. -/
def restrict (X : IndValuedTopRingedSpace.{u}) (U : Opens X.carrier) :
    IndValuedTopRingedSpace.{u} where
  toSheafedSpace := X.toSheafedSpace.restrict U.isOpenEmbedding
  valuation x V hx := X.valuation x.1 (U.isOpenEmbedding.isOpenMap.functor.obj V) ⟨x, hx, rfl⟩
  valuation_map x _ _ i hx :=
    X.valuation_map x.1 (U.isOpenEmbedding.isOpenMap.functor.map i) ⟨x, hx, rfl⟩

/-- A *pre-adic space*: an object `X` of `(V)_ind` in which every point has an open neighbourhood
`U` such that the restriction of `X` to `U` is isomorphic in `(V)_ind` to the adic spectrum
`Spa^ind(A, A⁺)` of a complete Huber pair.

See more: standard textbooks
See more: scholze-weinstein-berkeley p.34 -/
def IsPreAdic (X : IndValuedTopRingedSpace.{u}) : Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    ∃ P : CompleteHuberPair.{u}, Nonempty (restrict X U ≅ Spa.spaInd P.pair)

end ComplementaryLemmas.PreAdic
