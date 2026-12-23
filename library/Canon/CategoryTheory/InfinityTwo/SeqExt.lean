import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Squares
import Canon.CategoryTheory.InfinityTwo.Functor.Replacement

/-!
# The extended simplicial category of an (∞,2)-category

The simplicial ∞-category `Seq_•(S)` has as morphisms of its level `n` the transformations of
strings of `n` 1-morphisms that are invertible on objects. In the extended simplicial category
`Seqext_•(S)` the components on objects are arbitrary 1-morphisms.

## Main definitions

* `CategoryTheory.SimplicialObject.gridObject H`: the grids in a simplicial object `H`.
* `CategoryTheory.SimplicialObject.seqExt S`: the extended simplicial category of `S`.
-/

universe u

noncomputable section

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SimplicialObject

/-- The simplicial object whose level `n` is the simplicial set of the maps `[m] ⊛ [n] ⟶ H` out of
the Gray products. -/
def gridObject (H : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  Functor.curry.obj (Prod.swap _ _ ⋙ (prodOpEquiv _).inverse ⋙
    ComplementaryLemmas.TwoCategory.gray.op ⋙ yoneda.obj H)

/-- The extended simplicial category `Seqext_•(S)` of an (∞,2)-category `S`. An `m`-simplex of the
∞-category `Seqext_n(S)` is a functor `[m] ⊛ [n] ⟶ S`. So the objects of `Seqext_n(S)` are the
strings of `n` 1-morphisms of `S`, and its morphisms are the rows of `n` squares of 1-morphisms, each
filled by a 2-morphism. The functors to `S` are the maps of simplicial objects to the replacement
of `S`. -/
def seqExt (S : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  gridObject (AdditionalLemmas.InfinityTwo.replacement S)

end CategoryTheory.SimplicialObject

end
