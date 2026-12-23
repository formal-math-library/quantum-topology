/-
The underlying (∞,1)-category of an (∞,2)-category.
-/
import Canon.CategoryTheory.InfinityTwo.Basic

/-!
# The underlying `(∞,1)`-category of an `(∞,2)`-category

An `(∞,2)`-category is given by its simplicial object of strings of composable 1-morphisms, whose
levels are `(∞,1)`-categories. An `(∞,1)`-category is given in the same way by a simplicial space.
Regarding simplicial spaces as simplicial objects of `(∞,1)`-categories has a right adjoint, which
takes the core in every level: it keeps all objects and 1-morphisms and only the invertible
2-morphisms.

## Main definitions

* `CategoryTheory.SimplicialObject.underlyingOneCatFunctor`: `S ↦ S^(1-Cat)`, on simplicial
  objects of strings.
-/

universe u

namespace CategoryTheory.SimplicialObject

/-- The functor `S ↦ S^(1-Cat)` that sends an `(∞,2)`-category, given by its simplicial object
`Seq_•(S)` of strings of composable 1-morphisms, to its underlying `(∞,1)`-category, given by the
simplicial object `Seq_•(S^(1-Cat))`: in every level the core, formed by the simplices all of
whose edges are invertible. A map of simplicial objects restricts to the cores, invertible edges
going to invertible edges.

See more: gaitsgory-rozenblyum-vol1 p.474
See more: gaitsgory-rozenblyum-vol1 p.474
Convention: an (∞,2)-category is its simplicial object of quasicategories (`IsInfinityTwoCategory`), an (∞,1)-category its simplicial object of spaces; the functor is stated on all simplicial objects of simplicial sets, where the same formula is the definition. -/
def underlyingOneCatFunctor : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (SimplicialObject.whiskering SSet.{u} SSet.{u}).obj SSet.coreFunctor

end CategoryTheory.SimplicialObject
