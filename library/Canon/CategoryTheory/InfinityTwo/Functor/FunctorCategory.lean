/-
The (∞,2)-category of functors between two (∞,2)-categories.
-/
import Canon.CategoryTheory.InfinityTwo.Functor.Replacement

/-!
# The (∞,2)-category of functors

An (∞,2)-category `T` is given by the simplicial object `n ↦ Seq_n(T)`. Simplicial objects have an
internal hom, but for two (∞,2)-categories it is not yet the (∞,2)-category of functors between
them, for two reasons.

The maps of simplicial objects to `T` need not account for all functors to `T`, since they commute
with the simplicial operators on the nose. They do after `T` is replaced by an equivalent simplicial
object: its `n`-th level consists of the coCartesian sections of `T` over the simplices of `Δ[n]`.

The level `0` of the internal hom is not a space. It has edges that are not invertible, like the
simplicial object of a double category. The simplices whose edges are invertible at the objects form
a simplicial object with a space of objects.

## Main definitions

* `CategoryTheory.SimplicialObject.functorTwoCategory S T`: the (∞,2)-category of functors.
-/

universe u

noncomputable section

namespace CategoryTheory.SimplicialObject

open AdditionalLemmas.InfinityTwo

/-- The (∞,2)-category `Funct(S, T)` of functors from `S` to `T`: a map to it from an (∞,2)-category
`X` is the same as a functor `S × X ⟶ T`. It is the internal hom of the simplicial objects, changed
in two places. The target is replaced by an equivalent one, because strict maps to `T` itself need
not give all functors. And in each level only those simplices stay whose edges are invertible at the
objects: the level `0` of the internal hom also contains transformations that are the identity on
objects but not invertible on 1-morphisms, and these are no equivalences of functors.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §2.5.4.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 10, §0.3.6, prose.
Catalogue: ht-def-functor-2-category. -/
def functorTwoCategory (S T : SimplicialObject SSet.{u}) : SimplicialObject SSet.{u} :=
  withSpaceOfObjects (internalHom S (replacement T))

end CategoryTheory.SimplicialObject

end
