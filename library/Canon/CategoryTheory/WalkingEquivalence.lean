import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# The walking equivalence

The walking equivalence `J` is the category with two objects and exactly one morphism between any
two of them. Its underlying category is Mathlib's `CategoryTheory.WalkingIso`.

## Main definitions

* `CategoryTheory.walkingEquivalence`: the category `J`, as an object of `Cat`.
-/

namespace CategoryTheory

/-- The walking equivalence `J`, also called the free-living isomorphism, as a small category:
it has the two objects `WalkingIso.zero` and `WalkingIso.one`, and every ordered pair of objects
is joined by exactly one morphism. It is Mathlib's category `WalkingIso`, the codiscrete category
on a type with two elements.

See more: gepner-heine-street-roberts p.34
See more: groth-short-course p.17 -/
def walkingEquivalence : Cat.{0, 0} := Cat.of WalkingIso.{0}

end CategoryTheory
