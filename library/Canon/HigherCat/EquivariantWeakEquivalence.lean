/-
Weak equivalences of simplicial sets with an action of a simplicial monoid.
-/
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Weak equivalences of spaces with an action

For a simplicial monoid `G` the simplicial sets with an action of `G` are the objects of
`CategoryTheory.Mod SSet G`, their maps being the equivariant maps. Such a map is a weak
equivalence when it is one of simplicial sets, the action forgotten. These are the weak
equivalences of the projective model structure, for which the free actions are cofibrant and
homotopy fixed points are invariant. They see neither fixed points nor orbits.

## Main definitions

* `HigherCat.IsEquivariantWeakEquivalence f`: the equivariant map `f` is a weak equivalence of
  simplicial sets with an action.
-/

open CategoryTheory MonoidalCategory

universe u

namespace HigherCat

variable {G : SSet.{u}} [MonObj G]

/-- An equivariant map `f : P ⟶ Q` of simplicial sets with an action of a simplicial monoid `G`
is a weak equivalence of simplicial sets with an action of `G` when its underlying map of
simplicial sets is a weak homotopy equivalence. Such a map need not have an equivariant inverse
up to homotopy, and need not be bijective on fixed simplices.

See more: standard textbooks
See more: grady-pavlov-geometric-cobordism-hypothesis p.21
Convention: the weak equivalences are those of the projective model structure, tested on the underlying simplicial sets and not on fixed points (naive rather than genuine ones); formed for every simplicial monoid, a simplicial group being the main case. -/
def IsEquivariantWeakEquivalence {P Q : Mod SSet.{u} G} (f : P ⟶ Q) : Prop :=
  IsWeakEquivalence f.hom

end HigherCat
