import Canon.DerivedGeometry.CechPrestack
import Canon.DerivedGeometry.DerivedStack

/-!
# The stackified geometric realisation of a simplicial prestack

A groupoid object `S` of the infinity-category of prestacks has the stack `L(|S|)` as its quotient:
the stackification of its geometric realisation.  The quotient is one of spaces: for a group that
acts on a point it is the classifying stack of the group.

## Main definition

* `ComplementaryLemmas.IsStackifiedRealization S η`: the map `η` exhibits a prestack as `L(|S|)`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k]

/-- A map `η` to a prestack `Z` from the points of all levels of a simplicial prestack `S`
*exhibits `Z` as the stackified realisation* `L(|S|)` if `Z` is a derived stack and maps from `Z` to
each derived stack are the same, by restriction along `η`, as maps from `S`.

See more: gaitsgory-rozenblyum-vol1 p.160
Convention: the source forms `L(|S|)` for groupoid objects, and the definition does not ask `S` to be one; a map from the points of all levels to a prestack is a map from the geometric realisation `|S|`, so that `L(|S|)` is given, up to equivalence, by the universal property of both steps at once; simplicial objects are given strictly, by maps of left fibrations over animated algebras. -/
def IsStackifiedRealization (S : SimplicialObject (Prestack k)) {Z : Prestack k}
    (η : Prestack.totalPoints S ⟶ Z.obj) : Prop :=
  SSet.IsUniversalMapTo IsDerivedStack η

end ComplementaryLemmas
