import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges

/-!
# The map of a quasi-coherent sheaf along a map of points

A quasi-coherent sheaf gives a module at each dg point and along each map of dg points a
semilinear map of those modules, whose extension is a quasi-isomorphism.

## Main definitions

* `DerivedGeometry.Prestack.IsMapAlong Y F E f`: the map `f` is the one that `F` gives along `E`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map `f` of semifree modules over semifree algebras is the map that the sheaf `F` gives
along the map `E` of dg points: the two are one edge of the family of modules.

See more: gaitsgory-rozenblyum-vol1 p.178
Convention: the identification of the pullback of the module at the first point with that at the second is read as the semilinear map that it comes from, and equality of edges is asked, not homotopy. -/
def IsMapAlong (Y : Prestack k) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') {P Q : SemifreePair k}
    (f : P ⟶ Q) : Prop :=
  SemifreePair.edge f = (sectionMap Y F).app _ E.edge

end DerivedGeometry.Prestack
