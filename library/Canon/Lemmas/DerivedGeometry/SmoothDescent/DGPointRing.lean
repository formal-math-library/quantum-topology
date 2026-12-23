import Canon.DerivedGeometry.DGPointRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing

/-!
# The ring of the point under a dg point

`H₀` of the algebra of a dg point is the ring of its point, the class of a cycle going to its
component, naturally in the dg point.

## Main definitions and results

* `DerivedGeometry.Prestack.dgPoints.pointRingEquiv`;
* `DerivedGeometry.Prestack.dgPoints.pointRingEquiv_toZeroHomology`;
* `DerivedGeometry.Prestack.dgPoints.pointMap_pointRingEquiv`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- `H₀` of the algebra of a dg point is the ring of the point under it. -/
def dgPoints.pointRingEquiv (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k]
      pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w) :=
  dgPoints.piZeroEquiv w

/-- It sends the class of a cycle to its component. -/
theorem dgPoints.pointRingEquiv_toZeroHomology (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (algebraOf ((dgPoints.algebra Y).app _ w)).1) :
    dgPoints.pointRingEquiv w (toZeroHomology _ a) = dgPoints.cycleComponent w a :=
  eq_of_heq ((trans_algEquivOfEq_heq (zeroHomologyEquiv _ _) _ _).trans (cast_heq _ _).symm)

/-- Along a map of dg points the rings of the points map as `H₀` does. -/
theorem dgPoints.pointMap_pointRingEquiv {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge)
    (x : (algebraOf ((dgPoints.algebra Y).app _ v)).1.zeroHomology) :
    (pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y))).hom
        (dgPoints.pointRingEquiv v x) =
      dgPoints.pointRingEquiv w (zeroHomologyMap f x) :=
  dgPoints.pointMap_piZeroEquiv E hE (E.map (dgPoints.point Y)) rfl x

end DerivedGeometry.Prestack

end
