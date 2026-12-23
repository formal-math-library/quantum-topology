import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.QCoh

/-!
# The point on an ordinary algebra under a dg point of a de Rham prestack

A dg point of the de Rham prestack of a prestack in groupoids `X` has under it a point of `X` over
the reduced quotient of `π₀` of its algebra.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.classicalPoints X`: the map to the points of `X`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The classical points under the dg points of the de Rham prestack. -/
def classicalPoints (X : ClassicalPrestack k) :
    (Prestack.dgPoints X.deRham : SSet.{u + 1}) ⟶ nerve X.obj :=
  ((Prestack.dgPoints X.deRham).ι ≫ fst _ _) ≫
    (fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

end DerivedGeometry.ClassicalPrestack

end
