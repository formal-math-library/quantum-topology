import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.Orbifold.PointModel

/-!
# The triangulation of the positive point

The positive point has an ordered triangulation by one positive vertex.

## Main definitions

* `DefectTQFT.PointModel.point`: the ordered triangulation of the positive point.
-/

noncomputable section

namespace DefectTQFT.PointModel

attribute [local instance] uniquePointCarrier uniquePointVertex uniquePointSimplex

/-- An ordered triangulation of the positive point. -/
def point : OrderedTriangulation BordismB.point :=
  ⟨pointTriangulation, isOfClass_pointTriangulation, fun _ => 1, isFundamentalCycle_point⟩

end DefectTQFT.PointModel

end
