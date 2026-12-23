import Canon.Export.Knot.ColoredJonesIsotopy.Statements
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance

/-!
# Isotopy invariance of the coloured Jones polynomials of knots: proof
-/

open scoped Manifold

namespace Export

/-- Two diagrams of isotopic links in the 3-sphere, the first a knot, have the same coloured
Jones polynomial for every colour.

Route: the brackets of the cables of a knot diagram depend only on the knot and the writhe, and
closed braids give the knot diagrams of every writhe with the same coloured Jones polynomials
(`LinkPoly.coloredJones_eq_of_isDiagramOfSphere`).  -/
theorem coloredJones_eq_of_isotopic_proved (D D' : Diagram.PD) (o : D.Orientation)
    (o' : D'.Orientation)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : D.IsDiagramOfSphere o L) (hL' : D'.IsDiagramOfSphere o' L')
    (h : L.IsotopicB L') (n : ℕ) :
    LinkPoly.coloredJones D o n = LinkPoly.coloredJones D' o' n :=
  LinkPoly.coloredJones_eq_of_isDiagramOfSphere h hL hL' n

end Export
