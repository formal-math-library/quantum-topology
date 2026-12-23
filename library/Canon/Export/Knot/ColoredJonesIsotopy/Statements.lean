import Canon.Diagram.Presents
import Canon.LinkPoly.ColoredJones

/-!
# Isotopy invariance of the coloured Jones polynomials of knots
-/

open scoped Manifold

namespace Export

/-- Two diagrams of isotopic links in the 3-sphere, the first a knot, have the same coloured
Jones polynomial for every colour.

Catalogue: qt-thm-w-export-coloredjones-eq-of-isisotopic
Convention: a knot diagram is a diagram of a link with one component; ambient isotopy is smooth isotopy of parametrized links, the same by isotopy extension; the colour is the dimension of the irreducible representation, a natural number. -/
theorem coloredJones_eq_of_isotopic (D D' : Diagram.PD) (o : D.Orientation)
    (o' : D'.Orientation)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : D.IsDiagramOfSphere o L) (hL' : D'.IsDiagramOfSphere o' L')
    (h : L.IsotopicB L') (n : ℕ) :
    LinkPoly.coloredJones D o n = LinkPoly.coloredJones D' o' n := sorry

end Export
