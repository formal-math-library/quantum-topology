/-
Positive knots and links.
-/
import Canon.Diagram.Positive
import Canon.Diagram.Presents

/-!
# Positive knots

A knot is positive when it admits a diagram all of whose crossings are positive.

## Main definitions

* `Knot.IsPositive`: a link in the 3-sphere, directed by its parametrization, has a diagram all
  of whose crossings are positive.
-/

open scoped Manifold

namespace Knot

/-- A knot in the 3-sphere is *positive* when it admits a planar diagram with all positive
crossings: some oriented code `(P, o)` is a diagram of it, in the sense of
`Diagram.PD.IsDiagramOfSphere`, and every crossing of `(P, o)` is positive, in the sense of
`Diagram.PD.IsPositive`.

The definition is stated for a link `L` with any number of components, directed by its
parametrization, since the sign of a crossing between two components depends on their
directions.  For a knot the sign of a crossing is the same for both directions, so that being
positive is a property of the knot without its direction.

See more: rasmussen-slice-genus p.1
Convention: stated for directed links with any number of components, the diagram carrying the directions of the parametrizations; the source's knots are the case of one component, where the direction does not matter. -/
def IsPositive {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o L ∧ P.IsPositive o

end Knot
