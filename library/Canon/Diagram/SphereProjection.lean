/-
Plane diagrams of knots and links of the 3-sphere.
-/
import Canon.Diagram.Projection
import Canon.Knot.Sphere

/-!
# Diagrams of knots of the 3-sphere

A plane diagram `D` is the picture of a link of `ℝ³` seen from above.  The 3-sphere is `ℝ³` with
one point added, so `D` is also the picture of a link of the 3-sphere: the link of `ℝ³` is carried
into the sphere by the inverse stereographic projection, an orientation-preserving homeomorphism
from `ℝ³` onto the complement of a point.  A knot of the sphere is a subset of the sphere here:
neither a direction nor, for links, a numbering of the components is part of it.

## Main definitions

* `Diagram.PlaneDiagram.IsDiagramOfSphere D K`: the plane diagram `D` is a diagram of the link `K`
  of the 3-sphere; for one component, of the knot `K`.
-/

open scoped Manifold

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The plane diagram `D` is a diagram of the link `K` of the 3-sphere, written `D = D(K)` for a
knot `K`: `D` is a diagram of a link `L` of `ℝ³` (`Diagram.PlaneDiagram.IsDiagramOf`), and the
image `L.toSphere` of `L` under the inverse stereographic projection, an orientation-preserving
homeomorphism from `ℝ³` onto the complement of a point of the sphere, is the link `K` as an
unoriented link with unnumbered components (`Knot.Link.UnorientedEquivalent`): the two are
isotopic in the sphere after a relabelling of the components and the reversal of some of them.
A knot diagram and a knot are the case of one component; a diagram of a knot and the same
diagram run through backwards are then diagrams of the same knots.

See more: standard textbooks
Convention: a link of the sphere is a parametrized link of which only the image counts, up to isotopy: the homeomorphism from `ℝ³` onto the complement of a point is `Knot.stereoInv` followed by an isotopy of the sphere, and the numbering and the directions of the components play no role. -/
def IsDiagramOfSphere (D : PlaneDiagram n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
    D.IsDiagramOf L ∧ L.toSphere.UnorientedEquivalent K

end PlaneDiagram

end Diagram
