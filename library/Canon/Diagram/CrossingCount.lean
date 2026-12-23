import Canon.Diagram.Plane

/-!
# The number of crossings of a link diagram

`Diagram.PlaneDiagram.crossingCount D` is the number `c(D)` of crossings of the plane diagram `D`
of a link with any number of components.
-/

namespace Diagram.PlaneDiagram

/-- The number `c(D)` of crossings of a link diagram `D`: the number of double points of the plane
diagram `D`, a natural number.  It belongs to the diagram, not to the link: no minimum over the
diagrams of a link is taken.

Convention: a link diagram is a plane diagram with any number `n ≥ 0` of components; it has finitely many crossings, so `c(D)` is their actual number.

See more: coward-lackenby-upper-bound p.1
See more: coward-lackenby-upper-bound p.2
See more: coward-lackenby-upper-bound p.1 -/
noncomputable def crossingCount {n : ℕ} (D : PlaneDiagram n) : ℕ :=
  D.crossingNumber

end Diagram.PlaneDiagram
