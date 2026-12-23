import Canon.GaussDiagram.Realizable

/-!
# Realizable Gauss diagrams of knots

`GaussDiagramB.IsKnotRealizable G` says that the Gauss diagram `G` on one circle is realizable: it
is the Gauss diagram of some plane diagram of an oriented knot.
-/

namespace GaussDiagramB

/-- The Gauss diagram `G` on one circle is realizable: it is the Gauss diagram of some plane
diagram of an oriented knot.  The points of the Gauss diagram are the parameters at which the plane
diagram crosses itself, the arrow of a crossing runs from the parameter of the overcrossing to the
parameter of the undercrossing, and its sign is the local writhe of the crossing.

Convention: a Gauss diagram is taken up to the numbering of its arrows, and its circle is read up to rotation, which is the identification of Gauss diagrams by orientation preserving homeomorphisms of the circle; the plane diagram is a parametrized plane diagram with one component.

See more: cdm-vassiliev-book p.34
See more: cdm-vassiliev-book p.34 -/
def IsKnotRealizable (G : GaussDiagramB 1) : Prop :=
  ∃ D : Diagram.PlaneDiagram 1, D.HasGaussDiagram G

end GaussDiagramB
