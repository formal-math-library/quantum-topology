/-
Knot diagrams: the link diagrams with one component.
-/
import Canon.Diagram.Basic

/-!
# Knot diagrams

A knot diagram is a link diagram in the plane whose link has one component.  The components are
those of the link, followed along the arcs and straight across the crossings; a diagram drawn in
one piece may have several.

## Main definitions

* `Diagram.PD.IsKnotDiagram D`: the code `D` is a link diagram in the plane and has one
  component.
-/

namespace Diagram

namespace PD

/-- A knot diagram: a link diagram having one component.  The code is a link diagram in the
plane: its arcs pair the ends at the crossings as on a sphere, by Euler's count of the faces
(`Diagram.IsPlanarPairing`, which every code satisfies).  The components counted are those of
the link it draws: the closed curves obtained by following the arcs straight across the
crossings, and the loops without crossings.  The trivial knot diagram, a single loop without
crossings, is a knot diagram.

See more: hass-lagarias-pippenger-complexity p.8 -/
def IsKnotDiagram (D : PD) : Prop := IsPlanarPairing D.edge ∧ D.numComponentsB = 1

instance (D : PD) : Decidable D.IsKnotDiagram := by
  unfold IsKnotDiagram
  infer_instance

end PD

end Diagram
