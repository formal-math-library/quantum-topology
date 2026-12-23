/-
Alternating link diagrams, for the codes of link diagrams.
-/
import Canon.Diagram.Alternating

/-!
# Alternating link diagrams

A link diagram is alternating when overcrossings and undercrossings are met in turn along each of
its components.  In terms of a checkerboard shading of the regions of the diagram and of the
signed graph of the shaded diagram (the Tait graph), whose vertices are the shaded regions and
whose edges are the crossings, this says that all crossings of a connected piece of the diagram
have the same sign; the signs of two pieces may differ.

## Main definitions

* `Diagram.PD.IsAlternatingDiagram D`: the link diagram `D` is alternating.
-/

namespace Diagram

namespace PD

/-- The link diagram `D` is alternating.  Along every component of the diagram overcrossings and
undercrossings are met in turn: every arc joins an end of the overcrossing strand of a crossing
to an end of the undercrossing strand of a crossing.  For a checkerboard shading of the regions of
the diagram, whose signed graph has the crossings as its edges, each with the sign given by the
position of its overcrossing strand relative to the shaded regions, this is the condition that all
crossings of each connected piece of the diagram have the same sign, while two pieces may have
different signs.

See more: purcell-hyperbolic-knot-theory p.25
See more: purcell-hyperbolic-knot-theory p.237
See more: purcell-hyperbolic-knot-theory p.25
Convention: alternation is stated along the strands, as on the source's pages: every arc joins an over end to an under end. For any checkerboard shading this says that the crossings of each connected piece have one sign in the signed graph; a diagram without crossings is alternating. -/
def IsAlternatingDiagram (D : PD) : Prop :=
  D.IsAlternating

instance (D : PD) : Decidable D.IsAlternatingDiagram := by
  unfold IsAlternatingDiagram; infer_instance

end PD

end Diagram
