import Canon.GaussDiagram.Reidemeister

/-!
# The virtual Reidemeister moves on Gauss diagrams

The three Reidemeister moves of plane diagrams, read on Gauss diagrams, make sense for every Gauss
diagram, realizable or not.  This file names the relation "the two Gauss diagrams differ by one
such move", in which each move may be applied in either direction.

## Main definitions

* `GaussDiagramB.IsVirtualReidemeisterMove`: one of the two Gauss diagrams arises from the other by
  one of the moves `VΩ1`, `VΩ2`, `VΩ3`.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The Gauss diagrams `D` and `D'` differ by one virtual Reidemeister move, applied in either
direction: one of the two diagrams arises from the other by `VΩ1`, the insertion of one arrow
whose two ends are neighbours, or by `VΩ2`, the insertion of two arrows of opposite signs whose
tails are neighbours and whose heads are neighbours, or by `VΩ3`, the exchange of the two ends on
each of the three arcs of a triangle of arrows.

See more: cdm-vassiliev-book p.35
Convention: the diagram has any number `n` of circles, the source's case being `n = 1`; the arrows of a diagram are numbered, and a move allows any renumbering of them; the two versions of `VΩ3` are the two cyclic orders of its three arcs, and both are moves. -/
def IsVirtualReidemeisterMove (D D' : GaussDiagramB n) : Prop :=
  (VirtualEquiv.IsOmega1Move D D' ∨ VirtualEquiv.IsOmega2Move D D' ∨
      VirtualEquiv.IsOmega3Move D D') ∨
    VirtualEquiv.IsOmega1Move D' D ∨ VirtualEquiv.IsOmega2Move D' D ∨
      VirtualEquiv.IsOmega3Move D' D

instance (D D' : GaussDiagramB n) : Decidable (D.IsVirtualReidemeisterMove D') := by
  unfold IsVirtualReidemeisterMove; exact instDecidableOr

end GaussDiagramB
