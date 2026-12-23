/-
Blackboard cables of combinatorial link diagrams.
-/
import Canon.Lemmas.Diagram.CablePlanarGeneral

/-!
# Blackboard cables of link diagrams

A cable of a link diagram replaces every component of the link by a number of parallel copies of
itself, drawn side by side in the plane of the diagram.  The number of copies may differ from one
component to the next, and a component may be removed altogether.  Every arc becomes a band of
parallel arcs, and a crossing of a strand drawn `r` times with a strand drawn `s` times becomes a
grid of `r * s` crossings of the same kind.

## Main definitions

* `Diagram.PD.cable`: the blackboard cable of a diagram with prescribed numbers of copies of the
  components.

## Implementation notes

The crossings of the cable and the arcs between them are described in
`Canon/Diagram/CableArc.lean` (`Diagram.PD.cableArc`).  For every diagram and all numbers of
copies these arcs pair the darts of the cable (`Diagram.PD.cableArc_cableArc`,
`Diagram.PD.cableArc_ne` in `Canon/Lemmas/Diagram/CableArc.lean`) and are the arcs of a diagram
in the plane (`Diagram.PD.isPlanarPairing_cableArc` in
`Canon/Lemmas/Diagram/CablePlanarGeneral.lean`), so they are the arcs of the cable.
-/

namespace Diagram

namespace PD

/-- The blackboard cable of a diagram in which the component `i` is replaced by `m i` parallel
copies of itself, drawn side by side in the plane of the diagram; a component with `m i = 0` is
removed.  A crossing `c` of the diagram at which the strand through the darts `1` and `3` is
drawn `r` times and the strand through the darts `0` and `2` is drawn `s` times gives the `r * s`
crossings `(c, a, b)` of the `a`-th copy of the first strand with the `b`-th copy of the second,
all with the over strand of `c`; the copies of the first strand are counted from the side of the
dart `0` towards the dart `2`, those of the second from the side of the dart `3` towards the dart
`1`.  The arcs of the cable (`Diagram.PD.cableArc`) run beside the strands of the diagram,
straight across the crossings at which the other strand has been removed; they pair the darts of
the cable (`Diagram.PD.cableArc_cableArc`, `Diagram.PD.cableArc_ne`) and are the arcs of a
diagram in the plane (`Diagram.PD.isPlanarPairing_cableArc`).  A component without crossings
gives `m i` such components, and so does a component all of whose crossings are with removed
components.

See more: futer-kalfagianni-purcell-slopes p.4
See more: detcherry-kalfagianni-yang-tv-volume p.5
Convention: the number of copies is prescribed for each component separately, and a component with no copy is removed; the cable with k parallel copies of every component is D.cable fun _ => k. -/
def cable (D : PD) (m : D.Component → ℕ) : PD where
  numCrossings := ∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)
  edge := D.cableArc m
  edge_edge := D.cableArc_cableArc m
  edge_ne := D.cableArc_ne m
  isOver d := D.isOver ((D.cableTriple m d.1).1, d.2)
  isOver_rot c i := D.isOver_rot (D.cableTriple m c).1 i
  loops := ∑ i : D.Component,
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 then m i else 0
  planar := D.isPlanarPairing_cableArc m

end PD

end Diagram
