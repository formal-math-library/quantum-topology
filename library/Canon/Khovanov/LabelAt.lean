/-
The label that an enhanced state gives to the circle through a point of the diagram.
-/
import Canon.Khovanov.Basic

/-!
# The label of the circle through a point

An enhanced state of a diagram marks every circle of a smoothing by `1` or `x`.  To compare
enhanced states of two diagrams that agree outside a disc, as in the proofs that Khovanov
homology is invariant under the Reidemeister moves, one reads the marks at points of the
diagram: at the ends of the arcs at the crossings, and on the components without crossings.

## Main definitions

* `KhovanovB.EnhancedState.labelAt S p`: the label that `S` gives to the circle through the
  point `p`.
-/

namespace KhovanovB

open Diagram

/-- The label that the enhanced state `S` of the diagram `D` gives to the circle through a point
of the diagram.  A point is a dart `u`, the end of an arc at a crossing, or the component without
crossings of index `l`; the value is the label of the circle of the smoothing of `S` that passes
through `u`, or of that component: `true` if it is marked `x`, `false` if it is marked `1`.  An
enhanced state is determined by its state and by its labels at all points.

See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2
Convention: the label `true` stands for `x = v₋` and `false` for `1 = v₊`, as in `KhovanovB.EnhancedState`; a point is given as a dart or as the index of a component without crossings. -/
def EnhancedState.labelAt {D : PD} (S : EnhancedState D) :
    (Fin D.numCrossings × ZMod 4) ⊕ Fin D.loops → Bool
  | .inl u => S.label (D.dartCircle S.state u)
  | .inr l => S.label (D.loopCircle S.state l)

end KhovanovB
