/-
Prime link diagrams.
-/
import Canon.Diagram.Isthmus

/-!
# Prime link diagrams

A link diagram is prime when no simple closed curve that crosses it in two points, away from the
crossings, has crossings of the diagram on both of its sides.  For the codes `Diagram.PD` this is
a condition on the arcs and the regions of the diagram.

## Main definitions

* `Diagram.PD.IsPrime D`: the diagram `D` is prime.
-/

namespace Diagram

namespace PD

/-- The link diagram `D` is prime: every simple closed curve in the plane that crosses `D`
transversally in exactly two points, neither of them a crossing of `D`, has a side without
crossings; that is, the disc that the curve bounds or the unbounded region outside it contains no
crossing of `D`.

On the code the condition reads as follows.  If two pieces of the diagram have crossings, a curve
around one of them, pushed across an arc, has crossings on both sides.  If one piece only has
crossings, a curve with crossings on both sides crosses two different arcs of that piece, passing
from the one to the other through one region and coming back through another, so that the two arcs
lie between the same two regions; and a curve drawn through two such regions across two such arcs
has an end of each arc, hence a crossing, on each of its sides.  So the diagram is prime when at
most one of its pieces has a crossing and no two different arcs lie between the same two regions:
an arc, followed from one of its ends, is determined by the region on its right and the region on
its left.  Followed from its other end the arc has these two regions exchanged, and they are
different regions, since an arc of a diagram in the plane never has the same region on both
sides.  The arc that leaves a crossing at the dart `d` has on its right the region whose boundary
walk `Diagram.PD.nextCorner` passes through `d`, and on its left the region whose boundary walk
passes through the other end `D.edge d` of the arc.

See more: purcell-hyperbolic-knot-theory p.238
See more: purcell-hyperbolic-knot-theory p.238
Convention: the curves and the regions are read off the code; a diagram without crossings is prime, and so is a diagram of the unknot with one crossing; components without crossings do not matter. -/
def IsPrime (D : PD) : Prop :=
  D.numPieces ≤ 1 ∧
    ∀ d d' : D.Dart, D.nextCorner.SameCycle d d' →
      D.nextCorner.SameCycle (D.edge d) (D.edge d') → d' = d

instance (D : PD) : Decidable D.IsPrime := by
  unfold IsPrime
  infer_instance

end PD

end Diagram
