/-
Isthmuses of a link diagram, and reduced link diagrams.
-/
import Canon.Diagram.Basic

/-!
# Isthmuses and reduced link diagrams

The curves of a link diagram cut the plane into regions, and the two strands through a crossing
cut a small disc about it into four corners.  A crossing is an isthmus, or a nugatory crossing,
when two of its four corners belong to one region of the diagram.  A diagram is reduced when it
has no isthmus.

## Main definitions

* `Diagram.PD.IsIsthmus D c`: the crossing `c` of the diagram `D` is an isthmus.
* `Diagram.PD.IsIsthmusFree D`: the diagram `D` is reduced.
* `Diagram.PD.nextCorner D`: the walk around the boundaries of the regions of `D`, from corner to
  corner.
-/

namespace Diagram

namespace PD

/-- The walk around the boundaries of the regions of a link diagram, from each corner to the next.
The four corners at a crossing `c` are named by its four darts: the dart `(c, i)` names the corner
between the darts `(c, i - 1)` and `(c, i)`.  From this corner one follows the boundary of its
region along the arc that leaves `c` at `(c, i)`; the arc ends at a dart `e` of some crossing, and
the next corner of the region lies between `e` and the dart after `e` in the counterclockwise
order, so it is named by that dart.  The cycles of this permutation are the closed walks around
the boundaries of the regions. -/
def nextCorner (D : PD) : Equiv.Perm D.Dart := D.rotPerm * D.edgePerm

/-- The crossing `c` of the link diagram `D` is an isthmus, also called a nugatory crossing: among
the four corners into which the two strands through `c` cut a small disc about `c`, there are two
that lie in one and the same region of the complement of the diagram.  The four corners lie along
one piece of the diagram, and a region touches a piece along a single closed walk, so this says
that some closed walk around the boundary of a region passes through two of the four corners
at `c`.

See more: purcell-hyperbolic-knot-theory p.16
See more: cdm-vassiliev-book p.22
See more: purcell-hyperbolic-knot-theory p.16
See more: cdm-vassiliev-book p.22
Convention: the corner between the darts `(c, i - 1)` and `(c, i)` is named by the dart `(c, i)`, and the regions are read off the code through the walk `Diagram.PD.nextCorner`. -/
def IsIsthmus (D : PD) (c : D.Crossing) : Prop :=
  ∃ i j : ZMod 4, i ≠ j ∧ D.nextCorner.SameCycle (c, i) (c, j)

instance (D : PD) (c : D.Crossing) : Decidable (D.IsIsthmus c) := by
  unfold IsIsthmus
  infer_instance

/-- The link diagram `D` is reduced: none of its crossings is an isthmus, that is, at every
crossing the four corners lie in four different regions of the complement of the diagram.

See more: cdm-vassiliev-book p.22
See more: cdm-vassiliev-book p.22
Convention: a diagram without crossings is reduced. -/
def IsIsthmusFree (D : PD) : Prop := ∀ c : D.Crossing, ¬ D.IsIsthmus c

instance (D : PD) : Decidable D.IsIsthmusFree := by
  unfold IsIsthmusFree
  infer_instance

end PD

end Diagram
