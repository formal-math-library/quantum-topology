/-
The circles of the all-`B` state of the blackboard cables of a link diagram.
-/
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.LinkPoly.CableMirror

/-!
# The all-`B` state of a blackboard cable

The all-`B` state of a diagram is the all-`A` state of its mirror image, and the cable of the
mirror image is the mirror image of the cable.  So the count of the circles of the all-`A` state
of a cable, `Diagram.PD.numCircles_cable_const`, gives the count for the all-`B` state.

* `Diagram.PD.numCircles_cable_const_true`: the all-`B` state of the cable with `k` copies of
  every component has `k` times the circles of the all-`B` state of the diagram.
-/

namespace Diagram

namespace PD

/-- **The all-`B` state of a cable.**  The all-`B` state of the cable with `k` copies of every
component has `k` circles for every circle of the all-`B` state of the diagram. -/
theorem numCircles_cable_const_true (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numCircles (fun _ => true) = k * D.numCircles fun _ => true := by
  have h : (D.mirror.cable fun _ => k) = (D.cable fun _ => k).mirror := D.cable_mirror _
  calc (D.cable fun _ => k).numCircles (fun _ => true)
      = (D.cable fun _ => k).mirror.numCircles (fun _ => false) :=
        ((D.cable fun _ => k).mirror_numCircles fun _ => false).symm
    _ = (D.mirror.cable fun _ => k).numCircles (fun _ => false) :=
        (congrArg (fun E : PD => E.numCircles fun _ => false) h).symm
    _ = k * D.mirror.numCircles (fun _ => false) := D.mirror.numCircles_cable_const k
    _ = k * D.numCircles (fun _ => true) := congrArg (k * ·) (D.mirror_numCircles fun _ => false)

end PD

end Diagram
