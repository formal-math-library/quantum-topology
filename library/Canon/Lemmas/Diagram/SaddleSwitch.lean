/-
A code with a crossing at a saddle, with that crossing changed.
-/
import Canon.Lemmas.Diagram.SaddleMarking

/-!
# Changing the crossing at a saddle

A code `Q` with a crossing `c` placed at the disc of a saddle of a plane diagram
(`Diagram.PD.IsSaddleMarking`) is placed by its arcs and by the strands at its other crossings:
which strand passes over at `c` plays no role.  Changing the crossing `c` exchanges its two
smoothings.  So the code of a saddle read backwards is the code of the saddle read forwards with
the crossing at the disc changed: the four darts at `c` keep their places on the boundary circle,
in the same order around it.

## Main results

* `Diagram.PD.IsSaddleMarking.crossingChange`: the placement is one of the changed code.
* `Diagram.PD.HasSaddleArcs.crossingChange`: the arcs of the smoothing `b` of `c` are the arcs of
  the other smoothing of `c` in the changed code.
-/

open Metric Set

namespace Diagram

namespace PD

variable {k : ℕ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- Changing a crossing does not change which strand passes over at another crossing. -/
theorem oddOver_crossingChange_of_ne (Q : PD) {c c' : Q.Crossing} (h : c' ≠ c) :
    (Q.crossingChange c).oddOver c' = Q.oddOver c' :=
  if_neg h

/-- The smoothing `b` of a crossing is the other smoothing of the crossing after its change. -/
theorem smooth_crossingChange_self (Q : PD) (c : Q.Crossing) (b : Bool) (j : ZMod 4) :
    (Q.crossingChange c).smooth (fun _ => !b) (c, j) = Q.smooth (fun _ => b) (c, j) := by
  have h : (Q.crossingChange c).isOver (c, j) = !Q.isOver (c, j) := if_pos rfl
  unfold smooth
  rw [h]
  cases Q.isOver (c, j) <;> cases b <;> rfl

/-- **A code at a saddle, with the crossing at the disc changed.**  A placement of the darts of
`Q` on a plane diagram off the disc, with the crossing `c` at the disc, is such a placement of
the code with `c` changed. -/
theorem IsSaddleMarking.crossingChange (h : Q.IsSaddleMarking c out D x r comp par) :
    (Q.crossingChange c).IsSaddleMarking c out D x r comp par where
  out_edge := h.out_edge
  out_opp := h.out_opp
  out_saddle := h.out_saddle
  opp := h.opp
  point := h.point
  isOver c' hc' := by
    rw [oddOver_crossingChange_of_ne Q hc']
    exact h.isOver c' hc'
  hand := h.hand
  bij := h.bij
  free := h.free
  mem_sphere := h.mem_sphere
  inj := h.inj
  run := h.run
  loops := h.loops

/-- **The arcs in the disc, with the crossing changed.**  If a plane diagram consists, in the disc,
of the two arcs of the smoothing `b` of the crossing `c` of `Q`, then these are the two arcs of
the other smoothing of `c` in the code with `c` changed. -/
theorem HasSaddleArcs.crossingChange {b : Bool} (h : Q.HasSaddleArcs c b D x r comp par) :
    (Q.crossingChange c).HasSaddleArcs c (!b) D x r comp par where
  arc j hj := by
    rw [smooth_crossingChange_self]
    exact h.arc j hj
  cover := h.cover

end PD

end Diagram
