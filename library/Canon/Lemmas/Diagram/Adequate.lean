/-
Adequate diagrams: circle counts, mirror images.
-/
import Canon.Diagram.Adequate
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.Iso

/-!
# Adequate diagrams

* `Diagram.PD.isAAdequate_iff_dartCircle_ne`, `Diagram.PD.isBAdequate_iff_dartCircle_ne`: adequacy
  read on the two arcs of the smoothing at every crossing.
* `Diagram.PD.isAAdequate_iff_numCircles`, `Diagram.PD.isBAdequate_iff_numCircles`: a diagram is
  `A`-adequate (`B`-adequate) exactly when changing the smoothing of any one crossing of the
  all-`A` (all-`B`) state lowers the number of circles by one.
* `Diagram.PD.isAAdequate_mirror`, `Diagram.PD.isBAdequate_mirror`: the mirror image exchanges
  the two notions.
-/

namespace Diagram

namespace PD

variable (D : PD)

/-- A diagram is `A`-adequate exactly when at every crossing the two arcs of the `A`-smoothing lie
on different circles of the all-`A` state. -/
theorem isAAdequate_iff_dartCircle_ne :
    D.IsAAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => false) (c, 0) ≠ D.dartCircle (fun _ => false) (c, 2) :=
  D.stateGraph_loopless_iff _

/-- A diagram is `B`-adequate exactly when at every crossing the two arcs of the `B`-smoothing lie
on different circles of the all-`B` state. -/
theorem isBAdequate_iff_dartCircle_ne :
    D.IsBAdequate ↔ ∀ c : D.Crossing,
      D.dartCircle (fun _ => true) (c, 0) ≠ D.dartCircle (fun _ => true) (c, 2) :=
  D.stateGraph_loopless_iff _

/-- A diagram is `A`-adequate exactly when changing the smoothing at any single crossing of the
all-`A` state lowers the number of circles by one. -/
theorem isAAdequate_iff_numCircles :
    D.IsAAdequate ↔ ∀ c : D.Crossing,
      D.numCircles (Function.update (fun _ => false) c true) + 1 = D.numCircles fun _ => false := by
  rw [isAAdequate_iff_dartCircle_ne]
  exact forall_congr' fun c => D.dartCircle_ne_iff_numCircles (fun _ => false) c

/-- A diagram is `B`-adequate exactly when changing the smoothing at any single crossing of the
all-`B` state lowers the number of circles by one. -/
theorem isBAdequate_iff_numCircles :
    D.IsBAdequate ↔ ∀ c : D.Crossing,
      D.numCircles (Function.update (fun _ => true) c false) + 1 = D.numCircles fun _ => true := by
  rw [isBAdequate_iff_dartCircle_ne]
  exact forall_congr' fun c => D.dartCircle_ne_iff_numCircles (fun _ => true) c

/-- The opposite of a constant state switched at one crossing. -/
theorem not_update_const (b : Bool) (c : D.Crossing) :
    (fun c' => !(Function.update (fun _ => b : D.State) c (!b)) c') =
      Function.update (fun _ => !b) c b := by
  funext c'
  by_cases hc : c' = c
  · subst hc; simp
  · simp [Function.update_of_ne hc]

/-- The mirror image of a diagram is `A`-adequate exactly when the diagram is `B`-adequate. -/
theorem isAAdequate_mirror : D.mirror.IsAAdequate ↔ D.IsBAdequate := by
  rw [isAAdequate_iff_numCircles, isBAdequate_iff_numCircles]
  show (∀ c : D.Crossing,
    D.mirror.numCircles (Function.update (fun _ => false : D.State) c true) + 1 =
      D.mirror.numCircles (fun _ => false : D.State)) ↔ _
  refine forall_congr' fun c => ?_
  have h1 : D.mirror.numCircles (Function.update (fun _ => false : D.State) c true) =
      D.numCircles (Function.update (fun _ => true) c false) :=
    (D.mirror_numCircles _).trans (congrArg D.numCircles (D.not_update_const false c))
  have h2 : D.mirror.numCircles (fun _ => false : D.State) = D.numCircles fun _ => true :=
    D.mirror_numCircles _
  rw [h1, h2]

/-- The mirror image of a diagram is `B`-adequate exactly when the diagram is `A`-adequate. -/
theorem isBAdequate_mirror : D.mirror.IsBAdequate ↔ D.IsAAdequate := by
  rw [isAAdequate_iff_numCircles, isBAdequate_iff_numCircles]
  show (∀ c : D.Crossing,
    D.mirror.numCircles (Function.update (fun _ => true : D.State) c false) + 1 =
      D.mirror.numCircles (fun _ => true : D.State)) ↔ _
  refine forall_congr' fun c => ?_
  have h1 : D.mirror.numCircles (Function.update (fun _ => true : D.State) c false) =
      D.numCircles (Function.update (fun _ => false) c true) :=
    (D.mirror_numCircles _).trans (congrArg D.numCircles (D.not_update_const true c))
  have h2 : D.mirror.numCircles (fun _ => true : D.State) = D.numCircles fun _ => false :=
    D.mirror_numCircles _
  rw [h1, h2]

/-- The mirror image of a diagram is adequate exactly when the diagram is. -/
theorem isAdequate_mirror : D.mirror.IsAdequate ↔ D.IsAdequate := by
  unfold IsAdequate
  rw [isAAdequate_mirror, isBAdequate_mirror]
  exact and_comm

end PD

end Diagram
