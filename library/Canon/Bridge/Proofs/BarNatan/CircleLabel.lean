/-
The twist by one free circle.
-/
import Canon.Bridge.Proofs.BarNatan.Twist

/-!
# The twist by one free circle

The labelling of a single free circle is a labelling of the pieces of a code, and its twist flips
that circle in every state.

## Main definitions

* `Canon.LinkHomology.circleLabel`.

## Main results

* `Canon.LinkHomology.twistEntry_circleLabel`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram
open _root_.BarNatan (flipCircles)

variable {D : LinkDiagram}

/-- The labelling of one free circle alone. -/
def circleLabel (k : Fin D.numFreeCircles) (p : MarkedPoint D.toUnorientedDiagram) : Bool :=
  decide (p = .inr k)

theorem circleLabel_inl (k : Fin D.numFreeCircles) (x : Fin D.numCrossings × Fin 4) :
    circleLabel k (.inl x) = false :=
  decide_eq_false nofun

theorem isPieceLabelling_circleLabel (k : Fin D.numFreeCircles) :
    D.IsPieceLabelling (circleLabel k) :=
  ⟨fun x => by simp [circleLabel_inl], fun x => by simp [circleLabel_inl]⟩

/-- The twist by that labelling flips the circle in every state. -/
theorem twistEntry_circleLabel (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (k : Fin D.numFreeCircles) (B : Finset (Fin D.numCrossings)) :
    twistEntry hD (circleLabel k) B =
      flipCircles (stateSmoothing hD B) {closedCircleOf hD B (.inr k)} := by
  have hδ := isPieceLabelling_circleLabel (D := D) k
  have hc : ∀ S, twistCircles hD (circleLabel k) S = {closedCircleOf hD S (.inr k)} := fun S => by
    ext C
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    rw [mem_twistCircles hD hδ, Finset.mem_singleton]
    exact ⟨fun h => congrArg _ (of_decide_eq_true h), fun h =>
      (label_eq_of_circle hD hδ h).trans (decide_eq_true rfl)⟩
  have hs : twistSign hD (circleLabel k) B = 1 := by
    simp [twistSign, excess, hc, circleLabel_inl]
  rw [twistEntry, hs, one_zsmul, hc]

end Canon.LinkHomology

end
