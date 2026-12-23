import Canon.GaussDiagram.Reidemeister
import Canon.Other.Proofs.Knot.Virtual.GaussDiagram

/-!
# Gauss diagrams of the two parts of the library

A Gauss diagram `GaussDiagramB n` stores one cyclic word of arrow ends for each numbered circle.
A `Canon.GaussDiagram` stores the successor map of the arrow ends and the number of circles
without ends; it marks the tail of an arrow by `true`, where `GaussDiagramB` marks it by `false`.

* `GaussDiagramB.endFlip`: the change of marking of the arrow ends.
* `GaussDiagramB.toSuccessor`: the Gauss diagram given by successor map and empty circles.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The exchange of the two markings of arrow ends: `(a, b) ↦ (a, !b)`. -/
def endFlip (m : ℕ) : Fin m × Bool ≃ Fin m × Bool :=
  (Equiv.refl (Fin m)).prodCongr (Bool.involutive_not.toPerm _)

/-- Tails and heads change places. -/
@[simp] theorem endFlip_apply {m : ℕ} (x : Fin m × Bool) : endFlip m x = (x.1, !x.2) := rfl

/-- The Gauss diagram with the same arrows and signs, given by the successor map of the arrow
ends, marked `true` at tails, and the number of circles without ends. -/
@[reducible] def toSuccessor (G : GaussDiagramB n) : Canon.GaussDiagram where
  numArrows := G.arrows
  numEmptyCircles := (Finset.univ.filter fun i => (G.circle i).length = 0).card
  next := (endFlip G.arrows).permCongr G.next
  isPositive a := decide (G.sign a = 1)

/-- The successor of an end is the next end on its circle. -/
theorem toSuccessor_next (G : GaussDiagramB n) (x : Fin G.arrows × Bool) :
    G.toSuccessor.next (endFlip G.arrows x) = endFlip G.arrows (G.next x) := by
  show (endFlip G.arrows).permCongr G.next (endFlip G.arrows x) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- An arrow is positive when its sign is. -/
theorem toSuccessor_isPositive (G : GaussDiagramB n) (a : Fin G.arrows) :
    G.toSuccessor.isPositive a = true ↔ G.sign a = 1 :=
  decide_eq_true_iff

end GaussDiagramB
