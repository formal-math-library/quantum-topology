/-
Stacking sliced tangle diagrams.
-/
import Canon.Diagram.Sliced

/-!
# Stacking sliced tangle diagrams

A sliced tangle diagram placed on top of another one whose top has as many end points as the
first one has at its bottom is again a sliced tangle diagram.

## Main results

* `Diagram.Sliced.isSliced_stack`: the word `a ++ b` is sliced when `a` and `b` are and the
  numbers of end points fit.
-/

namespace Diagram

namespace Sliced

/-- The word `a` on top of the word `b` is a sliced tangle diagram when `a` and `b` are and the
bottom of `a` has as many end points as the top of `b`. -/
theorem isSliced_stack {a b : List (List Elementary)} {bot mid top : ℕ}
    (ha : IsSliced a mid top) (hb : IsSliced b bot mid) : IsSliced (a ++ b) bot top := by
  induction a generalizing top with
  | nil =>
    have h : mid = top := ha
    rw [List.nil_append, ← h]
    exact hb
  | cons s a ih => exact ⟨ha.1, ih ha.2⟩

end Sliced

end Diagram
