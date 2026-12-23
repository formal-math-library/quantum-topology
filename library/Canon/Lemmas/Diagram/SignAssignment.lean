/-
Existence of sign assignments on the crossings of a planar code, and their comparison.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Mathlib.Algebra.Group.Int.Units

/-!
# Signs at the crossings that change along the arcs over or under at both ends

A planar code has signs at its crossings whose product at the two ends of every arc is `-1` when
the arc is over at both ends or under at both ends and `1` otherwise: in a checkerboard colouring,
whether the colour at a corner agrees with being over does not depend on the corner of the
crossing.  Two such choices of signs differ by signs that are constant along the arcs.

## Main results

* `Diagram.PD.IsPlanar.exists_signs`: existence.
* `Diagram.PD.signs_mul_edge`: the quotient of two choices is constant along the arcs.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- A planar code has signs at its crossings whose product at the two ends of an arc is `-1`
exactly when the arc is over at both ends or under at both ends. -/
theorem IsPlanar.exists_signs (h : D.IsPlanar) : ∃ s : D.Crossing → ℤˣ,
    ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1 := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  have hstep : ∀ c i, (χ (c, i + 1) == D.isOver (c, i + 1)) = (χ (c, i) == D.isOver (c, i)) := by
    intro c i
    have := D.checkerboard_rot h1 h2 (c, i)
    rw [show χ (c, i + 1) = !χ (c, i) from this, D.isOver_rot]
    cases χ (c, i) <;> cases D.isOver (c, i) <;> rfl
  have hall : ∀ c i, (χ (c, i) == D.isOver (c, i)) = (χ (c, 0) == D.isOver (c, 0)) := by
    intro c i
    have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = f j) → ∀ j, f j = f 0 := by decide
    exact key (fun j => χ (c, j) == D.isOver (c, j)) (hstep c) i
  refine ⟨fun c => if χ (c, 0) == D.isOver (c, 0) then 1 else -1, fun d => ?_⟩
  have e1 := hall d.1 d.2
  have e2 := hall (D.edge d).1 (D.edge d).2
  simp only [Prod.mk.eta] at e1 e2
  simp only [← e1, ← e2, h2 d]
  cases χ d <;> cases D.isOver d <;> cases D.isOver (D.edge d) <;> rfl

/-- Two choices of such signs differ by signs that are constant along the arcs. -/
theorem signs_mul_edge {s s' : D.Crossing → ℤˣ}
    (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)
    (hs' : ∀ d : D.Dart,
      s' d.1 * s' (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1) (d : D.Dart) :
    s (D.edge d).1 * s' (D.edge d).1 = s d.1 * s' d.1 := by
  have h := (hs d).trans (hs' d).symm
  rcases Int.units_eq_one_or (s d.1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (s' d.1) with h2 | h2 <;>
    rcases Int.units_eq_one_or (s (D.edge d).1) with h3 | h3 <;>
    rcases Int.units_eq_one_or (s' (D.edge d).1) with h4 | h4 <;>
    simp_all

end PD

end Diagram
