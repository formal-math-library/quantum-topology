/-
Montesinos diagrams under rotations of their slopes.
-/
import Canon.Diagram.MontesinosDiagram
import Canon.Lemmas.Diagram.ClosedRowCycle
import Mathlib.Data.List.Rotate

/-!
# Montesinos diagrams under rotations of their slopes

The numerator closure of a row does not see which tangle comes first, so the slopes of a reduced
or admissible Montesinos diagram may be listed from any place of their cycle.

## Main results

* `FurtherTheory.IsReducedMontesinos.rotate`
* `FurtherTheory.IsAdmissibleMontesinos.rotate`
-/

namespace FurtherTheory

open Diagram

variable {P : PD} {r : List ℚ}

/-- The row with the first tangle moved to the end has the same closure. -/
theorem numerator_row_cons_iso (T : TangleB.PD 2 2) (L : List (TangleB.PD 2 2)) :
    (numerator ((T :: L).foldr tangleSum zeroTangle)).Iso
      (numerator ((L ++ [T]).foldr tangleSum zeroTangle)) := by
  rw [List.foldr_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, tangleSum_rightUnit,
    foldr_tangleSum_eq _ T]
  exact numerator_tangleSum_comm _ _

/-- A cyclic sum stays one when its slopes are rotated. -/
theorem IsCyclicSum.rotate {R : ℚ → List (ℤ × Bool) → Prop} (h : IsCyclicSum R P r) (n : ℕ) :
    IsCyclicSum R P (r.rotate n) := by
  induction n with
  | zero => rwa [List.rotate_zero]
  | succ n ih =>
    rw [← List.rotate_rotate]
    cases hr : r.rotate n with
    | nil =>
      rw [hr] at ih
      exact ih
    | cons q t =>
      rw [hr] at ih
      obtain ⟨bs, hbs, hiso⟩ := ih
      obtain ⟨l, bs', hl, hbs', rfl⟩ := List.forall₂_cons_left_iff.1 hbs
      rw [List.rotate_cons_succ, List.rotate_zero]
      refine ⟨bs' ++ [l], List.rel_append hbs' (.cons hl .nil), ?_⟩
      rw [List.map_append]
      exact (numerator_row_cons_iso _ _).symm.trans hiso

/-- **A reduced Montesinos diagram stays one when its slopes are rotated.** -/
theorem IsReducedMontesinos.rotate (h : IsReducedMontesinos P r) (n : ℕ) :
    IsReducedMontesinos P (r.rotate n) :=
  ⟨by rw [List.length_rotate]; exact h.three_le_length,
    by simpa [List.mem_rotate] using h.den_ne_one, by simpa [List.mem_rotate] using h.slopes,
    h.isCyclicSum.rotate n⟩

/-- **An admissible Montesinos diagram stays one when its slopes are rotated.** -/
theorem IsAdmissibleMontesinos.rotate (h : IsAdmissibleMontesinos P r) (n : ℕ) :
    IsAdmissibleMontesinos P (r.rotate n) :=
  ⟨h.toIsReducedMontesinos.rotate n, h.hasAdmissibleSides.rotate n⟩

end FurtherTheory
