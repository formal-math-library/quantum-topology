import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.TangleSumTwist
import Mathlib.Data.List.Rotate

/-!
# Closed rows up to rotation

A closed row of rational tangles may be rotated, a zero band may be left out, and one crossing
slides between the last tangle and the band when the signs agree.

## Main results

* `Diagram.closedRow_iso_of_isRotated`
* `Diagram.closedRow_append_zero`
* `Diagram.closedRow_band_slide`
-/

namespace Diagram

/-- A row ending in `Y` is the row followed by `Y`. -/
theorem foldr_tangleSum_eq (l : List (TangleB.PD 2 2)) (Y : TangleB.PD 2 2) :
    l.foldr tangleSum Y = tangleSum (l.foldr tangleSum zeroTangle) Y := by
  induction l with
  | nil => exact (tangleSum_zeroTangle_left Y).symm
  | cons x l ih => rw [List.foldr_cons, List.foldr_cons, ih, tangleSum_assoc]

/-- The closure of a row with the first tangle moved to the end is the same diagram. -/
theorem closedRow_cons_iso (a : List ℤ) (l : List (List ℤ)) :
    (closedRow (a :: l)).Iso (closedRow (l ++ [a])) := by
  rw [closedRow, closedRow, List.map_cons, List.map_append, List.foldr_cons, List.foldr_append,
    List.map_singleton, List.foldr_cons, List.foldr_nil, tangleSum_rightUnit,
    foldr_tangleSum_eq _ (rationalTangle a)]
  exact numerator_tangleSum_comm _ _

/-- Rotated rows close up to the same diagram. -/
theorem closedRow_iso_of_isRotated {l l' : List (List ℤ)} (h : l.IsRotated l') :
    (closedRow l).Iso (closedRow l') := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero =>
    rw [List.rotate_zero]
    exact PD.Iso.refl _
  | succ n ih =>
    rw [← List.rotate_rotate]
    cases hl : l.rotate n with
    | nil =>
      rw [hl] at ih
      exact ih
    | cons a t =>
      rw [hl] at ih
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact ih.trans (closedRow_cons_iso a t)

/-- A band without crossings at the end of the row may be left out. -/
theorem closedRow_append_zero (l : List (List ℤ)) : closedRow (l ++ [[0]]) = closedRow l := by
  rw [closedRow, closedRow, List.map_append, List.foldr_append, List.map_singleton,
    List.foldr_cons, List.foldr_nil, tangleSum_rightUnit]
  rfl

/-- One crossing slides from the last tangle into a band that is not negative. -/
theorem closedRow_band_slide (l : List (List ℤ)) {a e : ℤ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (t : List ℤ) :
    closedRow (l ++ [(a + 1) :: t, [e]]) = closedRow (l ++ [a :: t, [e + 1]]) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
  have hs : ∀ (j : ℕ) (s : List ℤ), rationalTangle ((j : ℤ) :: s) =
      (hTwist true)^[j] (rationalAux false s) := fun j s => by
    cases j with
    | zero => rfl
    | succ j =>
      show (hTwist (decide (0 < ((j + 1 : ℕ) : ℤ))))^[((j + 1 : ℕ) : ℤ).natAbs] _ = _
      rw [Int.natAbs_natCast, decide_eq_true (by omega)]
  simp only [closedRow, List.map_append, List.map_cons, List.map_nil, List.foldr_append,
    List.foldr_cons, List.foldr_nil, tangleSum_rightUnit, ← Nat.cast_succ, hs]
  rw [Function.iterate_succ_apply' (hTwist true) n, show rationalAux false [] = zeroTangle from rfl,
    tangleSum_hTwist_band]

end Diagram
