/-
The absolute numerator of the Euler number of related rows.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Phase
import Canon.Bridge.Proofs.Montesinos.UniversalColouring

/-!
# The determinant of a standard row

The numerator of the closed row of `M(e; r)` is, up to sign, the product of the denominators times
the Euler number `e + ∑ rⱼ`, so related rows have the same absolute value of this number.

## Main results

* `Canon.RowBracket.abs_numerator_eq_of_related`
-/

namespace Canon.RowBracket

/-- The fraction of the row of a list of rationals. -/
theorem exists_rowFraction_eq (r : List ℚ) :
    ∃ s : ℚ, |s| = 1 ∧
      ((rowFraction (r.map Diagram.continuedFraction)).1 : ℚ) =
        s * (r.map fun x => (x.den : ℚ)).prod * r.sum ∧
      ((rowFraction (r.map Diagram.continuedFraction)).2 : ℚ) =
        s * (r.map fun x => (x.den : ℚ)).prod := by
  induction r with
  | nil => exact ⟨1, abs_one, by simp [rowFraction], by simp [rowFraction]⟩
  | cons x r ih =>
    obtain ⟨s, hs, h1, h2⟩ := ih
    simp only [rowFraction] at h1 h2
    obtain ⟨t, ht, hx⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
        Diagram.fraction (Diagram.continuedFraction x) = (t * x.num, t * (x.den : ℤ)) := by
      rcases Diagram.fraction_continuedFraction x with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
    have hn : (x.num : ℚ) = x.den * x := by rw [mul_comm, Rat.mul_den_eq_num]
    refine ⟨t * s, ?_, ?_, ?_⟩
    · rw [abs_mul, hs, mul_one]
      rcases ht with rfl | rfl <;> simp
    all_goals
      simp only [rowFraction, List.map_cons, List.foldr_cons, List.sum_cons, List.prod_cons, hx]
      push_cast
      rw [h2]
    · rw [h1, hn]
      ring
    · ring

/-- **The determinant**: related standard rows have the same absolute numerator. -/
theorem abs_numerator_eq_of_related {e e' : ℤ} {r r' : List ℚ}
    (h : Related (montesinosRow e r) (montesinosRow e' r')) :
    |(r'.map fun x => (x.den : ℚ)).prod * ((e' : ℚ) + r'.sum)| =
      |(r.map fun x => (x.den : ℚ)).prod * ((e : ℚ) + r.sum)| := by
  have key : ∀ (e : ℤ) (r : List ℚ),
      |(r.map fun x => (x.den : ℚ)).prod * ((e : ℚ) + r.sum)| =
        ((rowFraction (montesinosRow e r)).1.natAbs : ℚ) := by
    intro e r
    obtain ⟨s, hs, h1, h2⟩ := exists_rowFraction_eq r
    rw [montesinosRow, (rowFraction_append_band _ e).1, Nat.cast_natAbs, Int.cast_abs, Int.cast_add,
      Int.cast_mul, h1, h2, show s * (r.map fun x => (x.den : ℚ)).prod * r.sum +
        e * (s * (r.map fun x => (x.den : ℚ)).prod) =
          s * ((r.map fun x => (x.den : ℚ)).prod * ((e : ℚ) + r.sum)) by ring, abs_mul s, hs,
      one_mul]
  rw [key, key, natAbs_eq_of_related h]

end Canon.RowBracket
