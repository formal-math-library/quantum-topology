import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.Homological.Winding

/-!
# The total winding number of the half twists

* `Braid.discWinding_mk_halfTwist`: every standard half twist has total winding number one.
-/

namespace Braid

open Metric

/-- A standard half twist has total winding number one: its two punctures make one half turn
around each other and no other pair winds. -/
theorem discWinding_mk_halfTwist (n : ℕ) (i : Fin (n - 1)) :
    discWinding (standardPunctures n) (QuotientGroup.mk (halfTwist n i)) =
      Multiplicative.ofAdd 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  refine discWinding_mk_of_rotate_pi (halfTwist n i) (c := standardMid n i)
    (ρ := 2 / ((n : ℝ) + 1)) (w := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) (by positivity)
    (norm_standardMid_add_le i.isLt (div_le_div_of_nonneg_right (by norm_num) hn.le))
    (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
  · rw [Ne, Complex.ofReal_eq_zero]
    positivity
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  · refine mem_punctures_standardPunctures.2 ⟨⟨i, by omega⟩, ?_⟩
    rw [← Complex.ofReal_sub]
    congr 1
    simp only [standardCoord, standardMid]
    field_simp
    ring
  · refine mem_punctures_standardPunctures.2 ⟨⟨i + 1, hi⟩, ?_⟩
    rw [← Complex.ofReal_add]
    congr 1
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · intro y hy hya hyb
    obtain ⟨j, rfl⟩ := mem_punctures_standardPunctures.1 hy
    have hji : (j : ℕ) ≠ i := by
      rintro h
      apply hya
      rw [h, ← Complex.ofReal_sub]
      congr 1
      simp only [standardCoord, standardMid]
      field_simp
      ring
    have hji' : (j : ℕ) ≠ i + 1 := by
      rintro h
      apply hyb
      rw [h, ← Complex.ofReal_add]
      congr 1
      simp only [standardCoord, standardMid]
      push_cast
      field_simp
      ring
    rw [norm_standardCoord_sub_standardMid, div_le_div_iff_of_pos_right hn]
    rcases Nat.lt_or_ge j i with h | h
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h2 : (i : ℕ) + 2 ≤ j := by omega
      have h' : ((i : ℕ) : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]
      linarith

end Braid
