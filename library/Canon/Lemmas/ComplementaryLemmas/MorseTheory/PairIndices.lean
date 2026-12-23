/-
The indices of the cancelling pair on the line, and a flat field for it.
-/
import Canon.Lemmas.ComplementaryLemmas.MorseTheory.CancellingPair

/-!
# The indices of the cancelling pair

The function `pair` on the line has exactly one critical point of index `0` and exactly one of
index `1`.  It increases off its critical points not only along its gradient-like field `field`, but
also along the third power of this field, which vanishes there to third order.
-/

open Manifold
open scoped ContDiff Manifold

namespace ComplementaryLemmas.CancellingPair

/-- The critical points of the function are `0` and `1/2`. -/
theorem isCriticalPoint_pair_iff {w : ℝ} :
    IsCriticalPoint 𝓘(ℝ, ℝ) pair w ↔ w = 0 ∨ w = 1 / 2 := by
  rw [Published2.Morse.Line.isCriticalPoint_iff (contDiff_pair.differentiable (by simp)),
    deriv_pair_eq_zero_iff]

/-- There is exactly one minimum and exactly one maximum, and no other critical point. -/
theorem existsUnique_isCriticalPoint {i : ℕ} (hi : i = 0 ∨ i = 1) :
    ∃! w, IsCriticalPoint 𝓘(ℝ, ℝ) pair w ∧ morseIndexB 𝓘(ℝ, ℝ) pair w = i := by
  have h0 := Published2.Morse.Line.morseIndexB_eq_one deriv_deriv_pair_zero
  have h1 := Published2.Morse.Line.morseIndexB_eq_zero deriv_deriv_pair_half
  rcases hi with rfl | rfl
  · refine ⟨1 / 2, ⟨isCriticalPoint_pair_iff.2 (.inr rfl), h1⟩, fun w ⟨hw, hi⟩ =>
      (isCriticalPoint_pair_iff.1 hw).resolve_left ?_⟩
    rintro rfl
    exact one_ne_zero (h0.symm.trans hi)
  · refine ⟨0, ⟨isCriticalPoint_pair_iff.2 (.inl rfl), h0⟩, fun w ⟨hw, hi⟩ =>
      (isCriticalPoint_pair_iff.1 hw).resolve_right ?_⟩
    rintro rfl
    exact one_ne_zero (hi.symm.trans h1)

/-- The zeros of the field are the critical points of the function. -/
theorem field_eq_zero_iff {w : ℝ} : field w = 0 ↔ w = 0 ∨ w = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy w 0 with h1 | h1 | h1
    · exact absurd h (field_pos_of_neg h1).ne'
    · exact .inl h1
    rcases lt_trichotomy w (1 / 2) with h2 | h2 | h2
    · exact absurd h (field_neg h1 h2).ne
    · exact .inr h2
    · exact absurd h (field_pos_of_half_lt h2).ne'
  · rintro (rfl | rfl) <;> rw [field_of_sq_le_half (by norm_num)] <;> norm_num

/-- The function increases along the third power of the field off the critical points. -/
theorem fderiv_pair_cube_pos {w : ℝ} (hw : ¬(w = 0 ∨ w = 1 / 2)) :
    0 < fderiv ℝ pair w (field w ^ 3) := by
  have h := isGradientLike.pos w fun h => hw (isCriticalPoint_pair_iff.1 h)
  rw [mfderiv_eq_fderiv] at h
  have h1 : 0 < field w * deriv pair w := lt_of_lt_of_eq h (fderiv_eq_smul_deriv (field w))
  have h2 : 0 < field w ^ 2 := sq_pos_of_ne_zero (field_eq_zero_iff.not.2 hw)
  rw [fderiv_eq_smul_deriv, smul_eq_mul]
  nlinarith [mul_pos h2 h1]

end ComplementaryLemmas.CancellingPair
