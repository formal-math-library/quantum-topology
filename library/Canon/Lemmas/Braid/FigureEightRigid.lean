/-
The map of the figure-eight word near the three points of the page.
-/
import Canon.Lemmas.Braid.FigureEightLongitude
import Canon.Lemmas.Braid.StrandRigid

/-!
# The map of the figure-eight word near the points `0`, `1`, `2`

The map `Φ = Braid.Straighten.wordMap w (length w)` of the plane that follows the braid of the
word `w = σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` through all its letters permutes the points `0`, `1`, `2` cyclically,
and near each of them it is a rigid motion (`Braid.Straighten.wordMap_natCast_add`): the strand
that starts at `0` is turned by the angle `π` in all, the strand that starts at `1` by `-π`, and
the strand that starts at `2` is not turned. Hence `Φ (0 + z) = 1 - z`, `Φ (1 + z) = 2 - z` and
`Φ (2 + z) = 0 + z` for `‖z‖ ≤ 1 / 8`, and the third iterate of `Φ` is the identity near `0`
(`Braid.Straighten.iterate_wordMap_figureEightWord`).
-/

namespace Braid

open Straighten

/-- The strand of the figure-eight word that starts at the point `0` ends at `1`, the one that
starts at `1` ends at `2`, and the one that starts at `2` ends at `0`. -/
theorem strandPerm_figureEightWord_apply :
    strandPerm figureEightWord 0 = 1 ∧ strandPerm figureEightWord 1 = 2 ∧
      strandPerm figureEightWord 2 = 0 := by
  decide

/-- The transposition of the first letter on the three points. -/
private theorem adjSwap_three_zero :
    BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) (0 : Fin 3) = 1 ∧
      BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) (1 : Fin 3) = 0 ∧
      BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) (2 : Fin 3) = 2 := by
  decide

/-- The transposition of the second letter on the three points. -/
private theorem adjSwap_three_one :
    BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) (0 : Fin 3) = 0 ∧
      BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) (1 : Fin 3) = 2 ∧
      BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) (2 : Fin 3) = 1 := by
  decide

/-- The angles through which the figure-eight word turns its three strands in all: `π`, `-π`
and `0`. -/
theorem turnSum_figureEightWord :
    turnSum figureEightWord (0 : Fin 3) (figureEightWord.length : ℕ) = Real.pi ∧
      turnSum figureEightWord (1 : Fin 3) (figureEightWord.length : ℕ) = -Real.pi ∧
      turnSum figureEightWord (2 : Fin 3) (figureEightWord.length : ℕ) = 0 := by
  have h4 : ((figureEightWord.length : ℕ) : ℝ) = 4 := by norm_num [figureEightWord]
  rw [h4]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [figureEightWord, turnSum_cons, turnSum_cons, turnSum_cons, turnSum_cons, turnSum_nil]
    simp only [adjSwap_three_zero, adjSwap_three_one]
    simp (disch := norm_num) [turnAngle_true_of_one_le, turnAngle_false_of_one_le]

namespace Straighten

/-- Near the point `0` the map of the whole figure-eight word is the half turn that carries `0`
to `1`. -/
theorem wordMap_figureEightWord_zero_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    wordMap figureEightWord figureEightWord.length ((0 : ℂ) + z) = 1 - z := by
  have h := wordMap_natCast_add figureEightWord (0 : Fin 3) figureEightWord.length hz
  rw [strand_length, strandPerm_figureEightWord_apply.1, turnSum_figureEightWord.1] at h
  simpa [sub_eq_add_neg] using h

/-- Near the point `1` the map of the whole figure-eight word is the half turn that carries `1`
to `2`. -/
theorem wordMap_figureEightWord_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    wordMap figureEightWord figureEightWord.length ((1 : ℂ) + z) = 2 - z := by
  have h := wordMap_natCast_add figureEightWord (1 : Fin 3) figureEightWord.length hz
  rw [strand_length, strandPerm_figureEightWord_apply.2.1, turnSum_figureEightWord.2.1] at h
  simpa [sub_eq_add_neg] using h

/-- Near the point `2` the map of the whole figure-eight word is the translation that carries
`2` to `0`. -/
theorem wordMap_figureEightWord_two_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    wordMap figureEightWord figureEightWord.length ((2 : ℂ) + z) = 0 + z := by
  have h := wordMap_natCast_add figureEightWord (2 : Fin 3) figureEightWord.length hz
  rw [strand_length, strandPerm_figureEightWord_apply.2.2, turnSum_figureEightWord.2.2] at h
  simpa [sub_eq_add_neg] using h

/-- **The third iterate of the figure-eight map near the point `0`.**  The map of the whole
figure-eight word, applied three times, is the identity on the disc of radius `1 / 8` about the
point `0`: the three half turns and translations that carry `0` to `1`, `1` to `2` and `2` back
to `0` compose to the identity. -/
theorem iterate_wordMap_figureEightWord {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    (wordMap figureEightWord figureEightWord.length)^[3] ((0 : ℂ) + z) = 0 + z := by
  have hz' : ‖-z‖ ≤ 1 / 8 := by rwa [norm_neg]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one,
    wordMap_figureEightWord_zero_add hz, sub_eq_add_neg, wordMap_figureEightWord_one_add hz',
    sub_neg_eq_add, wordMap_figureEightWord_two_add hz]

end Straighten

end Braid
