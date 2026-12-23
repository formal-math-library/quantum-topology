import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Member
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Curves
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Local
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes

/-!
# The bumps of the formulas

What is squashed less can be squashed again; the profile of a band does not see the squashing
inside it.  The isotopy of sequences in finitely many coordinates is in finitely many
coordinates.

## Main results

* `CobordismSingularities.Extend.squashCoord_squashCoord`, `bandProfile_squashCoord`.
* `CobordismSingularities.Extend.isotopy_eq_zero`: the support of the isotopy.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k i l : ℕ} {W w : ℝ}

/-- A squashed coordinate is the absolute value from the width on. -/
theorem squashCoord_eq_abs (hW : 0 < W) {a : ℝ} (h : W ≤ |a|) : squashCoord W a = |a| := by
  have h1 : 1 ≤ |a / W| := by
    rw [abs_div, abs_of_pos hW, one_le_div hW]
    exact h
  rw [squashCoord, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs (a / W)]), mul_one]

/-- Squashing is even. -/
theorem squashCoord_neg (W a : ℝ) : squashCoord W (-a) = squashCoord W a := by
  simp [squashCoord, neg_div]

/-- A squashed coordinate is not further from zero. -/
theorem abs_squashCoord_le (W a : ℝ) : |squashCoord W a| ≤ |a| := by
  rw [squashCoord, abs_mul, abs_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.smoothTransition.le_one _)

/-- Squashed in the half of a width, a coordinate is squashed to the same. -/
theorem squashCoord_squashCoord (hw : 0 < w) (hwW : w ≤ W / 2) (a : ℝ) :
    squashCoord W (squashCoord w a) = squashCoord W a := by
  rcases le_or_gt w |a| with h | h
  · rw [squashCoord_eq_abs hw h]
    simp [squashCoord, div_pow]
  · rw [squashCoord_eq_zero (W := W) (a := a) (by linarith) (by linarith),
      squashCoord_eq_zero (by linarith) ((abs_squashCoord_le w a).trans (by linarith))]

/-- The profile does not see the squashing inside it. -/
theorem bandProfile_squashCoord (hw : 0 < w) (hW : 0 < W) (hwW : w ≤ W / 4) (a : ℝ) :
    bandProfile W (squashCoord w a) = bandProfile W a := by
  rcases le_or_gt w |a| with h | h
  · rw [squashCoord_eq_abs hw h]
    simp [bandProfile, div_pow, mul_pow]
  · rw [bandProfile_eq_one (a := a) hW (by linarith),
      bandProfile_eq_one hW ((abs_squashCoord_le w a).trans (by linarith))]

/-- The parameters in the chart are smooth. -/
theorem contDiff_boxParam {N : ℕ} :
    ContDiff ℝ ∞ fun u : Ambient N n l => ((boxParam u).1, (boxParam u).2.1) :=
  (contDiff_fst.comp contDiff_snd).prodMk (ExtSimplex.contDiff_chart_symm.comp
    (contDiff_pi.2 fun c => (contDiff_apply ℝ ℝ c.succ).comp (contDiff_snd.comp contDiff_snd)))

/-- The interpolated step is between zero and one. -/
theorem stepWeight_mem_Icc (σ : ℝ) : stepWeight σ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The blocks are ordered. -/
theorem blockCoord_le_blockCoord {b b' : ℕ} (h : b ≤ b') :
    blockCoord k i b ≤ blockCoord k i b' := by
  have : 2 ^ i * (2 * b + 1) ≤ 2 ^ i * (2 * b' + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [blockCoord]
  omega

/-- A block lies above its index. -/
theorem le_blockCoord_self (b : ℕ) : b ≤ blockCoord k i b := by
  have : 2 * b + 1 ≤ 2 ^ i * (2 * b + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  simp only [blockCoord]
  omega

/-- **The isotopy of sequences in `ℝ^N` stays below the block `3 N + 3`.** -/
theorem isotopy_eq_zero {δ a c t : ℝ} {q e : ℕ → ℝ} {N : ℕ}
    (h : ∀ p, N ≤ p → q p = 0 ∧ e p = 0) {p : ℕ} (hp : blockCoord k i (3 * N + 3) ≤ p) :
    isotopy k i δ a c t q e p = 0 := by
  have hN : N ≤ p := by
    have := le_blockCoord_self (k := k) (i := i) (3 * N + 3)
    omega
  by_cases hb : ∃ b, blockCoord k i b = p
  · obtain ⟨b, rfl⟩ := hb
    have hb' : 3 * N + 3 ≤ b := by
      by_contra hlt
      have h1 := blockCoord_le_blockCoord (k := k) (i := i) (not_le.1 hlt).le
      have h2 : blockCoord k i b ≠ blockCoord k i (3 * N + 3) := fun he => by
        have := blockCoord_injective he
        omega
      omega
    have h3 : N ≤ b / 3 := by omega
    have h4 : N ≤ blockCoord k i (b / 3) := h3.trans (le_blockCoord_self _)
    simp [isotopy, spread_blockCoord, witness_blockCoord, (h _ hN).1, (h _ hN).2, (h _ h4).1,
      (h _ h4).2, (h _ h3).1]
  · rw [isotopy_of_forall_ne _ _ _ _ _ _ (not_exists.1 hb), (h p hN).1, (h p hN).2]
    simp

end CobordismSingularities.Extend
