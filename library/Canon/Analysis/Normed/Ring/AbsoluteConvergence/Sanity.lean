import Canon.Analysis.Normed.Ring.AbsoluteConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Topology.Instances.Rat

open Filter Finset Nat Topology

namespace AbsolutelySummable.Sanity

/-- A series of non-negative reals whose partial sums converge is absolutely convergent.
Catalogue: nt-def-absolute-convergence. -/
theorem of_nonneg_of_tendsto {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {y : ℝ}
    (hy : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 y)) : AbsolutelySummable f := by
  have hs : Summable f := ((hasSum_iff_tendsto_nat_of_nonneg hf y).2 hy).summable
  unfold AbsolutelySummable
  exact hs.congr fun i => (Real.norm_of_nonneg (hf i)).symm

/-- An absolutely convergent series of reals is summable (convergence follows in `ℝ`).
Catalogue: nt-def-absolute-convergence. -/
theorem summable_of_real {f : ℕ → ℝ} (h : AbsolutelySummable f) : Summable f := by
  unfold AbsolutelySummable at h
  exact h.of_norm

/-- The alternating harmonic series `Σ (-1)^n / (n + 1)` has convergent partial sums but is not
absolutely convergent.
Catalogue: nt-def-absolute-convergence. -/
theorem alternatingHarmonic :
    (∃ l, Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i / (i + 1)) atTop (𝓝 l)) ∧
      ¬ AbsolutelySummable (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) := by
  constructor
  · have hanti : Antitone fun n : ℕ => 1 / ((n : ℝ) + 1) := fun a b hab =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨l, by simpa only [mul_one_div] using hl⟩
  · intro h
    unfold AbsolutelySummable at h
    have h' : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) := h.congr fun n => by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
      push_cast
      ring
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).1 h')

/-- In `ℚ`, the series `Σ 1 / 10 ^ (i !)` of Liouville's constant is absolutely convergent but not
convergent (its real sum is irrational): absolute convergence is a condition on the norms only.
Catalogue: nt-def-absolute-convergence. -/
theorem rat_liouville :
    AbsolutelySummable (fun i : ℕ => (1 : ℚ) / 10 ^ i !) ∧
      ¬ Summable (fun i : ℕ => (1 : ℚ) / 10 ^ i !) := by
  have hcast : ∀ i : ℕ, (((1 : ℚ) / 10 ^ i ! : ℚ) : ℝ) = 1 / (10 : ℝ) ^ i ! := fun i => by
    push_cast; rfl
  constructor
  · unfold AbsolutelySummable
    refine (LiouvilleNumber.summable (m := 10) (by norm_num)).congr fun i => ?_
    rw [← Rat.norm_cast_real, hcast, Real.norm_of_nonneg (by positivity)]
  · rintro ⟨q, hq⟩
    have hR : HasSum (fun i : ℕ => 1 / (10 : ℝ) ^ i !) (q : ℝ) := by
      have := hq.map (Rat.castHom ℝ) Rat.continuous_coe_real
      simpa only [one_div, Rat.coe_castHom, Function.comp_def, Rat.cast_inv, Rat.cast_pow,
        Rat.cast_ofNat, eq_ratCast] using this
    have hirr : Irrational (liouvilleNumber 10) := by
      simpa only [Nat.cast_ofNat] using
        (liouville_liouvilleNumber (m := 10) (by norm_num)).irrational
    exact hirr.ne_rat q (by rw [liouvilleNumber, hR.tsum_eq])

/-- Degenerate case: the zero series is absolutely convergent, over any index type.
Catalogue: nt-def-absolute-convergence. -/
theorem zero {ι E : Type*} [SeminormedAddCommGroup E] : AbsolutelySummable (0 : ι → E) := by
  unfold AbsolutelySummable
  simpa only [Pi.zero_apply, norm_zero] using (summable_zero : Summable fun _ : ι => (0 : ℝ))

/-- Degenerate case: every family over a finite index type (a finite sum; in particular any family
over the empty index type) is absolutely convergent.
Catalogue: nt-def-absolute-convergence. -/
theorem of_finite {ι E : Type*} [SeminormedAddCommGroup E] [Finite ι] (f : ι → E) :
    AbsolutelySummable f := by
  unfold AbsolutelySummable
  exact Summable.of_finite

end AbsolutelySummable.Sanity
