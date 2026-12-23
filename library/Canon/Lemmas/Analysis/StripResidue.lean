import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral

/-!
# Residues in a horizontal strip, from principal parts

A form of `Complex.integral_sub_eq_sum_residues_of_double` in which the principal parts
`c / (z - p) + d / (z - p) ^ 2` are given, both edge integrals exist, and the decay at the two ends
is given by a bound on vertical segments.

## Main results

* `Complex.integral_lineDiff_eq_sum_residues`
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace Complex

/-- **Residues in a strip.** For a function which is holomorphic on `a ≤ Im z ≤ b` except at
finitely many interior poles of order at most two, is integrable on both edges and tends to zero
on far vertical segments, the integral along the lower edge minus that along the upper edge is
`2 π i` times the sum of its residues. -/
theorem integral_lineDiff_eq_sum_residues {f : ℂ → ℂ} {a b : ℝ} {S : Finset ℂ} {c d : ℂ → ℂ}
    (hab : a < b) (hS : ∀ p ∈ S, a < p.im ∧ p.im < b)
    (hf : ∀ z : ℂ, z.im ∈ Icc a b → z ∉ S → DifferentiableAt ℂ f z)
    (hlim : ∀ p ∈ S, ∃ v, Tendsto (fun z => f z - c p / (z - p) - d p / (z - p) ^ 2)
      (𝓝[≠] p) (𝓝 v))
    (ha : Integrable fun x : ℝ => f (x + a * I)) (hb : Integrable fun x : ℝ => f (x + b * I))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbd : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc a b, ‖f (R + y * I)‖ ≤ B R ∧ ‖f (-R + y * I)‖ ≤ B R) :
    (∫ x : ℝ, f (x + a * I)) - ∫ x : ℝ, f (x + b * I) = 2 * Real.pi * I * ∑ p ∈ S, c p := by
  rw [← integral_sub ha hb]
  refine integral_sub_eq_sum_residues_of_double hab.le S d c hS
    (fun z h1 h2 => hf z ⟨h1, h2⟩) (fun p hp => ?_) (fun η hη => ?_) (ha.sub hb)
  · obtain ⟨v, hv⟩ := hlim p hp
    have h0 : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝 0) := by
      simpa using ((continuous_sub_right p).tendsto p).mono_left nhdsWithin_le_nhds
    have h1 := (h0.mul hv).add_const (c p)
    rw [zero_mul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzp : z - p ≠ 0 := sub_ne_zero.2 hz
    field_simp
    ring
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (hbd.and (hB.eventually (eventually_le_nhds hη)))
    refine ⟨max R 0, fun z h1 h2 h3 => ?_⟩
    obtain ⟨hz, hle⟩ := hR |z.re| ((le_max_left R 0).trans h3)
    rcases le_total 0 z.re with h | h
    · have := (hz z.im ⟨h1, h2⟩).1
      rw [abs_of_nonneg h] at this hle
      rw [re_add_im] at this
      exact this.trans hle
    · have := (hz z.im ⟨h1, h2⟩).2
      rw [abs_of_nonpos h] at this hle
      rw [ofReal_neg, neg_neg, re_add_im] at this
      exact this.trans hle

end Complex

end
