import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.Kontsevich.Dilogarithm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Boundary values and reflection of the Rogers dilogarithm

With `L(z) = Li₂(z) + log z log (1 - z) / 2 - π² / 6` on the principal branches, `L` tends to
`-π² / 6` at `0` and to `0` at `1` along the unit interval, and `L(z) + L(1 - z) = -π² / 6` on
the plane without the rays `(-∞, 0]` and `[1, ∞)`.

## Main results

* `RogersSheets.tendsto_principal_zero`, `RogersSheets.tendsto_principal_one`
* `RogersSheets.principal_add_principal_one_sub`
-/

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace RogersSheets

/-- The Rogers dilogarithm on the principal branches, normalised to vanish at `1`. -/
def principal (z : ℂ) : ℂ :=
  dilog z + log z * log (1 - z) / 2 - (π : ℂ) ^ 2 / 6

/-- The dilogarithm is continuous from the left at `1` along the real axis. -/
theorem tendsto_dilog_one :
    Tendsto (fun t : ℝ => dilog (t : ℂ)) (𝓝[<] 1) (𝓝 ((π : ℂ) ^ 2 / 6)) := by
  have hbound : IntervalIntegrable (fun s : ℝ => |Real.log (1 - s) / s|) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      Kontsevich.integrableOn_log_one_sub_div).abs
  have hreal : ∀ t ∈ Icc (0 : ℝ) 1,
      dilog (t : ℂ) = ((-∫ s in (0 : ℝ)..1, Real.log (1 - s * t) / s : ℝ) : ℂ) := by
    intro t ht
    have h : ∀ s ∈ uIcc (0 : ℝ) 1,
        log (1 - (s : ℂ) * t) / s = ((Real.log (1 - s * t) / s : ℝ) : ℂ) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rw [ofReal_div, ← ofReal_mul, ← ofReal_one, ← ofReal_sub,
        ofReal_log (by nlinarith [hs.1, hs.2, ht.1, ht.2])]
    rw [dilog, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal, ofReal_neg]
  have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hlim : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..1, Real.log (1 - s * t) / s) (𝓝[<] 1)
      (𝓝 (∫ s in (0 : ℝ)..1, Real.log (1 - s) / s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => |Real.log (1 - s) / s|)
      (.of_forall fun t => ((Real.measurable_log.comp (by fun_prop)).div
        measurable_id).aestronglyMeasurable) ?_ hbound ?_
    · filter_upwards [hmem] with t ht
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      have h1 : 0 < 1 - s := by
        rcases hs.2.lt_or_eq with h | h
        · linarith
        · exact absurd h hs1
      have h2 : 1 - s ≤ 1 - s * t := by nlinarith [hs.1, ht.2]
      have h3 : Real.log (1 - s * t) ≤ 0 :=
        Real.log_nonpos (by linarith) (by nlinarith [hs.1, ht.1])
      rw [Real.norm_eq_abs, abs_div, abs_div]
      gcongr ?_ / _
      rw [abs_of_nonpos h3, abs_of_nonpos (h3.trans' (Real.log_le_log h1 h2))]
      linarith [Real.log_le_log h1 h2]
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with s hs1 hs
      have h1 : 1 - s ≠ 0 := fun h => hs1 (show s = 1 by linarith)
      have hc : ContinuousAt (fun t : ℝ => Real.log (1 - s * t) / s) 1 :=
        (ContinuousAt.log (by fun_prop) (by simpa using h1)).div_const s
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hval : ((-∫ s in (0 : ℝ)..1, Real.log (1 - s) / s : ℝ) : ℂ) = (π : ℂ) ^ 2 / 6 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Kontsevich.integral_log_one_sub_div]
    push_cast
    ring
  rw [← hval]
  refine ((continuous_ofReal.tendsto _).comp hlim.neg).congr' ?_
  filter_upwards [hmem] with t ht
  exact (hreal t (Ioo_subset_Icc_self ht)).symm

/-- The product `log t log (1 - t)` tends to `0` as `t` decreases to `0`. -/
theorem tendsto_log_mul_log_zero :
    Tendsto (fun t : ℝ => log (t : ℂ) * log (1 - (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by simp)
  have hslope : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left ?_).congr fun t => ?_
    · exact nhdsWithin_mono _ fun t ht => ne_of_gt ht
    · simp [slope_def_field]
  have hml : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h : Tendsto (fun t : ℝ => Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have h' := hml.mul hslope
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp
  have h2 := (continuous_ofReal.tendsto _).comp h
  rw [ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  simp only [Function.comp_apply, ofReal_mul]
  rw [ofReal_log ht.1.le, ofReal_log (by linarith [ht.2]), ofReal_sub, ofReal_one]

/-- The principal Rogers dilogarithm tends to `-π² / 6` at `0` from the right. -/
theorem tendsto_principal_zero :
    Tendsto (fun t : ℝ => principal t) (𝓝[>] 0) (𝓝 (-((π : ℂ) ^ 2 / 6))) := by
  have h0 : Tendsto (fun t : ℝ => dilog (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => dilog (t : ℂ)) 0 :=
      ContinuousAt.comp (g := dilog) (differentiableAt_dilog (by simp)).continuousAt
        continuous_ofReal.continuousAt
    simpa [dilog] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [principal] using
    ((h0.add (tendsto_log_mul_log_zero.div_const 2)).sub_const ((π : ℂ) ^ 2 / 6))

/-- The principal Rogers dilogarithm tends to `0` at `1` from the left. -/
theorem tendsto_principal_one : Tendsto (fun t : ℝ => principal t) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : ℝ => 1 - t := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      exact sub_pos.2 ht
  have h := (tendsto_log_mul_log_zero.comp hsub).congr fun t : ℝ => by
    rw [Function.comp_apply, ofReal_sub, ofReal_one, sub_sub_cancel, mul_comm]
  have h' := (tendsto_dilog_one.add (h.div_const 2)).sub_const ((π : ℂ) ^ 2 / 6)
  rw [zero_div, add_zero, sub_self] at h'
  exact h'

/-- The plane without the rays `(-∞, 0]` and `[1, ∞)` is preconnected. -/
theorem isPreconnected_between_cuts :
    IsPreconnected {z : ℂ | z ∈ slitPlane ∧ 1 - z ∈ slitPlane} := by
  have h : StarConvex ℝ (2⁻¹ : ℂ) {z : ℂ | z ∈ slitPlane ∧ 1 - z ∈ slitPlane} := by
    intro z hz a b ha hb hab
    simp only [mem_ofPred_eq, mem_slitPlane_iff, smul_re, smul_im, add_re, add_im, sub_re, sub_im,
      one_re, one_im, smul_eq_mul, inv_re, inv_im, normSq_ofNat, re_ofNat, im_ofNat] at hz ⊢
    norm_num at hz ⊢
    rcases hb.eq_or_lt with rfl | hb'
    · constructor <;> left <;> linarith
    · by_cases hi : z.im = 0
      · have h1 := hz.1.resolve_right (by simpa using hi)
        have h2 := hz.2.resolve_right (by simpa using hi)
        constructor <;> left <;> nlinarith
      · exact ⟨Or.inr ⟨hb'.ne', hi⟩, Or.inr ⟨hb'.ne', hi⟩⟩
  exact (h.isPathConnected (by norm_num [mem_slitPlane_iff])).isConnected.isPreconnected

/-- The plane without the rays `(-∞, 0]` and `[1, ∞)` is open. -/
theorem isOpen_between_cuts : IsOpen {z : ℂ | z ∈ slitPlane ∧ 1 - z ∈ slitPlane} :=
  isOpen_slitPlane.inter (isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

/-- The reflection formula `L(z) + L(1 - z) = -π² / 6` between the two cuts. -/
theorem principal_add_principal_one_sub {z : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) :
    principal z + principal (1 - z) = -((π : ℂ) ^ 2 / 6) := by
  set S := {z : ℂ | z ∈ slitPlane ∧ 1 - z ∈ slitPlane}
  set f : ℂ → ℂ := fun w => principal w + principal (1 - w) with hf
  have hderiv : ∀ w ∈ S, HasDerivAt f 0 w := by
    intro w hw
    have hs : HasDerivAt (fun u : ℂ => 1 - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub 1
    have h1 := hasDerivAt_log hw.1
    have h2 := hs.clog hw.2
    have hd := hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero hw.1) hw.2
    have h1' : 1 - (1 - w) ∈ slitPlane := by rw [sub_sub_cancel]; exact hw.1
    have hd' := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero hw.2) h1').comp w hs
    have h3 := (hs.const_sub 1).clog h1'
    have hA := (hd.add ((h1.mul h2).div_const 2)).sub_const ((π : ℂ) ^ 2 / 6)
    have hB := (hd'.add ((h2.mul h3).div_const 2)).sub_const ((π : ℂ) ^ 2 / 6)
    refine (hA.add hB).congr_deriv ?_
    simp only [sub_sub_cancel]
    have := slitPlane_ne_zero hw.1
    have := slitPlane_ne_zero hw.2
    field_simp
    ring
  have hconst : ∀ w ∈ S, f w = f z := fun w hw =>
    isOpen_between_cuts.is_const_of_deriv_eq_zero isPreconnected_between_cuts
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hderiv y hy).deriv) hw ⟨hz, hz'⟩
  have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : ℝ => 1 - t := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact sub_lt_self 1 ht
  have h1 := (tendsto_principal_one.comp hsub).congr fun t : ℝ => by
    rw [Function.comp_apply, ofReal_sub, ofReal_one]
  have h2 : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 (-((π : ℂ) ^ 2 / 6))) := by
    simpa [hf] using tendsto_principal_zero.add h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact (hconst t ⟨ofReal_mem_slitPlane.2 ht.1,
    by rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.2 (sub_pos.2 ht.2)⟩).symm

end RogersSheets

end
