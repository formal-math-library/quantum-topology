/-
Short circles for a measurable density of finite square integral.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Short arcs for a measurable density

Among the circles about `c` with radii between `r` and `R`, also without finitely many given
radii, there is one whose length `L` for a measurable density `ρ` satisfies
`L² log (R / r) ≤ 2π ∫ ρ²` over the disc of radius `R`.  The density may vanish outside a region,
so this covers arcs of a half disc as well.  A path is moved at most by the length of its arc.

## Main results

* `Analysis.ShortArc.exists_radius_sq_mul_log_le`: the short circle.
* `Analysis.ShortArc.edist_le_lintegral`: a path moves at most its length.
-/

open MeasureTheory Set
open scoped ENNReal Real

noncomputable section

namespace Analysis.ShortArc

/-- The square of an integral is at most the total measure times the integral of the square. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hf
  simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_two] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- **The short circle.** -/
theorem exists_radius_sq_mul_log_le {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {F : Set ℝ} (hF : F.Finite) :
    ∃ s ∈ Ioo r R \ F, (∫⁻ θ in Ioo (-π) π, ρ (circleMap c s θ) * ENNReal.ofReal s) ^ 2 *
        ENNReal.ofReal (Real.log (R / r)) ≤
      ENNReal.ofReal (2 * π) * ∫⁻ z in Metric.ball c R, ρ z ^ 2 := by
  have hne : (Ioo r R \ F).Nonempty := ((Ioo_infinite hrR).sdiff hF).nonempty
  set E := ∫⁻ z in Metric.ball c R, ρ z ^ 2 with hEdef
  rcases eq_or_ne E ⊤ with hE | hE
  · obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, by simp [hE, Real.pi_pos]⟩
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have hcirc : Continuous fun p : ℝ × ℝ => circleMap c p.1 p.2 := by
    unfold circleMap
    fun_prop
  set g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * ρ (circleMap c p.1 p.2) ^ 2 with hg
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((hρ.comp hcirc.measurable).pow_const 2)
  set D : ℝ → ℝ≥0∞ := fun s => ∫⁻ θ in Ioo (-π) π, g (s, θ) with hD
  have hDE : ∫⁻ s in Ioo r R, D s ≤ E := by
    rw [hD, ← lintegral_prod _ hgm.aemeasurable, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    have h := Complex.lintegral_comp_polarCoord_symm
      fun w => (Metric.ball c R).indicator (fun z => ρ z ^ 2) (c + w)
    rw [lintegral_add_left_eq_self (fun z => (Metric.ball c R).indicator (fun z => ρ z ^ 2) z) c,
      lintegral_indicator Metric.isOpen_ball.measurableSet] at h
    rw [hEdef, ← h]
    refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p hp => ?_)) (lintegral_mono_set (prod_mono (Ioo_subset_Ioi_self.trans
        (Ioi_subset_Ioi hr.le)) Subset.rfl))
    have hp0 : 0 < p.1 := hr.trans hp.1.1
    have hc : c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    have hmem : circleMap c p.1 p.2 ∈ Metric.ball c R := by
      rw [mem_ball_iff_norm, circleMap_sub_center, circleMap_zero]
      simp [abs_of_pos hp0, hp.1.2]
    simp only [hg, smul_eq_mul, hc, indicator_of_mem hmem]
  by_contra! hall
  set b := ENNReal.ofReal (2 * π)
  set L := ENNReal.ofReal (Real.log (R / r))
  have hpt : ∀ s ∈ Ioo r R \ F, E / L / ENNReal.ofReal s < D s := by
    intro s hs
    have hs0 : 0 < s := hr.trans hs.1.1
    have hcs := sq_lintegral_le (volume.restrict (Ioo (-π) π))
      (f := fun θ => ρ (circleMap c s θ) * ENNReal.ofReal s)
      (((hρ.comp (continuous_circleMap c s).measurable).mul_const _).aemeasurable)
    have he : ∫⁻ θ in Ioo (-π) π, (ρ (circleMap c s θ) * ENNReal.ofReal s) ^ 2 =
        ENNReal.ofReal s * D s := by
      rw [hD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1 with θ
      simp only [hg]
      ring
    rw [he, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul] at hcs
    have h := (hall s hs).trans_le (mul_le_mul_of_nonneg_right hcs zero_le)
    rw [mul_assoc, ENNReal.mul_lt_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top] at h
    refine ENNReal.div_lt_of_lt_mul (ENNReal.div_lt_of_lt_mul ?_)
    rwa [mul_comm (D s)]
  have hsm : MeasurableSet (Ioo r R \ F) := measurableSet_Ioo.diff hF.measurableSet
  have hae : (Ioo r R \ F : Set ℝ) =ᵐ[volume] Ioo r R := sdiff_null_ae_eq_self (hF.measure_zero _)
  have hval : ∫⁻ s in Ioo r R, E / L / ENNReal.ofReal s = E := by
    have h1 : ∫⁻ s in Ioo r R, ENNReal.ofReal s⁻¹ = L := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((continuousOn_inv₀.mono fun s hs => (hr.trans_le hs.1).ne').integrableOn_compact
          isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs =>
          inv_nonneg.2 (hr.trans hs.1).le)), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hrR.le, integral_inv_of_pos hr (hr.trans hrR)]
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun s => E / L * ENNReal.ofReal s⁻¹)
      fun s hs => by rw [ENNReal.div_eq_inv_mul, mul_comm, ← ENNReal.ofReal_inv_of_pos
        (hr.trans hs.1)], lintegral_const_mul' _ _ (ENNReal.div_ne_top hE (by simp [L, hlog])), h1,
      ENNReal.div_mul_cancel (by simp [hlog]) ENNReal.ofReal_ne_top]
  have hlt : ∫⁻ s in Ioo r R \ F, E / L / ENNReal.ofReal s < ∫⁻ s in Ioo r R \ F, D s :=
    setLIntegral_strict_mono hsm (by
        rw [measure_congr hae, Real.volume_Ioo]
        simp [hrR])
      hgm.lintegral_prod_right' (by rwa [setLIntegral_congr hae, hval]) (.of_forall hpt)
  rw [setLIntegral_congr hae, setLIntegral_congr hae, hval] at hlt
  exact hlt.not_ge hDE

/-- **A path moves at most its length.** -/
theorem edist_le_lintegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : ℝ → G} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t) {h : ℝ → ℝ≥0∞}
    (hh : ∀ t ∈ Ioo a b, ‖deriv f t‖ₑ ≤ h t) :
    edist (f b) (f a) ≤ ∫⁻ t in Ioo a b, h t := by
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hh)
  rcases eq_or_ne (∫⁻ t in Ioo a b, ‖deriv f t‖ₑ) ⊤ with htop | htop
  · simp [htop]
  have hint : IntervalIntegrable (deriv f) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact ⟨(stronglyMeasurable_deriv f).aestronglyMeasurable, lt_top_iff_ne_top.2 htop⟩
  rw [edist_eq_enorm_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun t ht => (hd t ht).hasDerivAt) hint, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  exact enorm_integral_le_lintegral_enorm _

end Analysis.ShortArc
