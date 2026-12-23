import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Morrey's inequality on convex sets

For a map that is `C¹` on a bounded convex set of an `n`-dimensional space, `Lᵖ` norms of the
differential with `n < p` bound the oscillation by a `(1 - n / p)`th power of the distance.
The proof averages the fundamental theorem of calculus along segments from a fixed point.
-/

open MeasureTheory Module Set Metric
open scoped ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {D : Set E} {u : E → V} {u' : E → E →L[ℝ] V} {p R : ℝ}

/-- A dilation about `x` by the factor `t` multiplies integrals by `t ^ (-dim)`. -/
theorem lintegral_comp_dilation {g : E → ℝ≥0∞} (hg : Measurable g) (x : E) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, g (x + t • (y - x)) ∂μ
      = ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ))) * ∫⁻ z, g z ∂μ := by
  have h : ∀ y, x + t • (y - x) = (x - t • x) + t • y := fun y => by
    rw [smul_sub]; abel
  simp_rw [h]
  have hm : Measurable fun z => g (x - t • x + z) := hg.comp (measurable_const_add _)
  rw [← lintegral_map hm (measurable_const_smul t), Measure.map_addHaar_smul μ ht.ne',
    lintegral_smul_measure, lintegral_add_left_eq_self g, smul_eq_mul, Real.rpow_neg ht.le,
    Real.rpow_natCast, abs_of_pos (by positivity)]

/-- Hölder's inequality for a function composed with a dilation, integrated over a set. -/
theorem setLIntegral_comp_dilation_le {g : E → ℝ≥0∞} (hg : Measurable g) (D : Set E) (x : E)
    {t : ℝ} (ht : 0 < t) (hp : 1 < p) :
    ∫⁻ y in D, g (x + t • (y - x)) ∂μ
      ≤ ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / p))
        * ((∫⁻ z, g z ^ p ∂μ) ^ (1 / p) * μ D ^ (1 - 1 / p)) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hgm : Measurable fun y => g (x + t • (y - x)) := hg.comp (by fun_prop)
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict D) hpq (g := fun _ => 1)
    hgm.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] at key
  have hq : 1 / Real.conjExponent p = 1 - 1 / p := by
    simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]
  rw [hq] at key
  refine key.trans ?_
  rw [← mul_assoc]
  gcongr
  calc (∫⁻ y in D, g (x + t • (y - x)) ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ y, g (x + t • (y - x)) ^ p ∂μ) ^ (1 / p) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [lintegral_comp_dilation (hg.pow_const p) x ht,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
          mul_one_div]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A map that is `C¹` on a convex set moves along a segment by at most the integral of the norm
of its differential. -/
theorem enorm_sub_le_lintegral_segment (hD : Convex ℝ D)
    (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖u y - u x‖ₑ
      ≤ ‖y - x‖ₑ * ∫⁻ t in Ioo (0 : ℝ) 1, D.indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x)) := by
  set h : ℝ → E := fun t => x + t • (y - x)
  have hmem : MapsTo h (Icc 0 1) D := fun t ht => hD.add_smul_sub_mem hx hy ht
  have hh : ∀ t, HasDerivAt h (y - x) t := fun t => by
    simpa [h] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u ∘ h) (u' (h t) (y - x)) (Icc 0 1) t :=
    fun t ht => (hu _ (hmem ht)).comp_hasDerivWithinAt t (hh t).hasDerivWithinAt hmem
  have hc : ContinuousOn (fun t => u' (h t) (y - x)) (Icc 0 1) :=
    (hu'.comp (by fun_prop) hmem).clm_apply continuousOn_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simp only [Function.comp_apply, h, zero_smul, add_zero, one_smul, add_sub_cancel] at he
  rw [← he, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← lintegral_const_mul' _ _ enorm_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioo ?_)
  intro t ht
  rw [indicator_of_mem (hmem (Ioo_subset_Icc_self ht))]
  exact ((u' (h t)).le_opENorm (y - x)).trans_eq (mul_comm _ _)

/-- The averaged Morrey inequality: the `L¹` distance to the value at a point of a bounded convex
set is bounded by the `Lᵖ` norm of the differential, `p` above the dimension. -/
theorem setLIntegral_enorm_sub_le (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hdim : (finrank ℝ E : ℝ) < p)
    (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x : E} (hx : x ∈ D) :
    ∫⁻ y in D, ‖u y - u x‖ₑ ∂μ
      ≤ ENNReal.ofReal (R * (p / (p - finrank ℝ E)))
        * ((∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ) ^ (1 / p) * μ D ^ (1 - 1 / p)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set g : E → ℝ≥0∞ := D.indicator fun z => ‖u' z‖ₑ
  have hgm : Measurable g := by
    classical
    rw [show g = D.piecewise (fun z => ‖u' z‖ₑ) 0 from piecewise_eq_indicator.symm]
    exact hu'.enorm.measurable_piecewise continuousOn_const hDm
  have hgp : ∫⁻ z, g z ^ p ∂μ = ∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ := by
    rw [← lintegral_indicator hDm]
    congr with z
    by_cases hz : z ∈ D <;> simp [g, hz, zero_lt_one.trans hp]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hexp : -1 < -n / p := by rw [lt_div_iff₀ (by linarith)]; linarith
  have ht : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-n / p))
      = ENNReal.ofReal (p / (p - n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hexp), Real.one_rpow, Real.zero_rpow (by linarith)]
    · have : (0 : ℝ) < p := by linarith
      congr 1
      field_simp
      ring
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
  calc ∫⁻ y in D, ‖u y - u x‖ₑ ∂μ
      ≤ ∫⁻ y in D, (ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1, g (x + t • (y - x))) ∂μ := by
        refine setLIntegral_mono' hDm fun y hy =>
          (enorm_sub_le_lintegral_segment hD hu hu' hx hy).trans ?_
        rw [← ofReal_norm]
        gcongr
        exact hR x hx y hy
    _ = ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in D, g (x + t • (y - x)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap]
        exact (hgm.comp (f := fun q : E × ℝ => x + q.2 • (q.1 - x)) (by fun_prop)).aemeasurable
    _ ≤ ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-n / p))
          * ((∫⁻ z, g z ^ p ∂μ) ^ (1 / p) * μ D ^ (1 - 1 / p)) := by
        gcongr ENNReal.ofReal R * ?_
        exact setLIntegral_mono' measurableSet_Ioo fun t ht =>
          setLIntegral_comp_dilation_le hgm D x ht.1 hp
    _ = _ := by
        rw [lintegral_mul_const _ (by fun_prop), ht, hgp, ← mul_assoc,
          ← ENNReal.ofReal_mul ((norm_nonneg _).trans (hR x hx x hx))]

/-- Oscillation of a `C¹` map on a bounded convex set of positive measure. -/
theorem enorm_sub_le_morrey (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hdim : (finrank ℝ E : ℝ) < p)
    (hD0 : μ D ≠ 0) (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖u y - u x‖ₑ ≤ 2 * ENNReal.ofReal (R * (p / (p - finrank ℝ E))) * μ D ^ (-(1 / p))
      * (∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hfin : μ D ≠ ∞ :=
    ((Metric.isBounded_iff_subset_closedBall x).2
      ⟨R, fun z hz => by simpa [dist_eq_norm] using hR x hx z hz⟩).measure_lt_top.ne
  rw [← ENNReal.mul_le_mul_iff_left hD0 hfin]
  calc ‖u y - u x‖ₑ * μ D = ∫⁻ _ in D, ‖u y - u x‖ₑ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in D, ‖u z - u y‖ₑ + ‖u z - u x‖ₑ ∂μ := by
        gcongr with z
        rw [← enorm_neg (u z - u y), neg_sub]
        exact (by rw [sub_add_sub_cancel] : u y - u x = (u y - u z) + (u z - u x)) ▸
          enorm_add_le _ _
    _ = (∫⁻ z in D, ‖u z - u y‖ₑ ∂μ) + ∫⁻ z in D, ‖u z - u x‖ₑ ∂μ := by
        refine lintegral_add_left' (ContinuousOn.aemeasurable ?_ hDm) _
        exact (ContinuousOn.sub (fun z hz => (hu z hz).continuousWithinAt) continuousOn_const).enorm
    _ ≤ _ + _ := add_le_add (setLIntegral_enorm_sub_le hD hDm hR hp hdim hu hu' hy)
        (setLIntegral_enorm_sub_le hD hDm hR hp hdim hu hu' hx)
    _ = _ := by
        rw [show (1 - 1 / p : ℝ) = -(1 / p) + 1 by ring, ENNReal.rpow_add _ _ hD0 hfin,
          ENNReal.rpow_one]
        ring

/-- Morrey's inequality: a `C¹` map on a bounded convex set of positive measure is Hölder of
exponent `1 - dim / p`, with constant controlled by the `Lᵖ` norm of its differential. -/
theorem enorm_sub_le_morrey_holder (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hdim : (finrank ℝ E : ℝ) < p)
    (hD0 : μ D ≠ 0) (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖u y - u x‖ₑ ≤ ENNReal.ofReal (4 * (p / (p - finrank ℝ E))
        * R ^ ((finrank ℝ E : ℝ) / p) * ‖y - x‖ ^ (1 - (finrank ℝ E : ℝ) / p))
      * μ D ^ (-(1 / p)) * (∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  set n : ℝ := (finrank ℝ E : ℝ)
  set r := ‖y - x‖
  have hr : 0 < r := norm_sub_pos_iff.2 hne
  have hR0 : 0 < R := hr.trans_le (hR x hx y hy)
  set S := D ∩ closedBall x r
  have hS : μ D * ENNReal.ofReal ((r / R) ^ n) ≤ μ S := by
    have hl : r / R ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hR0).2 (hR x hx y hy)⟩
    calc μ D * ENNReal.ofReal ((r / R) ^ n) = μ (AffineMap.homothety x (r / R) '' D) := by
          rw [Measure.addHaar_image_homothety, mul_comm, abs_of_nonneg (by positivity)]
          simp [n]
      _ ≤ μ S := measure_mono (by
          rintro _ ⟨z, hz, rfl⟩
          rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
          refine ⟨hD.add_smul_sub_mem hx hz hl, ?_⟩
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hl.1, div_mul_eq_mul_div, div_le_iff₀ hR0]
          exact mul_le_mul_of_nonneg_left (hR x hx z hz) hr.le)
  have hS0 : μ S ≠ 0 := by
    refine (lt_of_lt_of_le ?_ hS).ne'
    exact ENNReal.mul_pos hD0 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hS2 : ∀ a ∈ S, ∀ b ∈ S, ‖b - a‖ ≤ 2 * r := fun a ha b hb => by
    have := dist_triangle_right b a x
    rw [dist_eq_norm] at this
    linarith [mem_closedBall.1 ha.2, mem_closedBall.1 hb.2]
  have hmain := enorm_sub_le_morrey (μ := μ) (hD.inter (convex_closedBall x r))
    (hDm.inter measurableSet_closedBall) hS2 hp hdim hS0
    (fun z hz => (hu z hz.1).mono inter_subset_left) (hu'.mono inter_subset_left)
    ⟨hx, mem_closedBall_self hr.le⟩ ⟨hy, by simp [r, dist_eq_norm]⟩
  refine hmain.trans ?_
  calc _ ≤ 2 * ENNReal.ofReal (2 * r * (p / (p - n)))
          * (μ D * ENNReal.ofReal ((r / R) ^ n)) ^ (-(1 / p))
          * (∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ) ^ (1 / p) := by
        gcongr ?_ * ?_ * ?_ ^ (1 / p)
        · rfl
        · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          gcongr
        · exact lintegral_mono_set inter_subset_left
    _ = _ := by
        rw [ENNReal.mul_rpow_of_ne_zero hD0 (ENNReal.ofReal_pos.2 (by positivity)).ne',
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        have hid : 4 * (p / (p - n)) * R ^ (n / p) * r ^ (1 - n / p)
            = 2 * (2 * r * (p / (p - n))) * ((r / R) ^ n) ^ (-(1 / p)) := by
          rw [← Real.rpow_mul (by positivity), Real.div_rpow hr.le hR0.le,
            show n * -(1 / p) = -(n / p) by ring, Real.rpow_neg hr.le, Real.rpow_neg hR0.le,
            Real.rpow_sub hr, Real.rpow_one]
          field_simp
          ring
        have hnn : (0 : ℝ) ≤ 2 * (2 * r * (p / (p - n))) := by
          have : 0 < p - n := by linarith
          positivity
        rw [hid, ENNReal.ofReal_mul hnn, ENNReal.ofReal_mul (p := 2) zero_le_two,
          ENNReal.ofReal_ofNat]
        ring

/-- Sobolev's bound: on a bounded convex set the values of a `C¹` map are bounded by the `Lᵖ`
norms of the map and of its differential. -/
theorem enorm_le_morrey (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) (hp : 1 < p) (hdim : (finrank ℝ E : ℝ) < p)
    (hD0 : μ D ≠ 0) (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) (hu' : ContinuousOn u' D)
    {x : E} (hx : x ∈ D) :
    ‖u x‖ₑ ≤ μ D ^ (-(1 / p)) * ((∫⁻ z in D, ‖u z‖ₑ ^ p ∂μ) ^ (1 / p)
      + ENNReal.ofReal (R * (p / (p - finrank ℝ E)))
        * (∫⁻ z in D, ‖u' z‖ₑ ^ p ∂μ) ^ (1 / p)) := by
  have hfin : μ D ≠ ∞ :=
    ((Metric.isBounded_iff_subset_closedBall x).2
      ⟨R, fun z hz => by simpa [dist_eq_norm] using hR x hx z hz⟩).measure_lt_top.ne
  have hum : AEMeasurable (fun z => ‖u z‖ₑ) (μ.restrict D) :=
    (ContinuousOn.enorm fun z hz => (hu z hz).continuousWithinAt).aemeasurable hDm
  have hpq := Real.HolderConjugate.conjExponent hp
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict D) hpq (g := fun _ => 1)
    hum aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] at key
  rw [show 1 / Real.conjExponent p = 1 - 1 / p by
    simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]] at key
  rw [← ENNReal.mul_le_mul_iff_left hD0 hfin]
  calc ‖u x‖ₑ * μ D = ∫⁻ _ in D, ‖u x‖ₑ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in D, ‖u z‖ₑ + ‖u z - u x‖ₑ ∂μ := by
        gcongr with z
        rw [← enorm_neg (u z - u x), neg_sub]
        exact le_trans (by rw [add_sub_cancel]) (enorm_add_le (u z) (u x - u z))
    _ = (∫⁻ z in D, ‖u z‖ₑ ∂μ) + ∫⁻ z in D, ‖u z - u x‖ₑ ∂μ := lintegral_add_left' hum _
    _ ≤ _ + _ := add_le_add key (setLIntegral_enorm_sub_le hD hDm hR hp hdim hu hu' hx)
    _ = _ := by
        rw [show (1 - 1 / p : ℝ) = -(1 / p) + 1 by ring, ENNReal.rpow_add _ _ hD0 hfin,
          ENNReal.rpow_one]
        ring

end FloerAnalysis
