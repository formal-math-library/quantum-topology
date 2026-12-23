/-
Estimates of solutions of Cauchy-Riemann equations near the edge of a half-plane.
-/
import Canon.Lemmas.BareCurves.Linear.Coordinates
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneEstimate
import Canon.Lemmas.FloerAnalysis.LP.Morrey

/-!
# Estimates near the edge

The derivative of a map on a piece of the half-plane that is real on the edge is bounded in `L⁴` by
the map and by `∂ₛ + i ∂ₜ`.  A map with derivative in `L⁴` is Hölder continuous of exponent one
half.

## Main results

* `BareCurves.exists_eLpNorm_smul_fderivWithin_le`: the derivative.
* `BareCurves.exists_norm_sub_le`: the oscillation.
-/

open Complex FloerAnalysis MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace BareCurves

variable {n : ℕ}

/-- The estimate of the half-plane for Lipschitz maps. -/
theorem exists_eLpNorm_fderiv_lipschitz_le (n : ℕ) : ∃ C : ℝ≥0, ∀ (v : ℝ × ℝ → Fin n → ℂ) (K : ℝ≥0),
    LipschitzOnWith K v halfPlane → HasCompactSupport v → (∀ t k, (v (0, t) k).im = 0) →
      eLpNorm (fderiv ℝ v) 4 (volume.restrict {z | 0 < z.1}) ≤
        C * eLpNorm (fun z => fderiv ℝ v z (1, 0) + I • fderiv ℝ v z (0, 1)) 4
          (volume.restrict {z | 0 < z.1}) := by
  obtain ⟨C, hC⟩ := LP.exists_eLpNorm_fderiv_le_prod (p := 4) (by norm_num) (by simp) n
  obtain ⟨σ, hσn, hσI, hσfix⟩ := LP.exists_conj_pi n
  exact ⟨2 * C, fun v K hv hvs hb => LP.eLpNorm_fderiv_halfPlane_le
    (I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) σ hσn (fun x => by simp [hσI]) (by norm_num)
    (by simp) (fun f hf hfs => by simpa using hC f hf hfs) hv hvs fun t => (hσfix _).2 (hb t)⟩

theorem convex_halfPlane : Convex ℝ halfPlane :=
  (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

theorem isClosed_halfPlane : IsClosed halfPlane :=
  isClosed_le continuous_const continuous_fst

/-- A map of class `C¹` on the half-plane with compact support is Lipschitz. -/
theorem exists_lipschitzOnWith {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u halfPlane) (hs : HasCompactSupport u) :
    ∃ K : ℝ≥0, LipschitzOnWith K u halfPlane := by
  obtain ⟨B, hB⟩ := (hs.isCompact.inter_left isClosed_halfPlane).exists_bound_of_continuousOn
    ((hu.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).mono inter_subset_left)
  refine ⟨B.toNNReal, convex_halfPlane.lipschitzOnWith_of_nnnorm_fderivWithin_le
    (hu.differentiableOn one_ne_zero) fun q hq => ?_⟩
  by_cases h : q ∈ tsupport u
  · rw [← NNReal.coe_le_coe]
    exact (hB q ⟨hq, h⟩).trans (Real.le_coe_toNNReal B)
  · have h0 : u =ᶠ[nhds q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    rw [(h0.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h0.self_of_nhds]
    simp

/-- **The derivative near the edge**, cut off, is bounded in `L⁴` by the map and by `∂ₛ + i ∂ₜ`. -/
theorem exists_eLpNorm_smul_fderivWithin_le (n : ℕ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKp : K ⊆ halfPlane) {χ : ℝ × ℝ → ℝ} (hχ : ContDiffOn ℝ 1 χ halfPlane)
    (hχK : ∀ q ∉ K, χ q = 0) :
    ∃ C : ℝ≥0, ∀ (v : ℝ × ℝ → Fin n → ℂ) (M : ℝ≥0), (∀ q ∈ K, ContDiffWithinAt ℝ 1 v halfPlane q) →
      (∀ t k, ((0 : ℝ), t) ∈ K → (v (0, t) k).im = 0) → (∀ q ∈ K, ‖v q‖ ≤ M) →
        eLpNorm (fun q => χ q • fderivWithin ℝ v halfPlane q) 4 (volume.restrict K) ≤
          C * (M + eLpNorm (fun q => χ q • (fderivWithin ℝ v halfPlane q (1, 0) +
            I • fderivWithin ℝ v halfPlane q (0, 1))) 4 (volume.restrict K)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_lipschitz_le n
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ q ∈ K, ‖fderivWithin ℝ χ halfPlane q‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((hχ.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).mono hKp)
    exact ⟨B.toNNReal, fun q hq => (hB q hq).trans (Real.le_coe_toNNReal B)⟩
  have hKm := hK.measurableSet
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKf.lt_top⟩
  refine ⟨(C + 1) * (1 + 2 * B * (volume K ^ (1 / 4 : ℝ)).toNNReal), fun v M hv hb hM => ?_⟩
  have h0 : ∀ q ∉ K, (fun q => χ q • v q) =ᶠ[nhds q] fun _ => 0 := fun q hq => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with y hy
    rw [hχK y hy, zero_smul]
  have hu : ContDiffOn ℝ 1 (fun q => χ q • v q) halfPlane := fun q hq => by
    by_cases h : q ∈ K
    · exact (hχ q hq).smul (hv q h)
    · exact (contDiffWithinAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq
        ((h0 q h).filter_mono nhdsWithin_le_nhds) (h0 q h).self_of_nhds
  have hus : HasCompactSupport fun q => χ q • v q :=
    HasCompactSupport.intro hK fun q hq => (h0 q hq).self_of_nhds
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith hu hus
  have h1 := hC _ L hL hus fun t k => by
    by_cases h : ((0 : ℝ), t) ∈ K
    · simp [hb t k h]
    · simp [hχK _ h]
  set P : Set (ℝ × ℝ) := {z | 0 < z.1} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const measurable_fst
  set D : ℝ × ℝ → Fin n → ℂ := fun q => fderivWithin ℝ v halfPlane q (1, 0) +
    I • fderivWithin ℝ v halfPlane q (0, 1) with hD
  have hpos : ∀ q ∈ P, halfPlane ∈ nhds q := fun q hq => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy
    exact le_of_lt hy
  have hder : ∀ q ∈ P ∩ K, fderiv ℝ (fun q => χ q • v q) q = χ q • fderivWithin ℝ v halfPlane q +
      (fderivWithin ℝ χ halfPlane q).smulRight (v q) := fun q hq => by
    rw [← fderivWithin_of_mem_nhds (hpos q hq.1)]
    exact fderivWithin_fun_smul (uniqueDiffOn_halfPlane q (hKp hq.2))
      ((hχ q (hKp hq.2)).differentiableWithinAt one_ne_zero)
      ((hv q hq.2).differentiableWithinAt one_ne_zero)
  have e1 : ∀ q ∈ K, ∀ w : ℝ × ℝ, ‖fderivWithin ℝ χ halfPlane q w • v q‖ ≤ B * M * ‖w‖ :=
    fun q hq w => by
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hB q hq) (norm_nonneg w))) (hM q hq) (norm_nonneg _) (by positivity)
  have h2 : ∀ q ∈ P, ‖fderiv ℝ (fun q => χ q • v q) q (1, 0) +
      I • fderiv ℝ (fun q => χ q • v q) q (0, 1)‖ ≤
        K.indicator (fun q => ‖χ q • D q‖ + 2 * B * M) q := fun q hq => by
    by_cases h : q ∈ K
    · have e : (χ q • fderivWithin ℝ v halfPlane q +
          (fderivWithin ℝ χ halfPlane q).smulRight (v q)) (1, 0) +
            I • (χ q • fderivWithin ℝ v halfPlane q +
              (fderivWithin ℝ χ halfPlane q).smulRight (v q)) (0, 1) = χ q • D q +
            (fderivWithin ℝ χ halfPlane q (1, 0) • v q +
              I • fderivWithin ℝ χ halfPlane q (0, 1) • v q) := by
        simp only [hD, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add,
          smul_comm I (χ q)]
        abel
      rw [indicator_of_mem h, hder q ⟨hq, h⟩, e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
      rw [norm_smul I, norm_I, one_mul]
      have e2 := e1 q h (1, 0)
      have e3 := e1 q h (0, 1)
      simp only [Prod.norm_mk, norm_zero, norm_one, zero_le_one, sup_of_le_left, sup_of_le_right,
        mul_one] at e2 e3
      linarith
    · rw [indicator_of_notMem h, (h0 q h).fderiv_eq]
      simp
  have hKP : volume.restrict K = volume.restrict (P ∩ K) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [LP.ae_fst_ne_zero] with z hz
    exact propext ⟨fun h => ⟨lt_of_le_of_ne (hKp h) (Ne.symm hz), h⟩, fun h => h.2⟩
  have hconst : ∀ c : ℝ≥0, eLpNorm (fun _ : ℝ × ℝ => (c : ℝ)) 4 (volume.restrict K) =
      c * (volume K ^ (1 / 4 : ℝ)).toNNReal := fun c => by
    rw [eLpNorm_const' _ (by norm_num) (by simp), Measure.restrict_apply_univ, ENNReal.coe_toNNReal
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKf), show (4 : ℝ≥0∞).toReal = 4 by simp]
    simp
  have hcont : ContinuousOn (fderivWithin ℝ v halfPlane) K := fun q hq =>
    (((hv q hq).fderivWithin_right (m := 0) uniqueDiffOn_halfPlane le_rfl
      (hKp hq)).continuousWithinAt).mono hKp
  have hDm : AEStronglyMeasurable (fun q => ‖χ q • D q‖) (volume.restrict K) :=
    ((hχ.continuousOn.mono hKp).smul ((hcont.clm_apply continuousOn_const).add
      ((hcont.clm_apply continuousOn_const).const_smul I))).norm.aestronglyMeasurable hKm
  have h3 : eLpNorm (fun q => χ q • fderivWithin ℝ v halfPlane q) 4 (volume.restrict K) ≤
      eLpNorm (fderiv ℝ fun q => χ q • v q) 4 (volume.restrict P) +
        (B * M : ℝ≥0) * (volume K ^ (1 / 4 : ℝ)).toNNReal := by
    calc _ ≤ eLpNorm (fun q => ‖fderiv ℝ (fun q => χ q • v q) q‖ + (B * M : ℝ≥0)) 4
          (volume.restrict K) := by
          refine eLpNorm_mono_ae ?_
          rw [hKP]
          filter_upwards [ae_restrict_mem (hPm.inter hKm)] with q hq
          refine le_trans ?_ (le_abs_self _)
          have e := hder q hq
          rw [← sub_eq_iff_eq_add] at e
          rw [← e]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul (hB q hq.2) (hM q hq.2) (norm_nonneg _) B.2
      _ ≤ eLpNorm (fun q => ‖fderiv ℝ (fun q => χ q • v q) q‖) 4 (volume.restrict K) +
            eLpNorm (fun _ => ((B * M : ℝ≥0) : ℝ)) 4 (volume.restrict K) :=
          eLpNorm_add_le (measurable_fderiv ℝ _).norm.aestronglyMeasurable
            aestronglyMeasurable_const (by norm_num)
      _ ≤ _ := by
          rw [eLpNorm_norm, hconst, hKP]
          exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
            le_rfl
  have h4 : eLpNorm (fun q => fderiv ℝ (fun q => χ q • v q) q (1, 0) +
      I • fderiv ℝ (fun q => χ q • v q) q (0, 1)) 4 (volume.restrict P) ≤
        eLpNorm (fun q => χ q • D q) 4 (volume.restrict K) +
          (2 * B * M : ℝ≥0) * (volume K ^ (1 / 4 : ℝ)).toNNReal := by
    calc _ ≤ eLpNorm (K.indicator fun q => ‖χ q • D q‖ + 2 * B * M) 4 (volume.restrict P) :=
          eLpNorm_mono_ae (by
            filter_upwards [ae_restrict_mem hPm] with q hq
            exact (h2 q hq).trans (le_abs_self _))
      _ ≤ eLpNorm (K.indicator fun q => ‖χ q • D q‖ + 2 * B * M) 4 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun q => ‖χ q • D q‖ + ((2 * B * M : ℝ≥0) : ℝ)) 4 (volume.restrict K) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm]
          simp
      _ ≤ eLpNorm (fun q => ‖χ q • D q‖) 4 (volume.restrict K) +
            eLpNorm (fun _ => ((2 * B * M : ℝ≥0) : ℝ)) 4 (volume.restrict K) :=
          eLpNorm_add_le hDm aestronglyMeasurable_const (by norm_num)
      _ = _ := by rw [eLpNorm_norm, hconst]
  set V := (volume K ^ (1 / 4 : ℝ)).toNNReal
  set N := eLpNorm (fun q => χ q • D q) 4 (volume.restrict K)
  calc _ ≤ C * (N + (2 * B * M : ℝ≥0) * V) + (B * M : ℝ≥0) * V :=
        h3.trans (add_le_add (h1.trans (mul_le_mul_right h4 _)) le_rfl)
    _ ≤ (C + 1) * (N + (2 * B * M : ℝ≥0) * V) := by
        rw [add_mul, one_mul]
        have e : B * M ≤ 2 * B * M := by
          rw [mul_assoc, two_mul]
          exact le_self_add
        refine add_le_add le_rfl (le_add_left ?_)
        gcongr
    _ ≤ _ := by
        push_cast
        rw [mul_assoc (C + 1 : ℝ≥0∞), add_mul 1, one_mul, mul_right_comm (2 * B : ℝ≥0∞)]
        gcongr
        · exact le_add_self
        · exact le_self_add

/-- **The oscillation near the edge.** -/
theorem exists_norm_sub_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ halfPlane) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ (v : ℝ × ℝ → F) (M : ℝ≥0),
      (∀ q ∈ halfPlane ∩ ball q₀ r, ContDiffWithinAt ℝ 1 v halfPlane q) →
      eLpNorm (fderivWithin ℝ v halfPlane) 4 (volume.restrict (halfPlane ∩ ball q₀ r)) ≤ M →
      ∀ q ∈ halfPlane ∩ ball q₀ r, ∀ q' ∈ halfPlane ∩ ball q₀ r,
        ‖v q' - v q‖ ≤ C * M * √‖q' - q‖ := by
  set A := halfPlane ∩ ball q₀ r with hA
  have hAm : MeasurableSet A := isClosed_halfPlane.measurableSet.inter isOpen_ball.measurableSet
  have hA0 : volume A ≠ 0 := by
    have h1 : ({z : ℝ × ℝ | 0 < z.1} ∩ ball q₀ r).Nonempty :=
      ⟨q₀ + (r / 2, 0), by
        have h0 : 0 ≤ q₀.1 := hq₀
        show 0 < q₀.1 + r / 2
        linarith, by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Prod.norm_mk, norm_zero, Real.norm_of_nonneg
          (by linarith), max_eq_left (by linarith)]
        linarith⟩
    refine (((isOpen_lt continuous_const continuous_fst).inter isOpen_ball).measure_pos volume h1
      |>.trans_le (measure_mono ?_)).ne'
    exact inter_subset_inter_left _ fun z (hz : 0 < z.1) => hz.le
  have hAf : volume A ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  set a : ℝ≥0 := (ENNReal.ofReal (8 * (2 * r) ^ (1 / 2 : ℝ)) * volume A ^ (-(1 / 4) : ℝ)).toNNReal
    with ha
  have hae : (a : ℝ≥0∞) = ENNReal.ofReal (8 * (2 * r) ^ (1 / 2 : ℝ)) * volume A ^ (-(1 / 4) : ℝ) :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero hA0 hAf))
  refine ⟨a, fun v M hv hM q hq q' hq' => ?_⟩
  have hcont : ContinuousOn (fderivWithin ℝ v halfPlane) A := fun q hq =>
    (((hv q hq).fderivWithin_right (m := 0) uniqueDiffOn_halfPlane le_rfl
      hq.1).continuousWithinAt).mono inter_subset_left
  have h1 := enorm_sub_le_morrey_holder (μ := (volume : Measure (ℝ × ℝ))) (p := 4) (R := 2 * r)
    (convex_halfPlane.inter (convex_ball q₀ r)) hAm (fun x hx y hy => by
      have := (dist_triangle_right y x q₀).trans (add_le_add (mem_ball.1 hy.2).le
        (mem_ball.1 hx.2).le)
      rw [dist_eq_norm] at this
      linarith) (by norm_num) (by simp; norm_num) hA0
    (fun z hz => ((hv z hz).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.mono
      inter_subset_left) hcont hq hq'
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp), eLpNorm'] at hM
  have e1 : (4 * (4 / (4 - (Module.finrank ℝ (ℝ × ℝ) : ℝ))) *
      (2 * r) ^ ((Module.finrank ℝ (ℝ × ℝ) : ℝ) / 4) *
        ‖q' - q‖ ^ (1 - (Module.finrank ℝ (ℝ × ℝ) : ℝ) / 4)) =
      8 * (2 * r) ^ (1 / 2 : ℝ) * √‖q' - q‖ := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have h3 : ‖v q' - v q‖ₑ ≤ ENNReal.ofReal (a * M * √‖q' - q‖) := by
    refine h1.trans ?_
    rw [e1, ENNReal.ofReal_mul (by positivity), mul_right_comm (ENNReal.ofReal _) _ (_ ^ _), ← hae]
    refine (mul_le_mul_right (by simpa using hM) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    ring
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact_mod_cast h3

end BareCurves

end
