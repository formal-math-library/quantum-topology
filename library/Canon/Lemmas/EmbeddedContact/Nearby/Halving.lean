/-
Solutions of nearly holomorphic equations on long cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderBound
import Canon.Lemmas.EmbeddedContact.Nearby.HolderBound
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Solutions on long cylinders

A bounded solution of an equation on a long cylinder that is near `∂ₛ f + i ∂ₜ f + B s f = 0`, with
a nondegenerate loop `B s` of symmetric maps, is at most half as large in the middle.  The length
and the other constants are the same for all loops of a path.

## Main results

* `FloerAnalysis.exists_halving`: solutions are small in the middle.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes MeasureTheory Metric Set
open EmbeddedContact (HasCylinderBound cylinder_integral_le_add exists_forall_hasCylinderBound
  integrable_circle_integral)
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis

/-- The integral over a disc of diameter one is at most the integral over the cylinder. -/
private theorem integral_ball_le_cylinder {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    (hp : ∀ s t, G (s, t + 1) = G (s, t)) {R : ℝ} (hR : ∀ s t, R ≤ |s| → G (s, t) = 0) (z₀ : ℂ) :
    ∫ z in ball z₀ (1 / 2), G (z.re, z.im) ≤ ∫ s : ℝ, ∫ t in (0 : ℝ)..1, G (s, t) := by
  set S := Ioc (z₀.re - 1 / 2) (z₀.re + 1 / 2) ×ˢ Ioc (z₀.im - 1 / 2) (z₀.im + 1 / 2)
  have hmp : MeasurePreserving (fun z : ℂ => (z.re, z.im)) (volume : Measure ℂ) volume :=
    Complex.volume_preserving_equiv_real_prod
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hi : IntegrableOn G S :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h1 : ∫ z in ball z₀ (1 / 2), G (z.re, z.im) ≤ ∫ x in S, G x := by
    have h2 : ∫ z in (fun z : ℂ => (z.re, z.im)) ⁻¹' S, G (z.re, z.im) = ∫ x in S, G x :=
      hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding G S
    rw [← h2]
    refine setIntegral_mono_set ?_ (.of_forall fun z => hG0 _)
      (.of_forall fun z (hz : z ∈ ball z₀ (1 / 2)) => ?_)
    · exact (hmp.integrableOn_comp_preimage
        Complex.measurableEquivRealProd.measurableEmbedding).2 hi
    · rw [mem_ball, dist_eq_norm] at hz
      have h3 := abs_lt.1 ((Complex.abs_re_le_norm (z - z₀)).trans_lt hz)
      have h4 := abs_lt.1 ((Complex.abs_im_le_norm (z - z₀)).trans_lt hz)
      rw [Complex.sub_re] at h3
      rw [Complex.sub_im] at h4
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine h1.trans ?_
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  have h2 (s : ℝ) : ∫ t in Ioc (z₀.im - 1 / 2) (z₀.im + 1 / 2), G (s, t) =
      ∫ t in (0 : ℝ)..1, G (s, t) := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have h3 := Function.Periodic.intervalIntegral_add_eq (f := fun t => G (s, t)) (T := 1) (hp s)
      (z₀.im - 1 / 2) 0
    rwa [zero_add, show z₀.im - 1 / 2 + 1 = z₀.im + 1 / 2 by ring] at h3
  simp only [h2]
  exact setIntegral_le_integral (integrable_circle_integral hG hR)
    (.of_forall fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ => hG0 _)

/-- The `L²` estimate of a solution on a long cylinder. -/
private theorem exists_integral_ball_le :
    ∃ k, 0 < k ∧ ∀ {A : ℝ → ℂ →L[ℝ] ℂ} {C ε L q a : ℝ} {f : ℂ → ℂ}, 0 < C →
    HasCylinderBound A (√C)⁻¹ → Continuous A → Function.Periodic A 1 → 0 ≤ ε → ε ≤ 1 →
    4 * C * ε ^ 2 ≤ 1 → 1 ≤ L → 0 ≤ q → ContDiffOn ℝ ∞ f {z | |z.re| < L} → (∀ z, f (z + I) = f z) →
    (∀ z, |z.re| < L → ‖f z‖ ≤ a ∧ ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + A z.im (f z)‖ ≤
      q + ε * ‖fderiv ℝ f z‖) →
    ∀ z₀, z₀.re = 0 → ∫ z in ball z₀ (1 / 2), ‖f z‖ ^ 2 ≤ C * L * (k * (q + a / L)) ^ 2 := by
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let ψ₀ : ContDiffBump (0 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  obtain ⟨c₀, hc₀⟩ := (χ₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hc₀0 : 0 ≤ c₀ := (norm_nonneg _).trans (hc₀ 0)
  refine ⟨3 * (1 + 3 * c₀), by positivity, fun {A C ε L q a f} hC hA hAc hAp hε hε1 hCε hL hq hf hfp
    hfa z₀ hz₀ => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have ha : 0 ≤ a := (norm_nonneg _).trans (hfa 0 (by simpa using hL0)).1
  set ℓ : ℂ →L[ℝ] ℝ := L⁻¹ • reCLM
  have hℓ (z : ℂ) : ℓ z = z.re / L := by simp [ℓ, div_eq_inv_mul]
  have hℓn : ‖ℓ‖ ≤ L⁻¹ := by
    rw [norm_smul, reCLM_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  set χ : ℂ → ℝ := fun z => χ₀ (ℓ z)
  have hχ : ContDiff ℝ ∞ χ := χ₀.contDiff.comp ℓ.contDiff
  have hχs {z : ℂ} (hz : z ∈ tsupport χ) : |z.re| ≤ 3 / 4 * L := by
    have h1 := tsupport_comp_subset_preimage χ₀ ℓ.continuous hz
    rw [χ₀.tsupport_eq, mem_preimage, mem_closedBall, dist_zero_right, hℓ, norm_div,
      Real.norm_eq_abs, Real.norm_of_nonneg hL0.le, div_le_iff₀ hL0] at h1
    exact h1
  have hχd (z : ℂ) : ‖fderiv ℝ χ z‖ ≤ c₀ / L := by
    have h1 : fderiv ℝ χ z = (fderiv ℝ χ₀ (ℓ z)).comp ℓ :=
      (((χ₀.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp z
        ℓ.hasFDerivAt).fderiv
    rw [h1, div_eq_mul_inv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hc₀ _)
  set U : Set ℂ := {z | |z.re| < L}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hh := contDiff_smul_of_tsupport_subset hU hf hχ fun z hz => (hχs hz).trans_lt (by linarith)
  set h := fun z => χ z • f z
  have hz0 {z : ℂ} (hz : 3 / 4 * L < |z.re|) : h =ᶠ[nhds z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz.not_ge (hχs h)] with x hx
    simp [h, hx]
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set F := fun x => h (e.symm x)
  have hF : ContDiff ℝ ∞ F := hh.comp e.symm.contDiff
  have hFd (x v : ℝ × ℝ) : fderiv ℝ F x v = fderiv ℝ h (e.symm x) (e.symm v) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) (e.symm.comp_right_fderiv (f := h) (x := x))
  have hre (s t : ℝ) : (e.symm (s, t)).re = s ∧ (e.symm (s, t)).im = t := by
    simp [e, equivRealProdCLM_symm_apply]
  have hFp (s t : ℝ) : F (s, t + 1) = F (s, t) := by
    have h1 : e.symm (s, t + 1) = e.symm (s, t) + I := by
      simp [e, equivRealProdCLM_symm_apply]
      ring
    simp only [F, h, χ, h1, hfp, hℓ, add_re, I_re, add_zero]
  have hF0 (s t : ℝ) (hs : 3 / 4 * L < |s|) : F (s, t) = 0 := by
    rw [← (hre s t).1] at hs
    exact (hz0 hs).eq_of_nhds
  have hFd0 (s t : ℝ) (hs : 3 / 4 * L < |s|) : fderiv ℝ F (s, t) = 0 := by
    rw [← (hre s t).1] at hs
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hFd, (hz0 hs).fderiv_eq]
    simp
  have hL34 {s : ℝ} (hs : L ≤ |s|) : 3 / 4 * L < |s| := lt_of_lt_of_le (by linarith) hs
  have h1 := hA F hF hFp ⟨L, fun s t hs => hF0 s t (hL34 hs)⟩
  rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_le_iff₀ hC] at h1
  set V := ∫ s : ℝ, ∫ t in (0 : ℝ)..1, ‖F (s, t)‖ ^ 2 + ‖fderiv ℝ F (s, t)‖ ^ 2
  have h2 : ∫ s : ℝ, ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ F (s, t) (1, 0) + I * fderiv ℝ F (s, t) (0, 1) + A t (F (s, t))‖ ^ 2 ≤
      2 * (q + 3 * (c₀ / L) * a) ^ 2 * (∫ s : ℝ, ∫ t in (0 : ℝ)..1, ψ₀ (s / L)) +
        2 * ε ^ 2 * V := by
    have hdF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    have hdh (x : ℝ × ℝ) : ‖fderiv ℝ h (e.symm x)‖ ≤ ‖fderiv ℝ F x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have h5 := hFd x (e v)
      rw [e.symm_apply_apply] at h5
      rw [← h5]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact (Complex.equivRealProd_apply_le' v).trans_eq (one_mul _)
    refine cylinder_integral_le_add (G := fun x => ‖fderiv ℝ F x (1, 0) +
      I * fderiv ℝ F x (0, 1) + A x.2 (F x)‖ ^ 2) (H₁ := fun x => ψ₀ (x.1 / L))
      (H₂ := fun x => ‖F x‖ ^ 2 + ‖fderiv ℝ F x‖ ^ 2) ?_ (ψ₀.continuous.comp (by fun_prop))
      ((hF.continuous.norm.pow 2).add (hdF.norm.pow 2)) (R := L) (fun s t hs => ?_) fun s t ht => ?_
    · exact (((hdF.clm_apply continuous_const).add (continuous_const.mul
        (hdF.clm_apply continuous_const))).add ((hAc.comp continuous_snd).clm_apply
        hF.continuous)).norm.pow 2
    · have h5 : ψ₀ (s / L) = 0 := ψ₀.zero_of_le_dist (by
        change (1 : ℝ) ≤ _
        rw [dist_zero_right, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hL0.le,
          one_le_div hL0]
        exact hs)
      simp [hF0 s t (hL34 hs), hFd0 s t (hL34 hs), h5]
    · have hk : 0 ≤ 2 * (q + 3 * (c₀ / L) * a) ^ 2 * ψ₀ (s / L) := by
        have := ψ₀.nonneg (x := s / L)
        positivity
      rcases lt_or_ge (3 / 4 * L) |s| with hs | hs
      · simp only [hF0 s t hs, hFd0 s t hs]
        simpa using hk
      · obtain ⟨hz1, hz2⟩ := hre s t
        have h5 : ψ₀ (s / L) = 1 := ψ₀.one_of_mem_closedBall (by
          rw [mem_closedBall, dist_zero_right, norm_div, Real.norm_eq_abs,
            Real.norm_of_nonneg hL0.le, div_le_iff₀ hL0]
          exact hs)
        set z := e.symm (s, t)
        have hzU : |z.re| < L := by
          rw [hz1]
          linarith
        obtain ⟨h6, h7⟩ := hfa z hzU
        have h8 := norm_dbar_smul_le (w := A z.im (f z)) (m := 0)
          ((hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
          (hχ.differentiable (by simp) z) hq le_rfl hε hε1 (by simpa using h7) χ₀.nonneg χ₀.le_one
          (hχd z)
        have e1 : e.symm (1, 0) = 1 := by simp [e, equivRealProdCLM_symm_apply]
        have e2 : e.symm (0, 1) = I := by simp [e, equivRealProdCLM_symm_apply]
        have h9 : fderiv ℝ F (s, t) (1, 0) + I * fderiv ℝ F (s, t) (0, 1) + A t (F (s, t)) =
            fderiv ℝ h z 1 + I * fderiv ℝ h z I + χ z • A z.im (f z) := by
          rw [hFd, hFd, e1, e2, hz2, ← map_smul]
        rw [h9, h5, mul_one]
        have h10 : ‖fderiv ℝ h z 1 + I * fderiv ℝ h z I + χ z • A z.im (f z)‖ ≤
            q + 3 * (c₀ / L) * a + ε * ‖fderiv ℝ F (s, t)‖ := by
          refine h8.trans ?_
          rw [zero_add]
          gcongr
          exact hdh _
        refine (pow_le_pow_left₀ (norm_nonneg _) h10 2).trans ?_
        nlinarith [sq_nonneg (q + 3 * (c₀ / L) * a - ε * ‖fderiv ℝ F (s, t)‖),
          mul_nonneg (sq_nonneg ε) (sq_nonneg ‖F (s, t)‖)]
  have h3 : ∫ s : ℝ, ∫ t in (0 : ℝ)..1, ψ₀ (s / L) ≤ 2 * L := by
    have h4 : ∫ s : ℝ, (Icc (-L) L).indicator (fun _ => (1 : ℝ)) s = 2 * L := by
      rw [integral_indicator measurableSet_Icc]
      simp [hL0.le]
      ring
    rw [← h4]
    refine integral_mono_of_nonneg (.of_forall fun s => ?_)
      ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
      (.of_forall fun s => ?_)
    · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => ψ₀.nonneg
    · simp only [intervalIntegral.integral_const, sub_zero, one_smul]
      by_cases hs : s ∈ Icc (-L) L
      · rw [indicator_of_mem hs]
        exact ψ₀.le_one
      · rw [indicator_of_notMem hs]
        refine (ψ₀.zero_of_le_dist ?_).le
        change (1 : ℝ) ≤ _
        rw [dist_zero_right, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hL0.le,
          one_le_div hL0]
        by_contra h5
        exact hs (abs_le.1 (not_le.1 h5).le)
  have h4 : ∫ z in ball z₀ (1 / 2), ‖f z‖ ^ 2 ≤ V := by
    have h5 : ∫ z in ball z₀ (1 / 2), ‖f z‖ ^ 2 =
        ∫ z in ball z₀ (1 / 2), (fun x => ‖F x‖ ^ 2) (z.re, z.im) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have h6 : e.symm (z.re, z.im) = z := e.symm_apply_apply z
      have h7 : χ z = 1 := χ₀.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right, hℓ, norm_div, Real.norm_eq_abs,
          Real.norm_of_nonneg hL0.le, div_le_iff₀ hL0]
        rw [mem_ball, dist_eq_norm] at hz
        have h8 := (Complex.abs_re_le_norm (z - z₀)).trans hz.le
        rw [sub_re, hz₀, sub_zero] at h8
        refine h8.trans ?_
        change 1 / 2 ≤ 1 / 2 * L
        linarith)
      simp only [F, h, h6, h7, one_smul]
    rw [h5]
    refine (integral_ball_le_cylinder (hF.continuous.norm.pow 2) (fun x => sq_nonneg _)
      (fun s t => by simp only [Pi.pow_apply, hFp]) (R := L)
      (fun s t hs => by simp [hF0 s t (hL34 hs)]) z₀).trans ?_
    have h6 := cylinder_integral_le_add (G := fun x => ‖F x‖ ^ 2)
      (H₁ := fun x => ‖F x‖ ^ 2 + ‖fderiv ℝ F x‖ ^ 2) (H₂ := fun _ => 0) (R := L) (k₁ := 1)
      (k₂ := 0) (hF.continuous.norm.pow 2)
      ((hF.continuous.norm.pow 2).add ((hF.continuous_fderiv (by simp)).norm.pow 2))
      continuous_const (fun s t hs => by simp [hF0 s t (hL34 hs), hFd0 s t (hL34 hs)])
      (fun s t _ => by linarith [sq_nonneg ‖fderiv ℝ F (s, t)‖])
    rw [one_mul, zero_mul, add_zero] at h6
    exact h6
  set Q := q + 3 * (c₀ / L) * a
  have hV : 0 ≤ V := integral_nonneg fun s =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  have h5 : V ≤ 8 * (C * L * Q ^ 2) := by
    have h6 := mul_le_mul_of_nonneg_left h2 hC.le
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * (2 * Q ^ 2))
    have h8 := mul_le_mul_of_nonneg_right hCε hV
    linarith
  have h6 : Q ≤ (1 + 3 * c₀) * (q + a / L) := by
    have h7 : 0 ≤ a / L := by positivity
    have h8 : Q = q + 3 * c₀ * (a / L) := by ring
    nlinarith [mul_nonneg hc₀0 hq]
  have hQ : 0 ≤ Q := by positivity
  have h7 : 8 * Q ^ 2 ≤ (3 * (1 + 3 * c₀) * (q + a / L)) ^ 2 := by
    have h8 := pow_le_pow_left₀ hQ h6 2
    rw [mul_assoc, mul_pow]
    linarith [sq_nonneg Q]
  calc _ ≤ C * L * (8 * Q ^ 2) := (h4.trans h5).trans_eq (by ring)
    _ ≤ _ := by gcongr

/-- **Solutions on long cylinders are small in the middle.** -/
theorem exists_halving {B : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hB : Continuous fun x : ℝ × ℝ => B x.1 x.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (B s) ∧ IsNondegeneratePotential (B s)) :
    ∃ L η ε C : ℝ, 0 < L ∧ 0 < η ∧ 0 < ε ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ (f : ℂ → ℂ) (a κ : ℝ), 0 ≤ κ →
      ContDiffOn ℝ ∞ f {z | |z.re| < L} → (∀ z, f (z + I) = f z) →
      (∀ z, |z.re| < L → ‖f z‖ ≤ a ∧ ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I + B s z.im (f z)‖ ≤
        η * a + ε * ‖fderiv ℝ f z‖ + κ) →
      ∀ z, z.re = 0 → ‖f z‖ ≤ a / 2 + C * κ := by
  obtain ⟨C₀, hC₀, hBC⟩ : ∃ C > 0, ∀ s ∈ Icc (0 : ℝ) 1, HasCylinderBound (B s) (√C)⁻¹ := by
    obtain ⟨c, hc, h⟩ := exists_forall_hasCylinderBound hB h
    exact ⟨(c ^ 2)⁻¹, by positivity, by simpa [Real.sqrt_inv, Real.sqrt_sq hc.le] using h⟩
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_forall_norm_sub_le_rpow
  obtain ⟨m, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hB.continuousOn
  obtain ⟨C₁, H₁⟩ := H₁ m (1 / 2) (by norm_num)
  obtain ⟨k, hk, H₂⟩ := exists_integral_ball_le
  set D := |C₁|
  have hD : 0 ≤ D := abs_nonneg C₁
  set L := 1 + 16 * (D * k) ^ 2 * C₀
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := one_pos.trans_le hL
  set P := √(C₀ * L)
  have hP : P ^ 2 = C₀ * L := Real.sq_sqrt (by positivity)
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hPL : D * k * P ≤ 1 / 4 * L := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hP]
    nlinarith
  set E := D * (1 + k * P)
  have hE : 0 ≤ E := by positivity
  set ε := min (min ε₁ 1) (1 / (2 * √C₀))
  have hε : 0 < ε := by positivity
  have hε2 : 4 * C₀ * ε ^ 2 ≤ 1 := by
    have h1 : ε * (2 * √C₀) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le] at h2
    linarith
  refine ⟨L, 1 / (4 * (E + 1)), ε, E, hL0, by positivity, hε,
    fun s hs f a κ hκ hf hfp hfa z hz => ?_⟩
  set η := 1 / (4 * (E + 1))
  have hη : E * η ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ha : 0 ≤ a := (norm_nonneg _).trans (hfa 0 (by simpa using hL0)).1
  have h1 := H₂ hC₀ (hBC s hs) (hB.comp (by fun_prop : Continuous fun t : ℝ => (s, t)))
    (h s hs).1.periodic hε.le ((min_le_left _ _).trans (min_le_right _ _)) hε2 hL
    (q := η * a + κ) (a := a) (by positivity) hf hfp (fun z hz => ⟨(hfa z hz).1, by
      linarith [(hfa z hz).2]⟩) z hz
  set q := η * a + κ
  have hq : 0 ≤ q := by positivity
  have hball : closedBall z (1 / 2) ⊆ {z | |z.re| < L} := fun w hw => by
    have h2 := (Complex.abs_re_le_norm (w - z)).trans ((dist_eq_norm w z).symm.trans_le hw)
    rw [sub_re, hz, sub_zero] at h2
    exact h2.trans_lt (by linarith)
  have hm' (t : ℝ) : ‖B s t‖ ≤ m := by
    obtain ⟨t', ht', h2⟩ := (h s hs).1.periodic.exists_mem_Ico₀ one_pos t
    rw [h2]
    exact hm (s, t') ⟨hs, Ico_subset_Icc_self ht'⟩
  have heq (w : ℂ) (hw : w ∈ ball z (1 / 2)) : ‖fderiv ℝ f w 1 + I * fderiv ℝ f w I‖ ≤
      q + m * ‖f w‖ + ε₁ * ‖fderiv ℝ f w‖ := by
    have h3 := (hfa w (hball (ball_subset_closedBall hw))).2
    have h4 : ‖B s w.im (f w)‖ ≤ m * ‖f w‖ := (B s w.im).le_of_opNorm_le (hm' _) _
    have h5 : ε * ‖fderiv ℝ f w‖ ≤ ε₁ * ‖fderiv ℝ f w‖ := by
      gcongr
      exact (min_le_left _ _).trans (min_le_left _ _)
    have h6 := norm_sub_le (fderiv ℝ f w 1 + I * fderiv ℝ f w I + B s w.im (f w))
      (B s w.im (f w))
    rw [add_sub_cancel_right] at h6
    linarith
  have h2 := (H₁ f z q (P * (k * (q + a / L))) hq (by positivity)
    (hf.mono (ball_subset_closedBall.trans hball))
    (((hf.continuousOn.mono hball).norm.pow 2).integrableOn_compact (isCompact_closedBall z _)
      |>.mono_set ball_subset_closedBall) (h1.trans_eq (by rw [mul_pow P, hP])) heq z
      (mem_ball_self (by norm_num))).1
  have h3 : C₁ * (q + P * (k * (q + a / L))) ≤ D * (q + P * (k * (q + a / L))) := by
    gcongr
    exact le_abs_self C₁
  have h4 : D * (q + P * (k * (q + a / L))) = E * q + D * k * P * (a / L) := by ring
  have h5 : D * k * P * (a / L) ≤ 1 / 4 * a := by
    calc D * k * P * (a / L) ≤ 1 / 4 * L * (a / L) := by gcongr
      _ = 1 / 4 * a := by field_simp
  have h6 := mul_le_mul_of_nonneg_right hη ha
  have h7 : E * q = E * η * a + E * κ := by ring
  linarith

end FloerAnalysis
