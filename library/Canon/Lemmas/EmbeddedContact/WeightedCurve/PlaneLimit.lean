/-
Holomorphic curves near a plane.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Smoothing
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Real.Lemmas
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FourForm

/-!
# Curves near a plane tend to a multiple of it

Holomorphic curves in a box, with a bound for their areas, come close to a plane, and discs across
the plane meet them `k` times. Then the integrals of two-forms over the curves tend to `k` times
the integral over the plane. The components of a form with a vertical factor are exact up to small
terms. For the component along the plane one averages the numbers of intersections with the discs
across it.

## Main results

* `EmbeddedContact.IsBoxCurve.integral_disc_eq`: the integrals over the discs across the plane.
* `EmbeddedContact.tendsto_integral_of_isBoxCurve`: the limit of the integrals.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- The determinant with the vertical plane. -/
theorem fourDet_vertical (v w : ℂ × ℂ) : fourDet (0, 1) (0, I) v w =
    reCLM.comp (.fst ℝ ℂ ℂ) v * imCLM.comp (.fst ℝ ℂ ℂ) w -
      reCLM.comp (.fst ℝ ℂ ℂ) w * imCLM.comp (.fst ℝ ℂ ℂ) v := by
  simp [fourDet_eq]
  ring

/-- A two-form in coordinates. -/
theorem twoForm_eq (β : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (v w : ℂ × ℂ) :
    β ![v, w] = β ![(1, 0), (I, 0)] * fourDet (0, 1) (0, I) v w +
      β ![(1, 0), (0, 1)] * (v.1.re * w.2.re - w.1.re * v.2.re) +
      β ![(1, 0), (0, I)] * (v.1.re * w.2.im - w.1.re * v.2.im) +
      β ![(I, 0), (0, 1)] * (v.1.im * w.2.re - w.1.im * v.2.re) +
      β ![(I, 0), (0, I)] * (v.1.im * w.2.im - w.1.im * v.2.im) +
      β ![(0, 1), (0, I)] * (v.2.re * w.2.im - w.2.re * v.2.im) := by
  have e (v : ℂ × ℂ) :
      v = v.1.re • (1, 0) + v.1.im • (I, 0) + v.2.re • (0, 1) + v.2.im • (0, I) := by
    ext <;> simp
  conv_lhs => rw [e v, e w]
  simp only [← twoForm_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    twoForm_self, twoForm_swap β (1, 0) (I, 0), twoForm_swap β (1, 0) (0, _),
    twoForm_swap β (I, 0) (0, _), twoForm_swap β (0, 1) (0, I), fourDet_eq]
  simp
  ring

/-- A criterion for convergence. -/
theorem tendsto_of_forall_abs_sub_le {x : ℕ → ℝ} {l C : ℝ}
    (h : ∀ η > 0, ∀ᶠ n in atTop, |x n - l| ≤ C * η) : Tendsto x atTop (𝓝 l) := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [h (e / (|C| + 1)) (by positivity)] with n hn
  rw [Real.dist_eq]
  refine hn.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

variable {Ω : Type*} [MeasurableSpace Ω] {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε δ : ℝ}
  {S : Set (ℂ × ℂ)} {ν : Measure Ω} {y v : Ω → ℂ × ℂ} {c : (ℂ → ℂ × ℂ) → ℤ} {ρ : ℂ × ℂ → ℝ}

/-- The product of two linear forms on a tangent plane. -/
theorem IsNearlyStandard.abs_sub_le {U : Set (ℂ × ℂ)} (hJ : IsNearlyStandard J K U) {x : ℂ × ℂ}
    (hx : x ∈ U) (a b : ℂ × ℂ →L[ℝ] ℝ) (v : ℂ × ℂ) :
    |a v * b (J x v) - a (J x v) * b v| ≤ 9 / 4 * (‖a‖ * ‖b‖) * ‖v‖ ^ 2 := by
  have h₁ := hJ.norm_apply_le hx v
  have h₂ (a : ℂ × ℂ →L[ℝ] ℝ) : |a (J x v)| ≤ ‖a‖ * (9 / 8 * ‖v‖) :=
    (a.le_opNorm _).trans (by gcongr)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ ‖a‖ * ‖v‖ * (‖b‖ * (9 / 8 * ‖v‖)) + ‖a‖ * (9 / 8 * ‖v‖) * (‖b‖ * ‖v‖) := by
        gcongr
        exacts [a.le_opNorm v, h₂ b, h₂ a, b.le_opNorm v]
    _ = _ := by ring

/-- Integrals of products of linear forms. -/
theorem IsHolomorphicCycle.integrable_mul {U : Set (ℂ × ℂ)} (h : IsHolomorphicCycle J U ν y v)
    (hU : IsOpen U) (hJ : IsNearlyStandard J K U) {f : ℂ × ℂ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (a b : ℂ × ℂ →L[ℝ] ℝ) :
    Integrable (fun t => f (y t) * (a (v t) * b (J (y t) (v t)) - a (J (y t) (v t)) * b (v t))) ν ∧
      |∫ t, f (y t) * (a (v t) * b (J (y t) (v t)) - a (J (y t) (v t)) * b (v t)) ∂ν| ≤
        9 / 4 * (‖a‖ * ‖b‖) * M * ∫ t, ‖v t‖ ^ 2 ∂ν := by
  have h₁ (x : ℂ × ℂ) (hx : x ∈ U) (v : ℂ × ℂ) : ‖f x * (a v * b (J x v) - a (J x v) * b v)‖ ≤
      9 / 4 * (‖a‖ * ‖b‖) * M * ‖v‖ ^ 2 := by
    rw [norm_mul]
    refine (mul_le_mul (hM x) (hJ.abs_sub_le hx a b v) (abs_nonneg _)
      ((abs_nonneg _).trans (hM x))).trans_eq (by ring)
  refine ⟨h.integrable_of_norm_le hU hJ.continuousOn
    (F := fun x v w => f x * (a v * b w - a w * b v)) (by fun_prop) h₁, ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (h.integrable.const_mul _) (h.ae_mem.mono fun t ht => h₁ _ ht _)

/-- The components with a vertical factor are small. -/
theorem IsBoxCurve.abs_integral_vertical_le (h : IsBoxCurve J K (ball 0 2) S ν y v c)
    (hJ : IsNearlyStandard J K (ball 0 2)) {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 1) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hδ₀ : 0 ≤ δ) (hδ : ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S → ‖p.2‖ ≤ δ)
    (a : ℂ × ℂ →L[ℝ] ℝ) (b : ℂ →L[ℝ] ℝ) : |∫ t, f (y t) * (a (v t) * b (J (y t) (v t)).2 -
      a (J (y t) (v t)) * b (v t).2) ∂ν| ≤ 9 / 4 * (M * ‖a‖) * (‖b‖ * δ) * K := by
  have hy := h.toIsHolomorphicCycle
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let F : ℂ × ℂ → ℝ := fun x => f x * b x.2
  have hF : ContDiff ℝ ∞ F := hf.mul (b.contDiff.comp contDiff_snd)
  have hd (x u : ℂ × ℂ) : fderiv ℝ F x u = fderiv ℝ f x u * b x.2 + f x * b u.2 := by
    have h₁ : fderiv ℝ F x = _ := ((hf.differentiable (by simp) x).hasFDerivAt.mul
      (b.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt).fderiv
    rw [h₁]
    simp
    ring
  have h₁ := hy.integral_linear isOpen_ball hF hc.mul_right
    ((tsupport_mul_subset_left).trans (hs.trans (ball_subset_ball one_le_two))) a
  have h₂ := hy.integrable_linear isOpen_ball hJ (hF.of_le (by simp)) hc.mul_right a
  have hf' := hf.continuous_fderiv (by simp)
  have hb {x : ℂ × ℂ} (hx : x ∈ ball 0 2) (v : ℂ × ℂ) :
      |fderiv ℝ f x v * a (J x v) - fderiv ℝ f x (J x v) * a v| ≤ 9 / 4 * (M * ‖a‖) * ‖v‖ ^ 2 := by
    refine (hJ.abs_sub_le hx _ _ v).trans ?_
    gcongr
    exact hM x
  have h₃ := hy.integrable_of_norm_le isOpen_ball hJ.continuousOn (F := fun x v w =>
    b x.2 * (fderiv ℝ f x v * a w - fderiv ℝ f x w * a v)) (by fun_prop)
    (C := ‖b‖ * 2 * (9 / 4 * (M * ‖a‖))) fun x hx v => by
      rw [norm_mul, mul_assoc (‖b‖ * 2)]
      refine mul_le_mul ((b.le_opNorm _).trans ?_) (hb hx v) (norm_nonneg _) (by positivity)
      have := (norm_snd_le x).trans (mem_ball_zero_iff.1 hx).le
      gcongr
  have h₄ := integral_sub' h₃ h₂
  rw [h₁, sub_zero] at h₄
  have e : ((fun t => b (y t).2 * (fderiv ℝ f (y t) (v t) * a (J (y t) (v t)) -
      fderiv ℝ f (y t) (J (y t) (v t)) * a (v t))) - fun t => fderiv ℝ F (y t) (v t) *
        a (J (y t) (v t)) - fderiv ℝ F (y t) (J (y t) (v t)) * a (v t)) = fun t => f (y t) *
      (a (v t) * b (J (y t) (v t)).2 - a (J (y t) (v t)) * b (v t).2) := by
    funext t
    simp only [Pi.sub_apply, hd]
    ring
  rw [e] at h₄
  rw [h₄]
  have h₅ : 0 ≤ 9 / 4 * (M * ‖a‖) * (‖b‖ * δ) := by positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hy.integrable.const_mul (9 / 4 * (M * ‖a‖) * (‖b‖ * δ)))
    ?_).trans ?_
  · filter_upwards [hy.ae_mem, h.ae_mem_support] with t ht htS
    by_cases hx : y t ∈ tsupport f
    · have i₁ := hδ _ (ball_subset_closedBall (ball_subset_ball (by norm_num) (hs hx))) htS
      rw [norm_mul]
      calc _ ≤ ‖b‖ * δ * (9 / 4 * (M * ‖a‖) * ‖v t‖ ^ 2) :=
            mul_le_mul ((b.le_opNorm _).trans (by gcongr)) (hb ht _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · have i₁ : fderiv ℝ f (y t) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hx (tsupport_fderiv_subset ℝ h')
      simp only [i₁, zero_apply, zero_mul, sub_zero, mul_zero, norm_zero]
      positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.integral_le h₅

/-- The integrals over the discs across the plane. -/
theorem IsBoxCurve.integral_disc_eq (h : IsBoxCurve J K (ball 0 2) S ν y v c)
    (hJ : IsNearlyStandard J K (ball 0 2))
    (hS : ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S → ‖p.2‖ < 1 / 2) (hε : ε ≤ 1 / 4)
    (hρ : ContDiff ℝ ∞ ρ) (h₀ : ∀ x, 0 ≤ ρ x) (hs : tsupport ρ ⊆ ball 0 ε) (h₁ : ∫ x, ρ x = 1)
    {x : ℂ} (hx : ‖x‖ < 5 / 4) : ∫ z in ball 0 1, ∫ t, ρ ((x, z) - y t) *
      fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν = c fun z => (0, z) := by
  have hy := h.toIsHolomorphicCycle
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  have hG (p : ℂ × ℂ) := (hy.spread_apply isOpen_ball hJ hρ.continuous hc p (0, 1) (0, I)).2
  have hG' : Continuous fun p : ℂ × ℂ => ∫ t, ρ (p - y t) *
      fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν := by
    simp_rw [← hG]
    exact (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp
      (hy.contDiff_spread isOpen_ball hJ hρ hc).continuous
  have hd (x : ℂ) (hx : ‖x‖ < 5 / 4) : ∫ z in ball 0 1, ∫ t, ρ ((x, z) - y t) *
      fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν = c fun z => (x, z) := by
    have hD : ContDiff ℝ ∞ fun z : ℂ => (x, z) := contDiff_const.prodMk contDiff_id
    have hn (z : ℂ) (hz : ‖z‖ = 1) (q : ℂ × ℂ) (hq : q ∈ S) : ε ≤ dist (x, z) q := by
      by_contra! hlt
      rw [dist_comm, dist_eq_norm] at hlt
      have h₂ := (norm_fst_le (q - (x, z))).trans_lt hlt
      have h₃ := (norm_snd_le (q - (x, z))).trans_lt hlt
      have h₄ : ‖q.1‖ ≤ ‖q.1 - x‖ + ‖x‖ := by simpa using norm_add_le (q.1 - x) x
      have h₅ : ‖q.2‖ ≤ ‖q.2 - z‖ + ‖z‖ := by simpa using norm_add_le (q.2 - z) z
      have h₆ : ‖z‖ ≤ ‖q.2 - z‖ + ‖q.2‖ := by
        simpa [norm_sub_rev] using norm_add_le (z - q.2) q.2
      simp only [Prod.fst_sub, Prod.snd_sub] at h₂ h₃
      have h₇ := hS q (mem_closedBall_zero_iff.2 (max_le (by linarith) (by linarith))) hq
      linarith
    have h₂ (z : ℂ) : HasFDerivAt (fun z : ℂ => (x, z)) (.inr ℝ ℂ ℂ) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
    have h₃ (z : ℂ) (hz : ‖z‖ ≤ 1) : ball (x, z) ε ⊆ ball 0 2 :=
      ball_subset_ball' (by
        rw [dist_zero_right]
        have : ‖(x, z)‖ ≤ 5 / 4 := max_le hx.le (by linarith)
        linarith)
    have h₄ := h.hasDiscIntegral (fun z => (x, z)) hD
      (fun z hz => mem_ball_zero_iff.2 (max_lt (by linarith)
        ((mem_closedBall_zero_iff.1 hz).trans_lt one_lt_two)))
      (fun z hz hzS => by
        have := hS (x, z) (mem_closedBall_zero_iff.2
          (max_le (by linarith) (hz.trans_le (by norm_num)))) hzS
        simp [hz] at this
        linarith) ρ ε hρ h₀ hs h₁ h₃ fun z hz q hq => hn z hz q hq.2
    simpa [(h₂ _).fderiv] using h₄
  have h₅ : ball (0 : ℂ) 1 =ᵐ[volume] closedBall 0 1 := by
    rw [← interior_closedBall _ one_ne_zero]
    exact interior_ae_eq_of_null_frontier ((convex_closedBall _ _).addHaar_frontier _)
  rw [← hd 0 (by simp)]
  refine (convex_ball _ _).isPreconnected.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range (S := ball (0 : ℂ) (5 / 4))
    (f := fun x => ∫ z in ball 0 1, ∫ t, ρ ((x, z) - y t) *
      fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν) ?_ (fun x hx => ?_) ?_ ?_
  · simp_rw [setIntegral_congr_set h₅]
    exact (continuous_parametric_integral_of_continuous
      (f := fun x z => ∫ t, ρ ((x, z) - y t) * fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν)
      hG' (isCompact_closedBall 0 1)).continuousOn
  · exact ⟨_, (hd x (mem_ball_zero_iff.1 hx)).symm⟩
  · exact mem_ball_zero_iff.2 hx
  · simp

/-- The component along the plane. -/
theorem IsBoxCurve.abs_integral_horizontal_sub_le (h : IsBoxCurve J K (ball 0 2) S ν y v c)
    (hJ : IsNearlyStandard J K (ball 0 2)) (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hδ : ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S → ‖p.2‖ < δ) (hδ' : δ ≤ 1 / 2)
    {f : ℂ × ℂ → ℝ} (hf : Continuous f) (hs : tsupport f ⊆ ball 0 1) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : ∀ (x : ℂ) (q : ℂ × ℂ), ‖x - q.1‖ < ε → ‖q.2‖ < δ → |f (x, 0) - f q| ≤ η) :
    |∫ t, f (y t) * fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) ∂ν -
      c (fun z => (0, z)) * ∫ x, f (x, 0)| ≤ η * (9 / 4) * K := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hy := h.toIsHolomorphicCycle
  obtain ⟨C, -, h₁⟩ := exists_density
  obtain ⟨ρ, hρ, hρ₀, hρs, hρ₁, -⟩ := h₁ ε hε
  have hρc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hρs.trans ball_subset_closedBall)
  have hfc : HasCompactSupport f := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport f) (hs.trans ball_subset_closedBall)
  set q : Ω → ℝ := fun t => fourDet (0, 1) (0, I) (v t) (J (y t) (v t)) with hq
  have hqi : Integrable q ν := by
    have := (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).integrable_comp
      (hy.integrable_planeForm isOpen_ball hJ)
    simpa [planeForm_apply] using this
  have hqn : ∀ᵐ t ∂ν, |q t| ≤ 9 / 4 * ‖v t‖ ^ 2 := by
    filter_upwards [hy.ae_mem] with t ht
    simp only [hq, fourDet_vertical]
    refine (hJ.abs_sub_le ht _ _ _).trans ?_
    have h₁ (l : ℂ →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) : ‖l.comp (.fst ℝ ℂ ℂ)‖ ≤ 1 :=
      (l.opNorm_comp_le _).trans
        (mul_le_one₀ hl (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    gcongr
    exact mul_le_of_le_one_right (by norm_num) (mul_le_one₀ (h₁ _ reCLM_norm.le) (norm_nonneg _)
      (h₁ _ imCLM_norm.le))
  -- the function on the cylinder
  have h0 (x : ℂ) (hx : 1 ≤ ‖x‖) (z : ℂ) : f (x, z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    (hx.trans (norm_fst_le (x, z))).not_gt (mem_ball_zero_iff.1 (hs h))
  set g : ℂ × ℂ → ℝ := fun p => f (p.1, 0) * (ball (0 : ℂ) 1).indicator (fun _ => 1) p.2 with hg
  have hgi : Integrable g := by
    have h₁ : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) :=
      integrableOn_const measure_ball_lt_top.ne
    have h₂ : Integrable fun x : ℂ => f (x, 0) := Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.intro (isCompact_closedBall 0 1) fun x hx =>
        h0 x (le_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)) 0)
    exact h₂.mul_prod (h₁.integrable_indicator measurableSet_ball)
  obtain ⟨h₂, h₂', h₂''⟩ := integral_mul_integral_translate hgi hρ.continuous hρc
    hy.aemeasurable_point.aestronglyMeasurable hqi
  have h₃ : ∫ x, g x * ∫ t, ρ (x - y t) * q t ∂ν = c (fun z => (0, z)) * ∫ x, f (x, 0) := by
    rw [Measure.volume_eq_prod, integral_prod _ h₂, ← integral_const_mul]
    congr 1 with x
    by_cases hx : ‖x‖ < 5 / 4
    · rw [← h.integral_disc_eq hJ (fun p hp hpS => (hδ p hp hpS).trans_le hδ') hε' hρ hρ₀ hρs hρ₁
        hx, ← integral_indicator measurableSet_ball, ← integral_mul_const]
      congr 1 with z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hg, hz, hq, mul_comm]
    · simp [hg, h0 x (by linarith)]
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨R, hR⟩ := hρ.continuous.bounded_above_of_compact_support hρc
  have h₄ : ∀ᵐ t ∂ν, |f (y t) - ∫ x, g x * ρ (x - y t)| ≤ η := by
    filter_upwards [h.ae_mem_support] with t ht
    have i₁ : Integrable fun x => ρ (x - y t) :=
      (hρ.continuous.integrable_of_hasCompactSupport hρc).comp_sub_right (y t)
    have i₂ : ∫ x, ρ (x - y t) = 1 := by rw [integral_sub_right_eq_self, hρ₁]
    have i₃ : f (y t) = ∫ x, f (y t) * ρ (x - y t) := by rw [integral_const_mul, i₂, mul_one]
    have i₄ : Integrable fun x => g x * ρ (x - y t) := hgi.mul_bdd
      (hρ.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun x => hR _)
    rw [i₃, ← integral_sub (i₁.const_mul _) i₄, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i₁.const_mul η) (.of_forall fun x => ?_)).trans_eq ?_
    · rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hρ₀ _)]
      by_cases hx : x - y t ∈ tsupport ρ
      · refine mul_le_mul_of_nonneg_right ?_ (hρ₀ _)
        have i₅ := mem_ball_zero_iff.1 (hρs hx)
        have i₆ := (norm_fst_le (x - y t)).trans_lt i₅
        have i₇ := (norm_snd_le (x - y t)).trans_lt i₅
        rw [Prod.fst_sub] at i₆
        rw [Prod.snd_sub] at i₇
        by_cases hyt : y t ∈ closedBall 0 (3 / 2)
        · have i₈ := hδ _ hyt ht
          have i₉ : ‖x.2‖ ≤ ‖x.2 - (y t).2‖ + ‖(y t).2‖ := by
            simpa using norm_add_le (x.2 - (y t).2) (y t).2
          simp only [hg]
          rw [indicator_of_mem (mem_ball_zero_iff.2 (by linarith)), mul_one, norm_sub_rev]
          exact hη _ _ i₆ i₈
        · have i₈ : f (y t) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
            hyt (ball_subset_closedBall (ball_subset_ball (by norm_num) (hs h')))
          have i₉ : g x = 0 := by
            by_contra hgx
            have i₁₀ : ‖x.1‖ < 1 := not_le.1 fun h' => left_ne_zero_of_mul hgx (h0 _ h' 0)
            have i₁₁ : ‖x.2‖ < 1 :=
              mem_ball_zero_iff.1 (mem_of_indicator_ne_zero (right_ne_zero_of_mul hgx))
            have i₁₂ (a b : ℂ) : ‖b‖ ≤ ‖a - b‖ + ‖a‖ := by
              simpa [norm_sub_rev] using norm_add_le (b - a) a
            exact hyt (mem_closedBall_zero_iff.2 (max_le (by linarith [i₁₂ x.1 (y t).1])
              (by linarith [i₁₂ x.2 (y t).2])))
          simpa [i₈, i₉]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [integral_const_mul, i₂, mul_one]
  have h₅ : Integrable (fun t => f (y t) * q t) ν := hqi.bdd_mul
    (hf.comp_aestronglyMeasurable hy.aemeasurable_point.aestronglyMeasurable)
    (.of_forall fun t => hM _)
  rw [← h₃, h₂'', ← integral_sub h₅ h₂', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hy.integrable.const_mul (η * (9 / 4))) ?_).trans ?_
  · filter_upwards [h₄, hqn] with t h₄ hqn
    rw [← sub_mul, norm_mul, mul_assoc]
    exact mul_le_mul h₄ hqn (norm_nonneg _) hη₀
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.integral_le (by positivity)

section Sequence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {S : ℕ → Set (ℂ × ℂ)} {ν : ∀ n, Measure (Ω n)} {y v : ∀ n, Ω n → ℂ × ℂ}
  {c : ℕ → (ℂ → ℂ × ℂ) → ℤ} {k : ℤ} {f : ℂ × ℂ → ℝ}

/-- The components with a vertical factor tend to zero. -/
theorem tendsto_integral_vertical (hJ : ∀ n, IsNearlyStandard (J n) K (ball 0 2))
    (h : ∀ n, IsBoxCurve (J n) K (ball 0 2) (S n) (ν n) (y n) (v n) (c n))
    (hS : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S n → ‖p.2‖ < δ)
    (hf : Continuous f) (hs : tsupport f ⊆ ball 0 1) (a : ℂ × ℂ →L[ℝ] ℝ) (b : ℂ →L[ℝ] ℝ) :
    Tendsto (fun n => ∫ t, f (y n t) * (a (v n t) * b (J n (y n t) (v n t)).2 -
      a (J n (y n t) (v n t)) * b (v n t).2) ∂ν n) atTop (𝓝 0) := by
  refine tendsto_of_forall_abs_sub_le (C := 9 / 4 * (‖a‖ * ‖b‖) * K * 2) fun η hη => ?_
  obtain ⟨g, hg, hgf, hgs⟩ := hf.exists_contDiff_approx ⊤ continuous_const fun _ => hη
  have hgs' : tsupport g ⊆ ball 0 1 := (closure_mono hgs).trans hs
  have hgc : HasCompactSupport g := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport g) (hgs'.trans ball_subset_closedBall)
  have hfc : HasCompactSupport f := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport f) (hs.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support (hgc.fderiv ℝ)
  obtain ⟨R, hR⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  filter_upwards [hS (η / (M + 1)) (by positivity)] with n hn
  have hy := (h n).toIsHolomorphicCycle
  have h₁ := (h n).abs_integral_vertical_le (hJ n) hg hgc hgs' hM (by positivity)
    (fun p hp hpS => (hn p hp hpS).le) a b
  have h₂ := hy.integrable_mul isOpen_ball (hJ n) (hf.sub hg.continuous)
    (fun x => (hgf x).le.trans' (by rw [dist_comm]; exact le_rfl)) a (b.comp (.snd ℝ ℂ ℂ))
  have h₃ := hy.integrable_mul isOpen_ball (hJ n) hg.continuous hR a (b.comp (.snd ℝ ℂ ℂ))
  have h₄ := integral_add h₂.1 h₃.1
  simp only [← add_mul, Pi.sub_apply, sub_add_cancel] at h₄
  have hb : ‖b.comp (.snd ℝ ℂ ℂ)‖ ≤ ‖b‖ := (b.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
  have hK : 0 ≤ K := (integral_nonneg fun t => sq_nonneg _).trans (h n).integral_le
  rw [sub_zero]
  refine (congr_arg abs h₄).trans_le ((abs_add_le _ _).trans ?_)
  have h₅ : M * (η / (M + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ 9 / 4 * (‖a‖ * ‖b‖) * η * K + 9 / 4 * (M * ‖a‖) * (‖b‖ * (η / (M + 1))) * K :=
        add_le_add (h₂.2.trans (by gcongr; exact (h n).integral_le)) h₁
    _ = 9 / 4 * (‖a‖ * ‖b‖) * K * (η + M * (η / (M + 1))) := by ring
    _ ≤ 9 / 4 * (‖a‖ * ‖b‖) * K * (η + η) := by gcongr
    _ = _ := by ring

/-- The component along the plane tends to a multiple of the integral over the plane. -/
theorem tendsto_integral_horizontal (hJ : ∀ n, IsNearlyStandard (J n) K (ball 0 2))
    (h : ∀ n, IsBoxCurve (J n) K (ball 0 2) (S n) (ν n) (y n) (v n) (c n))
    (hS : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S n → ‖p.2‖ < δ)
    (hc : ∀ᶠ n in atTop, c n (fun z => (0, z)) = k) (hf : Continuous f)
    (hs : tsupport f ⊆ ball 0 1) :
    Tendsto (fun n => ∫ t, f (y n t) * fourDet (0, 1) (0, I) (v n t) (J n (y n t) (v n t)) ∂ν n)
      atTop (𝓝 (k * ∫ x, f (x, 0))) := by
  refine tendsto_of_forall_abs_sub_le (C := 9 / 4 * K) fun η hη => ?_
  have hfc : HasCompactSupport f := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport f) (hs.trans ball_subset_closedBall)
  obtain ⟨ε, hε, hfε⟩ :=
    Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) η hη
  filter_upwards [hc, hS (min ε (1 / 2)) (by positivity)] with n hc hn
  have := (h n).abs_integral_horizontal_sub_le (hJ n) (ε := min ε (1 / 4)) (by positivity)
    (min_le_right _ _) hn (min_le_right _ _) hf hs hη.le fun x q hx hq => (hfε ?_).le
  · rw [hc] at this
    exact this.trans_eq (by ring)
  · rw [dist_eq_norm]
    refine max_lt (hx.trans_le (min_le_left _ _)) ?_
    simpa using hq.trans_le (min_le_left _ _)

/-- **Curves near a plane**: their integrals tend to a multiple of the integral over the plane. -/
theorem tendsto_integral_of_isBoxCurve (hJ : ∀ n, IsNearlyStandard (J n) K (ball 0 2))
    (h : ∀ n, IsBoxCurve (J n) K (ball 0 2) (S n) (ν n) (y n) (v n) (c n))
    (hS : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S n → ‖p.2‖ < δ)
    (hc : ∀ᶠ n in atTop, c n (fun z => (0, z)) = k) {β : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Continuous β) (hβ' : tsupport β ⊆ ball 0 1) :
    Tendsto (fun n => ∫ t, β (y n t) ![v n t, J n (y n t) (v n t)] ∂ν n) atTop
      (𝓝 (k * ∫ x, β (x, 0) ![(1, 0), (I, 0)])) := by
  have hf (a b : ℂ × ℂ) : Continuous fun x => β x ![a, b] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).continuous.comp hβ
  have hs (a b : ℂ × ℂ) : tsupport (fun x => β x ![a, b]) ⊆ ball 0 1 :=
    (closure_mono fun x (hx : β x ![a, b] ≠ 0) (hx' : β x = 0) => hx (by simp [hx'])).trans hβ'
  have hM (a b : ℂ × ℂ) : ∃ M, ∀ x, |β x ![a, b]| ≤ M :=
    (hf a b).bounded_above_of_compact_support ((isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_tsupport _) ((hs a b).trans ball_subset_closedBall))
  have hv (a b : ℂ × ℂ) := tendsto_integral_vertical hJ h hS (hf a b) (hs a b)
  have T := ((((tendsto_integral_horizontal hJ h hS hc (hf (1, 0) (I, 0)) (hs _ _)).add
    (hv (1, 0) (0, 1) (reCLM.comp (.fst ℝ ℂ ℂ)) reCLM)).add
    (hv (1, 0) (0, I) (reCLM.comp (.fst ℝ ℂ ℂ)) imCLM)).add
    (hv (I, 0) (0, 1) (imCLM.comp (.fst ℝ ℂ ℂ)) reCLM)).add
    (hv (I, 0) (0, I) (imCLM.comp (.fst ℝ ℂ ℂ)) imCLM) |>.add
    (hv (0, 1) (0, I) (reCLM.comp (.snd ℝ ℂ ℂ)) imCLM)
  simp only [add_zero] at T
  refine T.congr fun n => ?_
  have hy := (h n).toIsHolomorphicCycle
  have hi (a b : ℂ × ℂ) (l m : ℂ × ℂ →L[ℝ] ℝ) : Integrable (fun t => β (y n t) ![a, b] *
      (l (v n t) * m (J n (y n t) (v n t)) - l (J n (y n t) (v n t)) * m (v n t))) (ν n) := by
    obtain ⟨M, hM⟩ := hM a b
    exact (hy.integrable_mul isOpen_ball (hJ n) (hf a b) hM l m).1
  have i₀ : Integrable (fun t => β (y n t) ![(1, 0), (I, 0)] *
      fourDet (0, 1) (0, I) (v n t) (J n (y n t) (v n t))) (ν n) := by
    simp only [fourDet_vertical]
    exact hi _ _ _ _
  have i₁ := hi (1, 0) (0, 1) (reCLM.comp (.fst ℝ ℂ ℂ)) (reCLM.comp (.snd ℝ ℂ ℂ))
  have i₂ := hi (1, 0) (0, I) (reCLM.comp (.fst ℝ ℂ ℂ)) (imCLM.comp (.snd ℝ ℂ ℂ))
  have i₃ := hi (I, 0) (0, 1) (imCLM.comp (.fst ℝ ℂ ℂ)) (reCLM.comp (.snd ℝ ℂ ℂ))
  have i₄ := hi (I, 0) (0, I) (imCLM.comp (.fst ℝ ℂ ℂ)) (imCLM.comp (.snd ℝ ℂ ℂ))
  have i₅ := hi (0, 1) (0, I) (reCLM.comp (.snd ℝ ℂ ℂ)) (imCLM.comp (.snd ℝ ℂ ℂ))
  have e := integral_add ((((i₀.fun_add i₁).fun_add i₂).fun_add i₃).fun_add i₄) i₅
  rw [integral_add (((i₀.fun_add i₁).fun_add i₂).fun_add i₃) i₄,
    integral_add ((i₀.fun_add i₁).fun_add i₂) i₃, integral_add (i₀.fun_add i₁) i₂,
    integral_add i₀ i₁] at e
  refine e.symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  exact (twoForm_eq _ _ _).symm

end Sequence

end EmbeddedContact
