/-
Real power series on a half disc.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.Analysis.EdgeFamily
import Canon.Lemmas.BareCurves.Node.Series
import Canon.Lemmas.BareCurves.Nodes
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Power series on a half disc

A function on a half disc that is holomorphic inside and real on the real line is the sum of a power
series with real coefficients.  By Cauchy's formula the coefficients are integrals over half of a
circle, so they depend smoothly on parameters if the function does.

## Main definition

* `BareCurves.Series.coefficient`: the coefficients as integrals.

## Main results

* `BareCurves.Series.exists_contDiffOn_inner`: power series with parameters.
* `BareCurves.Series.contDiffOn_inner_outer`: the values of a series are smooth functions of the
  series and the point.
-/

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace BareCurves.Series

theorem outer_eq_mul_inner (a : Series) (s : ℂ) : a.outer s = (2 * s)⁻¹ * a.inner (2 * s)⁻¹ := by
  rw [outer, inner, ← tsum_mul_left]
  exact tsum_congr fun i => by rw [pow_succ', mul_smul_comm]

theorem differentiableOn_inner (a : Series) : DifferentiableOn ℂ a.inner (ball 0 1) :=
  Complex.differentiableOn_tsum_of_summable_norm a.hasSum_norm.summable
    (fun i => by fun_prop) isOpen_ball fun i s hs => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one (mem_ball_zero_iff.1 hs).le i)

theorem mapsTo_inv_two_mul :
    MapsTo (fun s : ℂ => (2 * s)⁻¹) (closedBall 0 (1 / 2))ᶜ (ball 0 1) := fun s hs => by
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hs
  rw [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_two]
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- The values of a power series are smooth functions of the series and the point. -/
theorem contDiffOn_inner :
    ContDiffOn ℝ ∞ (fun q : Series × ℂ => q.1.inner q.2) (univ ×ˢ ball 0 1) := by
  let e (i : ℕ) : Series →L[ℝ] ℂ := Complex.ofRealCLM.comp (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i)
  have he (s : ℂ) (i : ℕ) : ‖s ^ i • e i‖ ≤ ‖s‖ ^ i := by
    rw [norm_smul, norm_pow]
    refine mul_le_of_le_one_right (by positivity)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_)
    rw [one_mul]
    exact (Complex.norm_real _).trans_le (lp.norm_apply_le_norm one_ne_zero a i)
  let Φ (s : ℂ) : Series →L[ℝ] ℂ := ∑' i, s ^ i • e i
  have hΦ : DifferentiableOn ℂ Φ (ball 0 1) := fun s hs => by
    obtain ⟨r, hsr, hr⟩ := exists_between (mem_ball_zero_iff.1 hs)
    have h1 : DifferentiableOn ℂ Φ (ball 0 r) :=
      Complex.differentiableOn_tsum_of_summable_norm
        (summable_geometric_of_lt_one ((norm_nonneg s).trans hsr.le) hr)
        (fun i => ((differentiable_pow i).smul_const (e i)).differentiableOn) isOpen_ball
        fun i w hw => (he w i).trans
          (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le i)
    exact (h1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hsr))).differentiableWithinAt
  have h2 : ContDiffOn ℝ ∞ Φ (ball 0 1) := (hΦ.contDiffOn isOpen_ball).restrict_scalars ℝ
  refine ((h2.comp contDiffOn_snd fun q hq => hq.2).clm_apply contDiffOn_fst).congr fun q hq => ?_
  have h3 : Summable fun i => q.2 ^ i • e i := .of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) (mem_ball_zero_iff.1 hq.2)) (he q.2)
  refine Eq.trans (tsum_congr fun i => ?_)
    (h3.hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ q.1)).tsum_eq
  exact Complex.real_smul.trans (mul_comm _ _)

/-- **The values of a series** are smooth functions of the series and the point, and holomorphic
functions of the point. -/
theorem contDiffOn_inner_outer :
    ContDiffOn ℝ ∞ (fun q : Series × ℂ => q.1.inner q.2) (univ ×ˢ ball 0 1) ∧
    ContDiffOn ℝ ∞ (fun q : Series × ℂ => q.1.outer q.2) (univ ×ˢ (closedBall 0 (1 / 2))ᶜ) ∧
    ∀ a : Series, DifferentiableOn ℂ a.inner (ball 0 1) ∧
      DifferentiableOn ℂ a.outer (closedBall 0 (1 / 2))ᶜ := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => (2 * s)⁻¹) (closedBall 0 (1 / 2))ᶜ := fun s hs => by
    have h2 : s ≠ 0 := by
      rintro rfl
      simp at hs
    exact (DifferentiableAt.inv (by fun_prop) (by simpa using h2)).differentiableWithinAt
  have h2 := (h1.contDiffOn isClosed_closedBall.isOpen_compl (n := ∞)).restrict_scalars ℝ
  refine ⟨contDiffOn_inner, ?_, fun a => ⟨a.differentiableOn_inner, ?_⟩⟩
  · have h3 : ContDiffOn ℝ ∞ (fun q : Series × ℂ => (2 * q.2)⁻¹)
      (univ ×ˢ (closedBall 0 (1 / 2))ᶜ) := h2.comp contDiffOn_snd fun q hq => hq.2
    refine (h3.mul (contDiffOn_inner.comp (contDiffOn_fst.prodMk h3) fun q hq =>
      ⟨mem_univ _, mapsTo_inv_two_mul hq.2⟩)).congr fun q _ => outer_eq_mul_inner _ _
  · exact (h1.mul (a.differentiableOn_inner.comp h1 mapsTo_inv_two_mul)).congr fun s _ =>
      outer_eq_mul_inner _ _

/-- The point of the upper half of the circle of radius `ρ` over a point of the unit circle. -/
def foldPoint (ρ : ℝ) (z : Circle) : ℂ := ρ * ((z : ℂ).re + |(z : ℂ).im| * Complex.I)

theorem continuous_foldPoint (ρ : ℝ) : Continuous (foldPoint ρ) := by
  unfold foldPoint
  fun_prop

theorem norm_foldPoint {ρ : ℝ} (hρ : 0 ≤ ρ) (z : Circle) : ‖foldPoint ρ z‖ = ρ := by
  have h1 : ‖((z : ℂ).re + |(z : ℂ).im| * Complex.I : ℂ)‖ = ‖(z : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
  rw [foldPoint, norm_mul, h1, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

theorem foldPoint_mem {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R) (z : Circle) :
    foldPoint ρ z ∈ halfDisc R := by
  refine ⟨?_, (norm_foldPoint hρ z).trans_lt hR⟩
  simp [foldPoint]
  positivity

theorem continuous_coefficient {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (g : C(Circle, ℂ)) :
    Continuous fun θ : ℝ => (g (Circle.exp θ) * (foldPoint ρ (Circle.exp θ))⁻¹ ^ n).re := by
  have h1 : Continuous fun θ : ℝ => (foldPoint ρ (Circle.exp θ))⁻¹ :=
    ((continuous_foldPoint ρ).comp (by fun_prop)).inv₀ fun θ =>
      norm_pos_iff.1 (by rwa [comp_apply, norm_foldPoint hρ.le])
  fun_prop

/-- The coefficients of a real power series from its values on the upper half of a circle. -/
def coefficient {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : C(Circle, ℂ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        (g (Circle.exp θ) * (foldPoint ρ (Circle.exp θ))⁻¹ ^ n).re
      map_add' := fun g g' => by
        rw [← mul_add, ← intervalIntegral.integral_add
          ((continuous_coefficient hρ n g).intervalIntegrable _ _)
          ((continuous_coefficient hρ n g').intervalIntegrable _ _)]
        simp only [ContinuousMap.add_apply, add_mul, Complex.add_re]
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_mul_assoc, Complex.smul_re, smul_eq_mul,
          intervalIntegral.integral_const_mul, RingHom.id_apply]
        ring }
    (ρ⁻¹ ^ n) fun g => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun θ => (g (Circle.exp θ) * (foldPoint ρ (Circle.exp θ))⁻¹ ^ n).re)
      (C := ‖g‖ * ρ⁻¹ ^ n) fun θ _ => by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_pow, norm_inv, norm_foldPoint hρ.le]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (by positivity)
    have h2 : 0 < 2 * π := by positivity
    rw [sub_zero, abs_of_pos h2] at h1
    refine (norm_mul_le _ _).trans ?_
    rw [norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2]
    linarith

/-- **The power series of a symmetric function** has real coefficients, given by the values on the
upper half of a circle. -/
theorem hasSum_coefficient {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hF' : ∀ z ∈ ball (0 : ℂ) R, F (conj z) = conj (F z))
    {g : C(Circle, ℂ)} (hg : ∀ z, g z = F (foldPoint ρ z)) {s : ℂ} (hs : ‖s‖ < ρ) :
    HasSum (fun n => coefficient hρ n g • s ^ n) (F s) := by
  have hc : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hR
  have hFc : ContinuousOn F (sphere 0 ρ) := hF.continuousOn.mono (sphere_subset_closedBall.trans hc)
  let c (n : ℕ) : ℂ := (2 * π : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    (circleMap 0 ρ θ)⁻¹ ^ n * F (circleMap 0 ρ θ)
  have h1 (w : ℂ) (hw : ‖w‖ < ρ) : HasSum (fun n => c n * w ^ n) (F w) := by
    have h2 := hasSum_two_pi_I_cauchyPowerSeries_integral (hFc.circleIntegrable hρ.le) hw
    rw [zero_add, (hF.mono hc).circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hw)] at h2
    have h3 := h2.mul_left (2 * π * Complex.I : ℂ)⁻¹
    rw [smul_eq_mul, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero] at h3
    refine h3.congr_fun fun n => ?_
    have h4 (θ : ℝ) : deriv (circleMap 0 ρ) θ • (w / (circleMap 0 ρ θ - 0)) ^ n •
        (circleMap 0 ρ θ - 0)⁻¹ • F (circleMap 0 ρ θ) =
          (Complex.I * w ^ n) * ((circleMap 0 ρ θ)⁻¹ ^ n * F (circleMap 0 ρ θ)) := by
      have h5 : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
      rw [deriv_circleMap, sub_zero, div_pow, inv_pow]
      simp only [smul_eq_mul]
      field_simp
    simp only [c, circleIntegral, h4, intervalIntegral.integral_const_mul]
    push_cast
    field_simp
  have h2 (n : ℕ) : (c n).re = coefficient hρ n g := by
    have h4 : IntervalIntegrable (fun θ => (circleMap 0 ρ θ)⁻¹ ^ n * F (circleMap 0 ρ θ)) volume 0
        (2 * π) :=
      ((((continuous_circleMap 0 ρ).inv₀ fun θ => circleMap_ne_center hρ.ne').pow n).mul
        (hFc.comp_continuous (continuous_circleMap 0 ρ)
          (circleMap_mem_sphere 0 hρ.le))).intervalIntegrable _ _
    rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h4]
    refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
    have h5 : foldPoint ρ (Circle.exp θ) = circleMap 0 ρ θ ∨
        foldPoint ρ (Circle.exp θ) = conj (circleMap 0 ρ θ) := by
      rcases le_total 0 (Circle.exp θ : ℂ).im with h | h
      · left
        rw [foldPoint, abs_of_nonneg h, Complex.re_add_im, circleMap_zero, Circle.coe_exp]
      · right
        rw [foldPoint, abs_of_nonpos h, circleMap_zero, ← Circle.coe_exp, map_mul,
          Complex.conj_ofReal]
        refine congrArg _ ?_
        generalize (Circle.exp θ : ℂ) = w
        exact Complex.ext (by simp) (by simp)
    rcases h5 with h5 | h5
    · simp only [hg, h5, Complex.reCLM_apply, mul_comm]
    · simp only [hg, h5, Complex.reCLM_apply]
      rw [hF' _ (hc (circleMap_mem_closedBall 0 hρ.le θ)), ← map_inv₀, ← map_pow, ← map_mul,
        Complex.conj_re, mul_comm]
  have h3 := (h1 s hs).add (Complex.hasSum_conj'.2 (h1 (conj s) (by rwa [Complex.norm_conj])))
  rw [hF' s (mem_ball_zero_iff.2 (hs.trans hR)), Complex.conj_conj] at h3
  have h4 := h3.mul_left (1 / 2 : ℂ)
  rw [show 1 / 2 * (F s + F s) = F s by ring] at h4
  refine h4.congr_fun fun n => ?_
  rw [← h2, Complex.real_smul, Complex.re_eq_add_conj, map_mul conj (c n), map_pow,
    Complex.conj_conj]
  ring

/-- The power series from the values on the upper half of a circle of radius more than one. -/
theorem exists_series {ρ : ℝ} (hρ : 1 < ρ) : ∃ T : C(Circle, ℂ) →L[ℝ] Series, ∀ g s, ‖s‖ ≤ 1 →
    HasSum (fun n => coefficient (zero_lt_one.trans hρ) n g • s ^ n) ((T g).inner s) := by
  have h1 : Summable fun n =>
      (coefficient (zero_lt_one.trans hρ) n).smulRight (monomial n) := by
    refine .of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)) fun n => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_monomial, mul_one]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ⟨∑' n, (coefficient (zero_lt_one.trans hρ) n).smulRight (monomial n), fun g s hs => ?_⟩
  have h2 := (h1.hasSum.mapL (ContinuousLinearMap.apply ℝ Series g)).mapL
    (sum (fun i => s ^ i) 1 (norm_pow_le_one hs))
  rw [inner_eq_sum hs]
  refine h2.congr_fun fun n => ?_
  simp [sum_monomial]

theorem halfDisc_eq (R : ℝ) : halfDisc R = {z | 0 ≤ z.im} ∩ ball 0 R := by
  ext z
  simp [halfDisc]

theorem interior_halfDisc (R : ℝ) : interior (halfDisc R) = {z | 0 < z.im} ∩ ball 0 R := by
  rw [halfDisc_eq, interior_inter, Complex.interior_setOfPred_le_im, isOpen_ball.interior_eq]

/-- **Real power series with parameters**: functions on a half disc that are holomorphic inside and
real on the real line have real power series, which depend smoothly on parameters if the functions
do. -/
theorem exists_contDiffOn_inner {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P}
    (hO : IsOpen O) {R : ℝ} (hR : 1 < R) {f : P → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 q.2) (O ×ˢ halfDisc R))
    (hh : ∀ e ∈ O, DifferentiableOn ℂ (f e) (interior (halfDisc R)))
    (hr : ∀ e ∈ O, ∀ s ∈ halfDisc R, s.im = 0 → (f e s).im = 0) :
    ∃ a : P → Series, ContDiffOn ℝ ∞ a O ∧
      ∀ e ∈ O, ∀ s ∈ halfDisc R, ‖s‖ ≤ 1 → (a e).inner s = f e s := by
  classical
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hR
  have hρ0 := zero_lt_one.trans hρ
  obtain ⟨T, hT⟩ := exists_series hρ
  have hc (e) (he : e ∈ O) : ContinuousOn (f e) (halfDisc R) :=
    hf.continuousOn.comp (f := fun s => (e, s)) (by fun_prop) fun s hs => ⟨he, hs⟩
  let G : P → C(Circle, ℂ) := fun e => if he : e ∈ O then ⟨fun z => f e (foldPoint ρ z),
    (hc e he).comp_continuous (continuous_foldPoint ρ) (foldPoint_mem hρ0.le hρR)⟩ else 0
  have hG : ∀ e ∈ O, ∀ z, G e z = f e (foldPoint ρ z) := fun e he z => by simp [G, he]
  have hH' : UniqueDiffOn ℝ (halfDisc R) := by
    rw [halfDisc_eq]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_) isOpen_ball
    rw [Complex.interior_setOfPred_le_im]
    exact ⟨Complex.I, by simp⟩
  refine ⟨T ∘ G, T.contDiff.comp_contDiffOn (.of_continuousMap_apply hO hH' (continuous_foldPoint ρ)
    (foldPoint_mem hρ0.le hρR) hf hG), fun e he s hs hs1 => ?_⟩
  obtain ⟨F, hF, hFf, hF'⟩ := RealLineReflection.exists_symmetric_extension (U := ball 0 R)
    isOpen_ball (fun z hz => by simpa using hz)
      ((hc e he).mono (halfDisc_eq R ▸ (inter_comm _ _).subset))
        (fun z hz hz' => (hh e he).differentiableAt
          (isOpen_interior.mem_nhds (interior_halfDisc R ▸ ⟨hz', hz⟩)))
            (fun z hz hz' => hr e he z ⟨hz'.ge, mem_ball_zero_iff.1 hz⟩ hz')
  have h1 : ∀ z ∈ halfDisc R, F z = f e z := fun z hz => hFf ⟨mem_ball_zero_iff.2 hz.2, hz.1⟩
  rw [← h1 s hs]
  exact (hT (G e) s hs1).unique (hasSum_coefficient hρ0 hρR hF hF' (fun z => (hG e he z).trans
    (h1 _ (foldPoint_mem hρ0.le hρR z)).symm) (hs1.trans_lt hρ))

end BareCurves.Series
