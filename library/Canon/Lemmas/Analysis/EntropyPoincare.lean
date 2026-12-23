/-
The Poincaré inequality tested against densities of finite entropy in the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Poincaré against densities of finite entropy

On a disc `B` of radius `R` a function differs from its value at `x`, in mean over `y`, by at most
`2 R²` times the integral of `|df| / |z - x|`.  Two such potentials multiply to a logarithm of the
distance, which a density `ψ` with finite entropy `∫ ψ log (1 + ψ)` integrates.  So the mean
oscillation of `f` against `ψ` is bounded by the Dirichlet norm of `f` times the square root of
the entropy of `ψ`; this is the Moser–Trudinger inequality in dual form.

## Main results

* `EntropyPoincare.lintegral_abs_sub_le`: the potential bound.
* `EntropyPoincare.lintegral_inv_mul_inv_le`: the product of two potentials.
* `EntropyPoincare.sq_lintegral_mul_oscillation_le`: the inequality.
-/

open MeasureTheory Set Metric
open scoped Real ENNReal

noncomputable section

namespace EntropyPoincare

/-- The unit vector of the direction `θ`. -/
private def dir (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

private theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

private theorem measurable_ray (x : ℂ) : Measurable fun p : ℝ × ℝ => x + p.1 • dir p.2 :=
  (by unfold dir; fun_prop : Continuous fun p : ℝ × ℝ => x + p.1 • dir p.2).measurable

/-- The integral in polar coordinates about a point. -/
private theorem lintegral_polar (x : ℂ) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F z = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (x + p.1 • dir p.2) := by
  rw [← lintegral_add_left_eq_self F x, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
  simp [dir, Complex.exp_mul_I, Complex.real_smul, mul_add]

variable {c x x' : ℂ} {R : ℝ} {f : ℂ → ℝ}

/-- The derivative on the disc, zero outside. -/
private def grad (c : ℂ) (R : ℝ) (f : ℂ → ℝ) : ℂ → ℝ≥0∞ :=
  (ball c R).indicator fun z => ‖fderiv ℝ f z‖ₑ

private theorem measurable_grad (c : ℂ) (R : ℝ) (f : ℂ → ℝ) : Measurable (grad c R f) :=
  ((measurable_fderiv ℝ f).enorm).indicator measurableSet_ball

/-- The variation along a ray inside the disc. -/
private theorem ofReal_abs_sub_le_ray (hf : ContDiffOn ℝ 1 f (ball c R)) (hx : x ∈ ball c R)
    {s θ : ℝ} (hs : 0 < s) (hy : x + s • dir θ ∈ ball c R) :
    ENNReal.ofReal |f (x + s • dir θ) - f x| ≤
      ∫⁻ r in Ioc (0 : ℝ) s, grad c R f (x + r • dir θ) := by
  have hmem : ∀ r ∈ Icc 0 s, x + r • dir θ ∈ ball c R := fun r hr => by
    have h := (convex_ball c R).add_smul_sub_mem hx hy (t := r / s)
      ⟨div_nonneg hr.1 hs.le, (div_le_one hs).2 hr.2⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ r hs.ne'] at h
  have hc : ContinuousOn (fun r : ℝ => fderiv ℝ f (x + r • dir θ) (dir θ)) (Icc 0 s) :=
    (((hf.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn.comp
      (by fun_prop) hmem).clm_apply continuousOn_const)
  have hd : ∀ r ∈ uIcc 0 s, HasDerivAt (fun r : ℝ => f (x + r • dir θ))
      (fderiv ℝ f (x + r • dir θ) (dir θ)) r := fun r hr => by
    rw [uIcc_of_le hs.le] at hr
    exact ((hf.contDiffAt (isOpen_ball.mem_nhds (hmem r hr))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const (dir θ)).const_add x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hs.le)
  rw [zero_smul, add_zero, intervalIntegral.integral_of_le hs.le] at h
  rw [← h, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono'
    measurableSet_Ioc fun r hr => ?_)
  rw [grad, indicator_of_mem (hmem r (Ioc_subset_Icc_self hr))]
  refine ((fderiv ℝ f _).le_opENorm (dir θ)).trans_eq ?_
  rw [← ofReal_norm (dir θ), norm_dir, ENNReal.ofReal_one, mul_one]

/-- **The potential bound.** -/
theorem lintegral_abs_sub_le (hf : ContDiffOn ℝ 1 f (ball c R)) (hx : x ∈ ball c R) :
    ∫⁻ y in ball c R, ENNReal.ofReal |f y - f x| ≤
      ENNReal.ofReal (2 * R ^ 2) * ∫⁻ z in ball c R, ‖fderiv ℝ f z‖ₑ * ‖z - x‖ₑ⁻¹ := by
  have hR : 0 < R := pos_of_mem_ball hx
  set G := grad c R f
  set H : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ), G (x + r • dir θ)
  have hm : Measurable fun p : ℝ × ℝ => G (x + p.1 • dir p.2) :=
    (measurable_grad c R f).comp (measurable_ray x)
  have hH : Measurable H := hm.lintegral_prod_left'
  rw [← lintegral_indicator measurableSet_ball, lintegral_polar x]
  calc ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 *
        (ball c R).indicator (fun y => ENNReal.ofReal |f y - f x|) (x + p.1 • dir p.2)
      ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          (Ioc 0 (2 * R)).indicator (fun s => ENNReal.ofReal s) p.1 * H p.2 := by
        refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        by_cases hy : x + p.1 • dir p.2 ∈ ball c R
        · have hs : p.1 ∈ Ioc 0 (2 * R) := by
            refine ⟨hp.1, ?_⟩
            have h1 := dist_triangle_right (x + p.1 • dir p.2) x c
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_dir, mul_one,
              Real.norm_of_nonneg (le_of_lt hp.1)] at h1
            linarith [mem_ball.1 hx, mem_ball.1 hy]
          rw [indicator_of_mem hy, indicator_of_mem hs]
          gcongr
          exact (ofReal_abs_sub_le_ray hf hx hp.1 hy).trans
            (lintegral_mono_set Ioc_subset_Ioi_self)
        · rw [indicator_of_notMem hy, mul_zero]
          exact zero_le
    _ = ENNReal.ofReal (2 * R ^ 2) * ∫⁻ θ in Ioo (-π) π, H θ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul
          ((ENNReal.measurable_ofReal.indicator measurableSet_Ioc).aemeasurable) hH.aemeasurable]
        congr 1
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 Ioc_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal,
          ← intervalIntegral.integral_of_le (by positivity)]
        · congr 1
          rw [intervalIntegral.integral_deriv_eq_sub' (f := fun s : ℝ => s ^ 2 / 2)]
          · ring
          · funext s; simp
          · intro s _; fun_prop
          · fun_prop
        · exact (continuous_id.integrableOn_Ioc)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.1.le
    _ = _ := by
        congr 1
        rw [← lintegral_indicator measurableSet_ball, lintegral_polar x, Measure.volume_eq_prod,
          ← Measure.prod_restrict, lintegral_prod_symm]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [indicator_mul_left, show (ball c R).indicator (fun z => ‖fderiv ℝ f z‖ₑ) = G from rfl,
            add_sub_cancel_left, enorm_smul, ← ofReal_norm (dir θ), norm_dir, ENNReal.ofReal_one,
            mul_one, Real.enorm_eq_ofReal (le_of_lt hr), mul_comm (G _), ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top, one_mul]
        · exact (((ENNReal.measurable_ofReal.comp measurable_fst).mul
            ((((measurable_fderiv ℝ f).enorm.mul (measurable_id.sub_const x).enorm.inv).indicator
              measurableSet_ball).comp (measurable_ray x)))).aemeasurable

/-- The potential of a radial kernel about `x`. -/
private theorem lintegral_radial {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Icc 0 ρ)) (hk0 : ∀ r ∈ Ioc 0 ρ, 0 ≤ k r) :
    ∫⁻ z in closedBall x ρ, ‖z - x‖ₑ⁻¹ * ENNReal.ofReal (k ‖z - x‖) =
      ENNReal.ofReal (2 * π * ∫ r in 0..ρ, k r) := by
  rw [← lintegral_indicator measurableSet_closedBall, lintegral_polar x]
  have heq : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (closedBall x ρ).indicator
      (fun z => ‖z - x‖ₑ⁻¹ * ENNReal.ofReal (k ‖z - x‖)) (x + p.1 • dir p.2))
      (fun p => (Ioc 0 ρ).indicator (fun r => ENNReal.ofReal (k r)) p.1 * 1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := fun p hp => by
    have hn : ‖x + p.1 • dir p.2 - x‖ = p.1 := by
      rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (le_of_lt hp.1)]
    by_cases h : p.1 ≤ ρ
    · dsimp only
      rw [indicator_of_mem (mem_closedBall_iff_norm.2 (hn.trans_le h)),
        indicator_of_mem (show p.1 ∈ Ioc 0 ρ from ⟨hp.1, h⟩), ← ofReal_norm, hn, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hp.1).ne' ENNReal.ofReal_ne_top]
      ring
    · dsimp only
      rw [indicator_of_notMem fun hm => h (hn.symm.trans_le (mem_closedBall_iff_norm.1 hm)),
        indicator_of_notMem fun hm => h hm.2, mul_zero, zero_mul]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul ?_ aemeasurable_const,
    setLIntegral_const, one_mul, Real.volume_Ioo, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
    ← ofReal_integral_eq_lintegral_ofReal ((hk.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hk0 r hr),
    ← intervalIntegral.integral_of_le hρ, ← ENNReal.ofReal_mul' (by linarith [Real.pi_pos])]
  · congr 1
    ring
  · exact ((aemeasurable_indicator_iff measurableSet_Ioc).2
      (((hk.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal.mono_measure
        (by rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self])))

/-- The half of the product of two potentials nearer to `x`. -/
private theorem lintegral_near_le (hR : 0 < R) (hxx' : x ≠ x') :
    ∫⁻ z in closedBall x (2 * R) ∩ {z | ‖z - x‖ ≤ ‖z - x'‖}, ‖z - x‖ₑ⁻¹ * ‖z - x'‖ₑ⁻¹ ≤
      ENNReal.ofReal (4 * π * Real.log (1 + 4 * R / ‖x - x'‖)) := by
  set d := ‖x - x'‖
  have hd : 0 < d := norm_sub_pos_iff.2 hxx'
  have hint : ∫ r in 0..(2 * R), 2 / (d / 2 + r) = 2 * Real.log (1 + 4 * R / d) := by
    have hne : ∀ r ∈ uIcc 0 (2 * R), d / 2 + r ≠ 0 := fun r hr => by
      rw [uIcc_of_le (by positivity)] at hr
      exact (by linarith [hr.1] : 0 < d / 2 + r).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => 2 * Real.log (d / 2 + r))]
    · rw [add_zero, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp
      ring
    · intro r hr
      exact ((((hasDerivAt_id r).const_add (d / 2)).log (hne r hr)).const_mul 2).congr_deriv
        (by simp; ring)
    · exact (continuousOn_const.div (by fun_prop) hne).intervalIntegrable
  calc ∫⁻ z in closedBall x (2 * R) ∩ {z | ‖z - x‖ ≤ ‖z - x'‖}, ‖z - x‖ₑ⁻¹ * ‖z - x'‖ₑ⁻¹
      ≤ ∫⁻ z in closedBall x (2 * R) ∩ {z | ‖z - x‖ ≤ ‖z - x'‖},
          ‖z - x‖ₑ⁻¹ * ENNReal.ofReal (2 / (d / 2 + ‖z - x‖)) := by
        refine setLIntegral_mono' (measurableSet_closedBall.inter
          (measurableSet_le (by fun_prop) (by fun_prop))) fun z hz => ?_
        have h1 : d ≤ ‖z - x‖ + ‖z - x'‖ := by
          rw [norm_sub_rev z x]
          exact norm_sub_le_norm_sub_add_norm_sub x z x'
        have h2 : ‖z - x‖ ≤ ‖z - x'‖ := hz.2
        have h3 : 0 < d / 2 + ‖z - x‖ := by positivity
        gcongr
        rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ofReal_norm,
          inv_div]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ∫⁻ z in closedBall x (2 * R), ‖z - x‖ₑ⁻¹ * ENNReal.ofReal (2 / (d / 2 + ‖z - x‖)) :=
        lintegral_mono_set inter_subset_left
    _ = _ := by
        rw [lintegral_radial (k := fun r => 2 / (d / 2 + r)) (by positivity)
          (continuousOn_const.div (by fun_prop) fun r hr => by
            exact (by linarith [hr.1] : 0 < d / 2 + r).ne')
          fun r hr => div_nonneg zero_le_two (by linarith [hr.1]), hint]
        congr 1
        ring

/-- **The product of two potentials.** -/
theorem lintegral_inv_mul_inv_le (hx : x ∈ ball c R) (hx' : x' ∈ ball c R) (hxx' : x ≠ x') :
    ∫⁻ z in ball c R, ‖z - x‖ₑ⁻¹ * ‖z - x'‖ₑ⁻¹ ≤
      ENNReal.ofReal (8 * π * Real.log (1 + 4 * R / ‖x - x'‖)) := by
  have hR : 0 < R := pos_of_mem_ball hx
  set A := closedBall x (2 * R) ∩ {z | ‖z - x‖ ≤ ‖z - x'‖}
  set A' := closedBall x' (2 * R) ∩ {z | ‖z - x'‖ ≤ ‖z - x‖}
  have hsub : ball c R ⊆ A ∪ A' := fun z hz => by
    have h1 := dist_triangle_right z x c
    have h2 := dist_triangle_right z x' c
    rw [mem_ball] at hz hx hx'
    rcases le_total ‖z - x‖ ‖z - x'‖ with h | h
    · exact .inl ⟨mem_closedBall.2 (by linarith), h⟩
    · exact .inr ⟨mem_closedBall.2 (by linarith), h⟩
  have hA := lintegral_near_le hR hxx'
  have hA' := lintegral_near_le hR hxx'.symm
  rw [norm_sub_rev x' x] at hA'
  simp only [mul_comm ‖_ - x'‖ₑ⁻¹] at hA'
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans
    ((add_le_add hA hA').trans_eq ?_)
  have hlog : 0 ≤ Real.log (1 + 4 * R / ‖x - x'‖) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The Fenchel inequality between `t ↦ t log (1 + t)` and the exponential. -/
private theorem mul_log_le {a u : ℝ} (ha : 0 ≤ a) (hu : 1 ≤ u) :
    a * Real.log u ≤ a * Real.log (1 + a) + u := by
  rcases le_total u (1 + a) with h | h
  · have := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h) ha
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (by linarith : 0 < 1 + a))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : a * (u / (1 + a) - 1) ≤ u := by
      rw [mul_sub, mul_one, mul_div_assoc']
      have : a * u / (1 + a) ≤ u := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]

/-- **The Poincaré inequality against a density of finite entropy**: the square of the oscillation
of `f` against `ψ` is at most the Dirichlet integral times the mass and the entropy of `ψ`. -/
theorem sq_lintegral_mul_oscillation_le (hR : 0 < R) (hf : ContDiffOn ℝ 1 f (ball c R)) {ψ : ℂ → ℝ}
    (hψm : Measurable ψ) (hψ : ∀ z, 0 ≤ ψ z) :
    (∫⁻ x in ball c R, ENNReal.ofReal (ψ x) * ∫⁻ y in ball c R, ENNReal.ofReal |f y - f x|) ^ 2 ≤
      ENNReal.ofReal (32 * π * R ^ 4) * (∫⁻ z in ball c R, ‖fderiv ℝ f z‖ₑ ^ 2) *
        ((∫⁻ x in ball c R, ENNReal.ofReal (ψ x)) *
          ((∫⁻ x in ball c R, ENNReal.ofReal (ψ x * Real.log (1 + ψ x))) +
            ENNReal.ofReal (17 * π * R ^ 2))) := by
  set μ := volume.restrict (ball c R)
  set k : ℂ → ℂ → ℝ≥0∞ := fun z x => ‖z - x‖ₑ⁻¹
  set P : ℂ → ℝ≥0∞ := fun z => ∫⁻ x, ENNReal.ofReal (ψ x) * k z x ∂μ with hP
  have hψ' : Measurable fun x => ENNReal.ofReal (ψ x) := hψm.ennreal_ofReal
  have hk : Measurable fun p : ℂ × ℂ => k p.1 p.2 := (measurable_fst.sub measurable_snd).enorm.inv
  have hPm : Measurable P := ((hψ'.comp measurable_snd).mul hk).lintegral_prod_right'
  have hg : Measurable fun z => ‖fderiv ℝ f z‖ₑ := (measurable_fderiv ℝ f).enorm
  -- Tonelli and Cauchy–Schwarz
  have h1 : (∫⁻ x, ENNReal.ofReal (ψ x) * (∫⁻ y, ENNReal.ofReal |f y - f x| ∂μ) ∂μ) ≤
      ENNReal.ofReal (2 * R ^ 2) * ∫⁻ z, ‖fderiv ℝ f z‖ₑ * P z ∂μ := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * R ^ 2) *
          ∫⁻ z, ‖fderiv ℝ f z‖ₑ * (ENNReal.ofReal (ψ x) * k z x) ∂μ ∂μ := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
          refine (mul_le_mul' le_rfl (lintegral_abs_sub_le hf hx)).trans_eq ?_
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (ψ x)), mul_assoc,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z => ?_
          ring
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
          · congr 1
            refine lintegral_congr fun z => ?_
            rw [hP, ← lintegral_const_mul' _ _ enorm_ne_top]
          · exact ((hg.comp measurable_snd).mul ((hψ'.comp measurable_fst).mul
              ((measurable_snd.sub measurable_fst).enorm.inv))).aemeasurable
  have h2 : (∫⁻ z, ‖fderiv ℝ f z‖ₑ * P z ∂μ) ^ 2 ≤
      (∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ 2 ∂μ) * ∫⁻ z, P z ^ 2 ∂μ := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hg.aemeasurable hPm.aemeasurable
    refine (pow_le_pow_left' h 2).trans_eq ?_
    simp only [ENNReal.rpow_two, mul_pow]
    congr 1 <;> rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] <;> norm_num
  -- the square of the potential
  have h3 : ∫⁻ z, P z ^ 2 ∂μ ≤ ENNReal.ofReal (8 * π) * ((∫⁻ x, ENNReal.ofReal (ψ x) ∂μ) *
      ((∫⁻ x, ENNReal.ofReal (ψ x * Real.log (1 + ψ x)) ∂μ) +
        ENNReal.ofReal (17 * π * R ^ 2))) := by
    have hsq : ∀ z, P z ^ 2 = ∫⁻ x', ∫⁻ x, ENNReal.ofReal (ψ x') * ENNReal.ofReal (ψ x) *
        (k z x * k z x') ∂μ ∂μ := fun z => by
      rw [sq, hP, ← lintegral_mul_const]
      · refine lintegral_congr fun x' => ?_
        rw [← lintegral_const_mul]
        · exact lintegral_congr fun x => by ring
        · exact hψ'.mul (measurable_const.sub measurable_id).enorm.inv
      · exact hψ'.mul (measurable_const.sub measurable_id).enorm.inv
    have hmem : ∀ᵐ x ∂μ, x ∈ ball c R := ae_restrict_mem measurableSet_ball
    have hswap : ∫⁻ z, P z ^ 2 ∂μ = ∫⁻ x', ∫⁻ x, ENNReal.ofReal (ψ x') * ENNReal.ofReal (ψ x) *
        ∫⁻ z, k z x * k z x' ∂μ ∂μ ∂μ := by
      simp only [hsq]
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun x' => ?_
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
        · exact ((measurable_const.mul (hψ'.comp measurable_snd)).mul
            (hk.mul ((measurable_fst.sub measurable_const).enorm.inv))).aemeasurable
      · exact (((((hψ'.comp (measurable_snd.comp measurable_fst)).mul
          (hψ'.comp measurable_snd)).mul
          (((measurable_fst.comp measurable_fst).sub measurable_snd).enorm.inv.mul
            ((measurable_fst.comp measurable_fst).sub
              (measurable_snd.comp measurable_fst)).enorm.inv))).lintegral_prod_right').aemeasurable
    rw [hswap, ← lintegral_mul_const _ hψ', ← lintegral_const_mul _ (hψ'.mul_const _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hmem] with x' hx'
    have hne : ∀ᵐ x ∂μ, x ≠ x' := ae_restrict_of_ae (Measure.ae_ne volume x')
    calc ∫⁻ x, ENNReal.ofReal (ψ x') * ENNReal.ofReal (ψ x) * ∫⁻ z, k z x * k z x' ∂μ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (8 * π) * ENNReal.ofReal (ψ x') *
            (ENNReal.ofReal (ψ x * Real.log (1 + ψ x)) +
              (1 + ENNReal.ofReal (4 * R) * ‖x - x'‖ₑ⁻¹)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem, hne] with x hx hne
          refine (mul_le_mul' le_rfl (lintegral_inv_mul_inv_le hx hx' hne)).trans ?_
          have hd : 0 < ‖x - x'‖ := norm_sub_pos_iff.2 hne
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * π),
            mul_assoc (ENNReal.ofReal (ψ x')), mul_left_comm (ENNReal.ofReal (ψ x)),
            ← ENNReal.ofReal_mul (hψ x), ← mul_assoc,
            mul_comm (ENNReal.ofReal (ψ x')) (ENNReal.ofReal (8 * π))]
          gcongr
          refine (ENNReal.ofReal_le_ofReal (mul_log_le (hψ x)
            (le_add_of_nonneg_right (by positivity)))).trans (ENNReal.ofReal_add_le.trans ?_)
          gcongr
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, div_eq_mul_inv,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hd, ofReal_norm]
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top), mul_assoc]
          gcongr
          have hψL : Measurable fun x => ENNReal.ofReal (ψ x * Real.log (1 + ψ x)) :=
            (hψm.mul ((measurable_const.add hψm).log)).ennreal_ofReal
          rw [lintegral_add_left hψL,
            lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          have hb : volume (ball c R) = ENNReal.ofReal (π * R ^ 2) := by
            rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR.le, mul_comm,
              ENNReal.ofReal_mul Real.pi_pos.le]
            congr 1
            rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
          have hrad : ∫⁻ x, ‖x - x'‖ₑ⁻¹ ∂μ ≤ ENNReal.ofReal (4 * π * R) := by
            refine (lintegral_mono_set (fun z hz => ?_ : ball c R ⊆ closedBall x' (2 * R))).trans ?_
            · have := dist_triangle_right z x' c
              rw [mem_ball] at hz hx'
              exact mem_closedBall.2 (by linarith)
            · have := lintegral_radial (x := x') (k := fun _ => 1) (ρ := 2 * R) (by positivity)
                continuousOn_const fun _ _ => zero_le_one
              simp only [ENNReal.ofReal_one, mul_one] at this
              rw [this]
              exact ENNReal.ofReal_le_ofReal (by simp; ring_nf; rfl)
          rw [lintegral_const, Measure.restrict_apply_univ, one_mul, hb]
          refine (add_le_add le_rfl (mul_le_mul' le_rfl hrad)).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          ring
  refine (pow_le_pow_left' h1 2).trans ?_
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
  refine (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3))).trans_eq ?_
  rw [show 32 * π * R ^ 4 = (2 * R ^ 2) ^ 2 * (8 * π) by ring,
    ENNReal.ofReal_mul (p := (2 * R ^ 2) ^ 2) (by positivity)]
  ring

end EntropyPoincare
