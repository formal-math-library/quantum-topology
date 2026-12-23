/-
Diffeomorphisms of the disc with given boundary values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ComplexMaps
import Canon.Lemmas.BareCurves.Sheets.Poisson

/-!
# Diffeomorphisms of the disc with given boundary values

A homeomorphism of the circle that preserves the orientation turns the points by an angle `φ` such
that `θ + φ (exp (i θ))` increases. If every point of the disc is turned by a multiple in `[0, 1]`
of the harmonic extension of `φ`, the result is a diffeomorphism of the disc; for the multiple `1`
it has the given boundary values.

## Main definitions

* `FactorizationHomology.Bridge.turn`: turning the points of the plane by an angle that depends on
  the point.
* `FactorizationHomology.Bridge.IsTurning`: the angles that make homeomorphisms of the circle.

## Main results

* `FactorizationHomology.Bridge.IsTurning.injOn_turn`
* `FactorizationHomology.Bridge.IsTurning.det_fderiv_turn_pos`
-/

open BareCurves.Sheets Complex Metric Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

variable {φ A : ℂ → ℝ} {z : ℂ} {u : ℝ}

/-- The points of the plane turned by the angle `A`. -/
def turn (A : ℂ → ℝ) (z : ℂ) : ℂ :=
  z * exp (A z * I)

theorem norm_turn (A : ℂ → ℝ) (z : ℂ) : ‖turn A z‖ = ‖z‖ := by
  rw [turn, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- Turning the points of the circle by the angle `φ` is a homeomorphism that preserves the
orientation. -/
structure IsTurning (φ : ℂ → ℝ) : Prop where
  continuousOn : ContinuousOn φ (sphere 0 1)
  lt_add : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ h : ℝ, 0 < h → φ ζ < φ (ζ * exp (h * I)) + h

theorem poissonKernel_mul (h : ℝ) (z ζ : ℂ) :
    poissonKernel 0 (z * exp (h * I)) (ζ * exp (h * I)) = poissonKernel 0 z ζ := by
  simp only [poissonKernel_def, sub_zero, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← sub_mul]

/-- The harmonic extension of a turned function. -/
theorem poisson_mul (φ : ℂ → ℝ) (h : ℝ) (z : ℂ) :
    poisson φ 1 (z * exp (h * I)) = poisson (fun ζ => φ (ζ * exp (h * I))) 1 z := by
  simp only [poisson, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  refine if_congr Iff.rfl ?_ rfl
  rw [Real.circleAverage_eq_integral_add h, Real.circleAverage_def]
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
  have e : circleMap 0 1 (θ + h) = circleMap 0 1 θ * exp (h * I) := by
    simp [circleMap, add_mul, exp_add]
  simp only [Pi.smul_apply', e, poissonKernel_mul]

/-- The derivative of turning by the real part of a holomorphic function. -/
theorem hasFDerivAt_turn {F : ℂ → ℂ} {F' : ℂ} (hF : HasDerivAt F F' z)
    (hA : A =ᶠ[𝓝 z] fun w => (F w).re) :
    HasFDerivAt (turn A) (realLinear (exp (A z * I) * (1 + I * z * F' / 2))
      (exp (A z * I) * (I * z * conj F' / 2))) z := by
  have h1 : HasFDerivAt (fun w => (A w : ℂ)) _ z := ofRealCLM.hasFDerivAt.comp z
    ((reCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hA)
  refine ((hasFDerivAt_id (𝕜 := ℝ) z).mul (h1.mul_const I).cexp).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have e : ((w * F').re : ℂ) = (F' * w + conj F' * conj w) / 2 := by
    rw [re_eq_add_conj, map_mul]
    ring
  simp only [realLinear_apply, id_eq, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, reCLM_apply, ofRealCLM_apply, ContinuousLinearMap.id_apply, e]
  ring

theorem det_fderiv_turn {F : ℂ → ℂ} {F' : ℂ} (hF : HasDerivAt F F' z)
    (hA : A =ᶠ[𝓝 z] fun w => (F w).re) :
    LinearMap.det (fderiv ℝ (turn A) z : ℂ →ₗ[ℝ] ℂ) = (1 + I * z * F').re := by
  have h1 : ∀ w : ℂ, normSq (exp (A z * I) * w) = normSq w := fun w => by
    rw [map_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [(hasFDerivAt_turn hF hA).fderiv, det_realLinear, h1, h1]
  simp [normSq_apply]
  ring

namespace IsTurning

variable (hφ : IsTurning φ)
include hφ

/-- The harmonic extension of the angle makes the angles nondecreasing on every circle. -/
theorem poisson_le_add (hz : z ∈ closedBall 0 1) {h : ℝ} (hh : 0 ≤ h) :
    poisson φ 1 z ≤ poisson φ 1 (z * exp (h * I)) + h := by
  have hm : MapsTo (fun ζ : ℂ => ζ * exp (h * I)) (sphere 0 1) (sphere 0 1) := fun ζ hζ => by
    rwa [mem_sphere_zero_iff_norm, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      ← mem_sphere_zero_iff_norm]
  have hc : ContinuousOn (fun ζ => φ (ζ * exp (h * I))) (sphere 0 1) :=
    hφ.continuousOn.comp (by fun_prop) hm
  have e := poisson_add (z := z) (φ' := fun _ => h) hc continuousOn_const
  rw [poisson_const] at e
  rw [poisson_mul, ← e]
  refine poisson_mono hφ.continuousOn (hc.add continuousOn_const) (fun ζ hζ => ?_) hz
  rcases hh.eq_or_lt with rfl | hh
  · simp
  · exact (hφ.lt_add ζ hζ h hh).le

/-- The harmonic extension of the angle is the real part of a holomorphic function, and the angles
increase on every circle inside. -/
theorem exists_potential : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, poisson φ 1 z = (F z).re) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 < (1 + I * z * deriv F z).re := by
  obtain ⟨F, hF, hFφ⟩ := exists_analyticOnNhd_poisson hφ.continuousOn
  refine ⟨F, hF, hFφ, ?_⟩
  have hg : AnalyticOnNhd ℂ (fun z => 1 + I * z * deriv F z) (ball 0 1) :=
    analyticOnNhd_const.add ((analyticOnNhd_const.mul analyticOnNhd_id).mul hF.deriv)
  have h0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (1 + I * z * deriv F z).re := fun z hz => by
    have hz0 : z * exp ((0 : ℝ) * I) = z := by simp
    have hd : HasDerivAt (fun t : ℝ => t + (F (z * exp (t * I))).re)
        (1 + I * z * deriv F z).re 0 := by
      have h1 : HasDerivAt (fun t : ℂ => z * exp (t * I)) (z * I) ((0 : ℝ) : ℂ) := by
        simpa using (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const I).cexp).const_mul z
      have h2 := ((show HasDerivAt F (deriv F z) (z * exp ((0 : ℝ) * I)) from
        hz0.symm ▸ (hF z hz).differentiableAt.hasDerivAt).comp ((0 : ℝ) : ℂ) h1).real_of_complex
      refine ((hasDerivAt_id (0 : ℝ)).add h2).congr_deriv ?_
      rw [add_re, one_re]
      congr 2
      ring
    refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ)
      (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')) (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    replace ht : 0 < t := ht
    have hzt : z * exp (t * I) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← mem_ball_zero_iff]
    have h3 := hφ.poisson_le_add (ball_subset_closedBall hz) ht.le
    rw [hFφ z hz, hFφ _ hzt] at h3
    rw [slope_def_field]
    refine div_nonneg ?_ (by simpa using ht.le)
    simp only [hz0]
    linarith
  rcases hg.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
  · intro z hz
    have h1 := (hw z hz).trans (hw 0 (mem_ball_self one_pos)).symm
    simp only [h1]
    simp
  · have h1 : (fun z => 1 + I * z * deriv F z) '' ball 0 1 ⊆ {w | 0 < w.re} := by
      rw [← interior_setOfPred_le_re]
      exact (ho _ subset_rfl isOpen_ball).subset_interior_iff.2 (image_subset_iff.2 h0)
    exact fun z hz => h1 ⟨z, hz, rfl⟩

/-- The angles increase on every circle. -/
theorem poisson_lt_add (hz : z ∈ closedBall 0 1) {h : ℝ} (hh : 0 < h) :
    poisson φ 1 z < poisson φ 1 (z * exp (h * I)) + h := by
  have hn : ∀ t : ℝ, ‖z * exp (t * I)‖ = ‖z‖ := fun t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · obtain ⟨F, hF, hFφ, hpos⟩ := hφ.exists_potential
    have hb : ∀ t : ℝ, z * exp (t * I) ∈ ball (0 : ℂ) 1 := fun t => by
      rwa [mem_ball_zero_iff, hn]
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t + (F (z * exp (t * I))).re)
        (1 + I * (z * exp (s * I)) * deriv F (z * exp (s * I))).re s := fun s => by
      have h2 : HasDerivAt (fun t : ℂ => z * exp (t * I)) (z * (exp (s * I) * I)) (s : ℂ) := by
        simpa using (((hasDerivAt_id (s : ℂ)).mul_const I).cexp).const_mul z
      have h3 := ((hF _ (hb s)).differentiableAt.hasDerivAt.comp (s : ℂ) h2).real_of_complex
      refine ((hasDerivAt_id s).add h3).congr_deriv ?_
      rw [add_re, one_re]
      congr 2
      ring
    have hm := strictMono_of_deriv_pos (f := fun t : ℝ => t + (F (z * exp (t * I))).re) fun s => by
      rw [(hd s).deriv]
      exact hpos _ (hb s)
    have h4 := hm hh
    have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one, zero_add] at h4
    rw [hFφ z hz', hFφ _ (hb h)]
    linarith
  · rw [poisson_of_mem_sphere (mem_sphere_zero_iff_norm.2 h1),
      poisson_of_mem_sphere (mem_sphere_zero_iff_norm.2 ((hn h).trans h1))]
    exact hφ.lt_add z (mem_sphere_zero_iff_norm.2 h1) h hh

theorem mul_poisson_lt_add (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ closedBall 0 1) {h : ℝ}
    (hh : 0 < h) : u * poisson φ 1 z < u * poisson φ 1 (z * exp (h * I)) + h := by
  have h1 := hφ.poisson_lt_add hz hh
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa using hh
  · nlinarith [hu.2]

/-- Turning by a part of the harmonic extension of the angle is injective. -/
theorem injOn_turn (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (turn fun z => u * poisson φ 1 z) (closedBall 0 1) := by
  have key : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ a : ℝ, x ≠ 0 → 0 ≤ a → a < 2 * π →
      turn (fun z => u * poisson φ 1 z) x = turn (fun z => u * poisson φ 1 z) (x * exp (a * I)) →
        x * exp (a * I) = x := by
    intro x hx a hx0 ha ha' h
    rcases ha.eq_or_lt with rfl | ha
    · simp
    exfalso
    have hy : x * exp (a * I) ∈ closedBall (0 : ℂ) 1 := by
      rwa [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        ← mem_closedBall_zero_iff]
    have h1 := hφ.mul_poisson_lt_add hu hx ha
    have h2 := hφ.mul_poisson_lt_add hu hy (sub_pos.2 ha')
    have h3 : x * exp (a * I) * exp ((2 * π - a : ℝ) * I) = x := by
      rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, add_sub_cancel]
      simp
    rw [h3] at h2
    simp only [turn, mul_assoc] at h
    have h4 := mul_left_cancel₀ hx0 h
    rw [← exp_add, exp_eq_exp_iff_exists_int] at h4
    obtain ⟨n, hn⟩ := h4
    have h5 : u * poisson φ 1 x = a + u * poisson φ 1 (x * exp (a * I)) + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h6 : (n : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
    have h7 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (Int.cast_lt_zero.1 h6)
    nlinarith [Real.two_pi_pos]
  intro x hx y hy hxy
  have hn : ‖x‖ = ‖y‖ := by rw [← norm_turn (fun z => u * poisson φ 1 z) x, hxy, norm_turn]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  obtain ⟨a, ha, e⟩ : ∃ a ∈ Ico (0 : ℝ) (2 * π), x * exp (a * I) = y := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (arg (y / x)), by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (arg (y / x)), ?_⟩
    have h1 := norm_mul_exp_arg_mul_I (y / x)
    rw [norm_div, hn, div_self (hn ▸ norm_ne_zero_iff.2 hx0), ofReal_one, one_mul] at h1
    have h2 : exp (toIcoMod Real.two_pi_pos 0 (arg (y / x)) * I) = y / x := by
      refine Eq.trans ?_ h1
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos 0 (arg (y / x)), ?_⟩
      rw [toIcoMod]
      push_cast
      ring
    rw [h2, mul_div_cancel₀ _ hx0]
  subst e
  exact (key x hx a hx0 ha.1 ha.2 hxy).symm

/-- Turning by a part of the harmonic extension of the angle is smooth inside. -/
theorem contDiffOn_turn (u : ℝ) :
    ContDiffOn ℝ ∞ (turn fun z => u * poisson φ 1 z) (ball 0 1) := by
  obtain ⟨F, hF, hFφ, -⟩ := hφ.exists_potential
  have h1 : ContDiffOn ℝ ∞ (fun z => u * poisson φ 1 z) (ball 0 1) :=
    contDiffOn_const.mul ((reCLM.contDiff.comp_contDiffOn
      ((hF.contDiffOn isOpen_ball.uniqueDiffOn (n := ∞)).restrict_scalars ℝ)).congr hFφ)
  exact contDiffOn_id.mul ((ofRealCLM.contDiff.comp_contDiffOn h1).mul contDiffOn_const).cexp

/-- Turning by a part of the harmonic extension of the angle preserves the orientation. -/
theorem det_fderiv_turn_pos (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ ball 0 1) :
    0 < LinearMap.det (fderiv ℝ (turn fun z => u * poisson φ 1 z) z : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨F, hF, hFφ, hpos⟩ := hφ.exists_potential
  rw [det_fderiv_turn (F := fun w => u * F w) ((hF z hz).differentiableAt.hasDerivAt.const_mul _)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
      (congrArg (u * ·) (hFφ w hw)).trans (re_ofReal_mul u (F w)).symm)]
  have h1 : (1 + I * z * (u * deriv F z)).re = 1 - u + u * (1 + I * z * deriv F z).re := by
    rw [show I * z * (u * deriv F z) = u * (I * z * deriv F z) by ring, add_re, add_re,
      re_ofReal_mul, one_re]
    ring
  rw [h1]
  rcases hu.1.eq_or_lt with rfl | h0
  · simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) (mul_pos h0 (hpos z hz))

end IsTurning

end FactorizationHomology.Bridge

end
