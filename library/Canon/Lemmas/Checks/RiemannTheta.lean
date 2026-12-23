import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Canon.Lemmas.Plumbing.GaussianIntegral
import Canon.Lemmas.QuadraticForm.Elkies.GaussianSum

/-!
# Convergence of the theta series of several variables

Let `τ` be a `g × g` matrix with positive definite imaginary part, and let `μ`, `ν` be complex
vectors. The series that defines `ϑ[μ, ν](w | τ)` converges absolutely for every argument, so the
value is the sum of the series and never the default value of a divergent one. The sum is an entire
function of `w`, and it is not the zero function: this is clear from its Fourier coefficients on the
real vectors.

## Main statements

* `Checks.RiemannTheta.hasSum_thetaTerm`: the series converges to the theta function.
* `Checks.RiemannTheta.differentiable_thetaWithCharacteristic`: the theta function is entire.
* `Checks.RiemannTheta.exists_thetaWithCharacteristic_ne_zero`: it has a non-zero value.
-/

open Complex Matrix MeasureTheory RiemannSurface
open scoped Real

namespace Checks.RiemannTheta

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The imaginary part of the value of `τ` on a real vector. -/
theorem im_dotProduct_mulVec (x : Fin g → ℝ) :
    ((fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (x i : ℂ)).im = x ⬝ᵥ τ.map im *ᵥ x := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_im]

/-- The exponent of a term. -/
theorem exponent_eq (μ ν w : Fin g → ℂ) (p : Fin g → ℂ) :
    π * I * ((p + μ) ⬝ᵥ τ *ᵥ (p + μ)) + 2 * π * I * ((w + ν) ⬝ᵥ (p + μ)) =
      π * I * (p ⬝ᵥ τ *ᵥ p) +
        p ⬝ᵥ ((π * I) • (τ *ᵥ μ + τᵀ *ᵥ μ) + (2 * π * I) • (w + ν)) +
        (π * I * (μ ⬝ᵥ τ *ᵥ μ) + 2 * π * I * ((w + ν) ⬝ᵥ μ)) := by
  have h : μ ⬝ᵥ τ *ᵥ p = p ⬝ᵥ τᵀ *ᵥ μ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_add (w + ν),
    dotProduct_add p, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_comm p (w + ν)]
  simp only [smul_eq_mul]
  ring

/-- On a bounded set the terms, times an exponential of the index, have a summable majorant. -/
theorem exists_majorant (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) (R : ℝ) :
    ∃ u : (Fin g → ℤ) → ℝ, Summable u ∧ ∀ w : Fin g → ℂ, ‖w‖ ≤ R → ∀ p,
      ‖thetaTerm τ μ ν w p‖ * Real.exp (2 * π * ∑ i, ‖(p i : ℂ) + μ i‖) ≤ u p := by
  obtain ⟨a, ha, hle⟩ := Plumbing.exists_pos_mul_sum_sq_le hτ
  set b : (Fin g → ℂ) → Fin g → ℂ := fun w =>
    (π * I) • (τ *ᵥ μ + τᵀ *ᵥ μ) + (2 * π * I) • (w + ν) with hb
  set c : (Fin g → ℂ) → ℂ := fun w =>
    π * I * (μ ⬝ᵥ τ *ᵥ μ) + 2 * π * I * ((w + ν) ⬝ᵥ μ) with hc
  have hbc : Continuous b := by fun_prop
  have hcc : Continuous c := by
    simp only [hc, dotProduct]; fun_prop
  have hK := isCompact_closedBall (0 : Fin g → ℂ) R
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hbc.continuousOn
  obtain ⟨K, hKc⟩ := hK.exists_bound_of_continuousOn hcc.continuousOn
  set L' := max L 0 + 2 * π with hL'
  have hL0 : 0 ≤ L' := by positivity
  set M := ∑ i, ‖μ i‖ with hM
  refine ⟨fun p => Real.exp (K + 2 * π * M + g * (L' ^ 2 / (2 * π * a))) *
    Real.exp (-(π * a / 2) * ∑ i, (p i : ℝ) ^ 2),
    (QuadraticForm.Elkies.summable_exp_neg_mul_sum_sq (by positivity) g).mul_left _,
    fun w hw p => ?_⟩
  have hw' : w ∈ Metric.closedBall (0 : Fin g → ℂ) R := by simpa using hw
  have hterm : thetaTerm τ μ ν w p = cexp (π * I * ((fun i => ((p i : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ
      fun i => ((p i : ℝ) : ℂ)) + (fun i => ((p i : ℝ) : ℂ)) ⬝ᵥ b w + c w) := by
    rw [hb, hc, ← exponent_eq, thetaTerm]
    simp only [ofReal_intCast]
    rfl
  rw [hterm, norm_exp, ← Real.exp_add]
  beta_reduce
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (π * I * ((fun i => ((p i : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun i => ((p i : ℝ) : ℂ))).re ≤
      -(π * a) * ∑ i, (p i : ℝ) ^ 2 := by
    have := hle fun i => (p i : ℝ)
    rw [← im_dotProduct_mulVec] at this
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [Real.pi_pos]
  have h2 : ((fun i => ((p i : ℝ) : ℂ)) ⬝ᵥ b w).re ≤ max L 0 * ∑ i, |(p i : ℝ)| := by
    refine (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
    gcongr
    exact ((norm_le_pi_norm _ i).trans (hL w hw')).trans (le_max_left _ _)
  have h3 : (c w).re ≤ K := (re_le_norm _).trans (hKc w hw')
  have h4 : 2 * π * ∑ i, ‖(p i : ℂ) + μ i‖ ≤ 2 * π * ∑ i, |(p i : ℝ)| + 2 * π * M := by
    rw [← mul_add, hM, ← Finset.sum_add_distrib]
    gcongr with i
    refine (norm_add_le _ _).trans_eq ?_
    rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
  have h5 : L' * ∑ i, |(p i : ℝ)| ≤
      (π * a / 2) * ∑ i, (p i : ℝ) ^ 2 + g * (L' ^ 2 / (2 * π * a)) := by
    have : ∀ i, L' * |(p i : ℝ)| ≤ (π * a / 2) * (p i : ℝ) ^ 2 + L' ^ 2 / (2 * π * a) := by
      intro i
      rw [← sq_abs (p i : ℝ)]
      have hpa : 0 < π * a := by positivity
      rw [← sub_nonneg]
      have : (π * a / 2) * |(p i : ℝ)| ^ 2 + L' ^ 2 / (2 * π * a) - L' * |(p i : ℝ)| =
          (π * a * |(p i : ℝ)| - L') ^ 2 / (2 * (π * a)) := by
        field_simp
        ring
      rw [this]
      positivity
    calc _ = ∑ i, L' * |(p i : ℝ)| := Finset.mul_sum _ _ _
      _ ≤ ∑ i, ((π * a / 2) * (p i : ℝ) ^ 2 + L' ^ 2 / (2 * π * a)) :=
        Finset.sum_le_sum fun i _ => this i
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [add_re]
  have h6 : L' * ∑ i, |(p i : ℝ)| = max L 0 * ∑ i, |(p i : ℝ)| + 2 * π * ∑ i, |(p i : ℝ)| := by
    rw [hL']; ring
  linarith

/-- **Riemann's theta series converges.** -/
theorem summable_norm_thetaTerm (hτ : (τ.map im).PosDef) (μ ν w : Fin g → ℂ) :
    Summable fun p => ‖thetaTerm τ μ ν w p‖ := by
  obtain ⟨u, hu, h⟩ := exists_majorant hτ μ ν ‖w‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hu
  refine le_trans ?_ (h w le_rfl p)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The theta function is the sum of its series. -/
theorem hasSum_thetaTerm (hτ : (τ.map im).PosDef) (μ ν w : Fin g → ℂ) :
    HasSum (thetaTerm τ μ ν w) (thetaWithCharacteristic τ μ ν w) :=
  (summable_norm_thetaTerm hτ μ ν w).of_norm.hasSum

/-- The derivative of a term in its argument. -/
theorem hasFDerivAt_thetaTerm (μ ν w : Fin g → ℂ) (p : Fin g → ℤ) :
    HasFDerivAt (fun w => thetaTerm τ μ ν w p)
      (thetaTerm τ μ ν w p • ∑ i, (2 * π * I * ((p i : ℂ) + μ i)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i) w := by
  set x : Fin g → ℂ := fun i => (p i : ℂ) + μ i
  set T : (Fin g → ℂ) →L[ℂ] ℂ := ∑ i, (2 * π * I * x i) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i with hT
  have hs : ∀ w : Fin g → ℂ, 2 * π * I * (w ⬝ᵥ x) = T w := fun w => by
    rw [hT, dotProduct, Finset.mul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : HasFDerivAt (fun w : Fin g → ℂ => π * I * (x ⬝ᵥ τ *ᵥ x) + 2 * π * I * ((w + ν) ⬝ᵥ x))
      T w := by
    simp only [add_dotProduct, mul_add, hs]
    exact (T.hasFDerivAt.add_const _).const_add _
  exact h.cexp

/-- **The theta function is entire.** -/
theorem differentiable_thetaWithCharacteristic (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) :
    Differentiable ℂ fun w => thetaWithCharacteristic τ μ ν w := by
  intro w₀
  obtain ⟨u, hu, h⟩ := exists_majorant hτ μ ν (‖w₀‖ + 1)
  have hmem : w₀ ∈ Metric.ball (0 : Fin g → ℂ) (‖w₀‖ + 1) := by simp
  refine (hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : Fin g → ℂ) (‖w₀‖ + 1)).isPreconnected
    (fun p w _ => hasFDerivAt_thetaTerm μ ν w p) (fun p w hw => ?_) hmem
    (summable_norm_thetaTerm hτ μ ν w₀).of_norm hmem).differentiableAt
  refine le_trans ?_ (h w (by simpa using (Metric.mem_ball.1 hw).le) p)
  rw [norm_smul]
  gcongr
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  have h1 : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_le_pi_norm v i
  have h2 : ‖(2 * π * I * ((p i : ℂ) + μ i))‖ = 2 * π * ‖(p i : ℂ) + μ i‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) h1

/-- A term at a real argument, as a multiple of a monomial of the torus. -/
theorem thetaTerm_ofReal (μ ν : Fin g → ℂ) (w : Fin g → ℝ) (p : Fin g → ℤ) :
    thetaTerm τ μ ν (fun i => (w i : ℂ)) p = cexp (2 * π * I * ((fun i => (w i : ℂ)) ⬝ᵥ μ)) *
      (thetaTerm τ μ ν 0 p * UnitAddTorus.mFourier p fun i => (w i : UnitAddCircle)) := by
  have hm := QuadraticForm.Elkies.mFourier_coe (-p) w
  rw [neg_neg, QuadraticForm.Elkies.character] at hm
  rw [hm, thetaTerm, thetaTerm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h : (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (p i : ℂ) + μ i) =
      (∑ i, (p i : ℂ) * w i) + (fun i => (w i : ℂ)) ⬝ᵥ μ := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [add_dotProduct, add_dotProduct, h]
  simp
  ring

/-- **The theta function is not zero**: it has a value other than zero at some real vector. -/
theorem exists_thetaWithCharacteristic_ne_zero (hτ : (τ.map im).PosDef) (μ ν : Fin g → ℂ) :
    ∃ w : Fin g → ℝ, thetaWithCharacteristic τ μ ν (fun i => (w i : ℂ)) ≠ 0 := by
  by_contra! h0
  have hs : Summable fun p => thetaTerm τ μ ν 0 p • UnitAddTorus.mFourier p :=
    .of_norm (by simpa [norm_smul, UnitAddTorus.mFourier_norm] using
      summable_norm_thetaTerm hτ μ ν 0)
  have hF : ∑' p, thetaTerm τ μ ν 0 p • UnitAddTorus.mFourier p = 0 := by
    ext x
    obtain ⟨w, rfl⟩ : ∃ w : Fin g → ℝ, (fun i => (w i : UnitAddCircle)) = x :=
      ⟨fun i => (QuotientAddGroup.mk_surjective (x i)).choose, funext fun i =>
        (QuotientAddGroup.mk_surjective (x i)).choose_spec⟩
    have h := h0 w
    simp only [thetaWithCharacteristic, thetaTerm_ofReal, tsum_mul_left, mul_eq_zero,
      Complex.exp_ne_zero, false_or] at h
    rw [← ContinuousMap.tsum_apply hs]
    simpa using h
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have hL := ((innerSL ℂ (UnitAddTorus.mFourierLp (d := Fin g) 2 0)).comp
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin g))) ℂ)).hasSum hs.hasSum
  rw [hF, map_zero] at hL
  have h1 : (fun p => ((innerSL ℂ (UnitAddTorus.mFourierLp (d := Fin g) 2 0)).comp
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin g))) ℂ))
        (thetaTerm τ μ ν 0 p • UnitAddTorus.mFourier p)) =
      fun p => if p = 0 then thetaTerm τ μ ν 0 0 else 0 := by
    funext p
    rw [map_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      orthonormal_iff_ite.1 UnitAddTorus.orthonormal_mFourier]
    by_cases hp : p = 0 <;> simp [hp, eq_comm]
  rw [h1] at hL
  exact Complex.exp_ne_zero _ ((hasSum_ite_eq 0 (thetaTerm τ μ ν 0 0)).unique hL)

end Checks.RiemannTheta
