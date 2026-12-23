/-
The derivatives of the kernels of potentials over balls.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Kernel

/-!
# The kernels of potentials over balls in logarithmic coordinates

The partial derivatives of the kernel between the radii `exp σ` and `exp τ` are the products of the
coordinates with one radial function, the integral of the kernels of the means.

## Main definitions

* `BVTheory.radialKernel`: this function.

## Main results

* `BVTheory.partialDeriv_ballPotentialKernel`: the partial derivatives.
* `BVTheory.radialKernel_add`: dilations.
* `BVTheory.contDiff_radialKernel`, `BVTheory.hasDerivAt_radialKernel`: the dependence on `τ`.
-/

open scoped ContDiff
open MeasureTheory Set Real FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ} {σ τ l : ℝ} {z : Rn n}

/-- The integral of the kernels of the means over the balls with radii between `exp σ` and
`exp τ`. -/
def radialKernel (σ τ : ℝ) (z : Rn n) : ℝ := ∫ u in σ..τ, ballMeanKernel (exp u) z

private theorem contDiff_exp_inv_smul : ContDiff ℝ ∞ fun p : Rn n × ℝ => (exp p.2)⁻¹ • p.1 := by
  simp only [← exp_neg]
  exact (contDiff_exp.comp contDiff_snd.neg).smul contDiff_fst

/-- The kernels of the means are smooth in the logarithm of the radius too. -/
theorem contDiff_ballMeanKernel_exp :
    ContDiff ℝ ∞ fun p : Rn n × ℝ => ballMeanKernel (exp p.2) p.1 := by
  refine ContDiff.mul ?_ (contDiff_ballDensity.comp contDiff_exp_inv_smul)
  simp only [← exp_neg]
  exact (contDiff_exp.comp contDiff_snd.neg).pow n

/-- The dilates of the kernels of the means. -/
theorem ballMeanKernel_exp_add (σ l : ℝ) (z : Rn n) :
    exp l ^ n * ballMeanKernel (exp (σ + l)) (exp l • z) = ballMeanKernel (exp σ) z := by
  rw [ballMeanKernel, ballMeanKernel, exp_add, mul_inv, smul_smul, inv_mul_cancel_right₀
    (exp_pos l).ne', mul_pow, ← mul_assoc, mul_left_comm, ← mul_pow (exp l),
    mul_inv_cancel₀ (exp_pos l).ne', one_pow, mul_one]

/-- **The partial derivatives of the kernels of potentials.** -/
theorem partialDeriv_ballPotentialKernel (i : Fin n) (σ τ : ℝ) (z : Rn n) :
    partialDeriv i (ballPotentialKernel (exp σ) (exp τ)) z = -(z i * radialKernel σ τ z) := by
  let f : Rn n × ℝ → ℝ := fun p => exp p.2 ^ 2 * (exp p.2)⁻¹ ^ n * ballBump n ((exp p.2)⁻¹ • p.1)
  have hf : ContDiff ℝ ∞ f := by
    refine ContDiff.mul (ContDiff.mul ((contDiff_exp.comp contDiff_snd).pow 2) ?_)
      (contDiff_ballBump.comp contDiff_exp_inv_smul)
    simp only [← exp_neg]
    exact (contDiff_exp.comp contDiff_snd.neg).pow n
  have h1 (g : ℝ → ℝ) : ∫ u in σ..τ, g u =
      (if σ ≤ τ then 1 else -1 : ℝ) • ∫ u in uIcc σ τ, (1 : ℝ) • g u := by
    simp only [one_smul]
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, uIoc, uIcc,
      integral_Icc_eq_integral_Ioc]
  have h2 : ballPotentialKernel (n := n) (exp σ) (exp τ) = fun z =>
      (if σ ≤ τ then 1 else -1 : ℝ) • ∫ u in uIcc σ τ, (1 : ℝ) • f (z, u) := funext fun z => by
    rw [← h1, ballPotentialKernel, ← intervalIntegral.integral_comp_mul_deriv'' (f' := exp)
      continuous_exp.continuousOn (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
      continuous_exp.continuousOn]
    · refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [f, Function.comp_apply]
      ring
    · have h0 : ∀ t ∈ exp '' uIcc σ τ, t ≠ 0 := by
        rintro _ ⟨u, -, rfl⟩
        exact (exp_pos u).ne'
      exact (continuousOn_id.mul ((continuousOn_id.inv₀ h0).pow n)).mul
        (contDiff_ballBump.continuous.comp_continuousOn
          ((continuousOn_id.inv₀ h0).smul continuousOn_const))
  have h3 (u : ℝ) : fderiv ℝ (fun z => f (z, u)) z (EuclideanSpace.single i 1) =
      -(z i * ballMeanKernel (exp u) z) := by
    have hb : HasFDerivAt (fun z : Rn n => ballBump n ((exp u)⁻¹ • z))
        ((fderiv ℝ (ballBump n) ((exp u)⁻¹ • z)).comp
          ((exp u)⁻¹ • ContinuousLinearMap.id ℝ (Rn n))) z :=
      HasFDerivAt.comp (g := ballBump n) z
        (contDiff_ballBump.differentiable (by simp) _).hasFDerivAt
        ((hasFDerivAt_id z).const_smul (exp u)⁻¹)
    have := partialDeriv_ballBump i ((exp u)⁻¹ • z)
    simp only [partialDeriv] at this
    rw [(hb.const_mul (exp u ^ 2 * (exp u)⁻¹ ^ n)).fderiv]
    simp [this, ballMeanKernel]
    field_simp
  rw [h2]
  refine (congrFun (partialDeriv_const_smul _ (contDiff_setIntegral isCompact_uIcc continuous_const
    hf) i) z).trans ?_
  rw [Pi.smul_apply, partialDeriv, fderiv_setIntegral isCompact_uIcc continuous_const hf]
  simp only [h3]
  rw [← h1, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, radialKernel]

/-- The dilates of the radial functions. -/
theorem radialKernel_add (σ τ l : ℝ) (z : Rn n) :
    exp l ^ n * radialKernel (σ + l) (τ + l) (exp l • z) = radialKernel σ τ z := by
  rw [radialKernel, radialKernel, ← intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [ballMeanKernel_exp_add]

/-- The radial functions are smooth in the end of the interval too. -/
theorem contDiff_radialKernel (σ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × Rn n => radialKernel σ p.1 p.2 := by
  have e (p : ℝ × Rn n) : radialKernel σ p.1 p.2 = (p.1 - σ) * ∫ s in Icc (0 : ℝ) 1,
      (1 : ℝ) • ballMeanKernel (exp (σ + (p.1 - σ) * s)) p.2 := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun u => ballMeanKernel (exp u) p.2) (p.1 - σ) σ
    rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h
    simp only [one_smul]
    rw [radialKernel, ← h, intervalIntegral.integral_of_le zero_le_one, smul_eq_mul,
      integral_Icc_eq_integral_Ioc]
  simp only [e]
  refine (contDiff_fst.sub contDiff_const).mul (contDiff_setIntegral isCompact_Icc continuous_const
    (f := fun q : (ℝ × Rn n) × ℝ => ballMeanKernel (exp (σ + (q.1.1 - σ) * q.2)) q.1.2)
    (contDiff_ballMeanKernel_exp.comp (g := fun p : Rn n × ℝ => ballMeanKernel (exp p.2) p.1)
      (f := fun q : (ℝ × Rn n) × ℝ => (q.1.2, σ + (q.1.1 - σ) * q.2)) (by fun_prop)))

/-- The derivative of the radial functions in the end of the interval. -/
theorem hasDerivAt_radialKernel (σ τ : ℝ) (z : Rn n) :
    HasDerivAt (fun τ => radialKernel σ τ z) (ballMeanKernel (exp τ) z) τ :=
  have h : Continuous fun u => ballMeanKernel (exp u) z :=
    contDiff_ballMeanKernel_exp.continuous.comp (Continuous.prodMk_right z)
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

end BVTheory
