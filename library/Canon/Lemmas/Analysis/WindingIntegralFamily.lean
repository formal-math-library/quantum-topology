/-
The winding integral along a family of closed curves, and the turning of two plane curves.
-/
import Canon.Lemmas.Analysis.WindingIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Int

/-!
# The winding integral along a family of closed curves

The integral of `f' / f` over a period of a closed curve `f` in the punctured plane is an integer
multiple of `2πi` (`WindingIntegral.exists_int_integral_div_eq`), and it depends continuously on
the curve, so that it is constant along a family of such curves.

Applied to the velocity of an immersed closed plane curve, the integral measures the turning of
its tangent. The file computes it for the velocities `i e^{it}` of the unit circle and
`i e^{it} + 2 i e^{2it}` of the limaçon `e^{it} + e^{2it}`, whose tangent turns twice.

## Main results

* `WindingIntegral.integral_deriv_div_eq_of_contDiff`: the winding integral is the same for all
  curves of a continuously differentiable family.
* `WindingIntegral.integral_circle_velocity`, `WindingIntegral.integral_limacon_velocity`: the
  values `2πi` and `4πi` for the velocities of the circle and of the limaçon.
-/

open scoped Real ContDiff

open Complex

namespace WindingIntegral

/-- Along a family of closed curves in the punctured plane that is continuously differentiable
in both variables, the integral of the logarithmic derivative over a period does not change: all
curves of the family wind equally often around the origin. -/
theorem integral_deriv_div_eq_of_contDiff {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 1 fun p : ℝ × ℝ => f p.1 p.2) (hne : ∀ u t, f u t ≠ 0) {T : ℝ}
    (hT : ∀ u, f u T = f u 0) (u u' : ℝ) :
    ∫ t in (0 : ℝ)..T, deriv (f u) t / f u t = ∫ t in (0 : ℝ)..T, deriv (f u') t / f u' t := by
  have hfu : ∀ u, ContDiff ℝ 1 (f u) := fun u => hf.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ u t, deriv (f u) t = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, t) (0, 1) := by
    intro u t
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u, t)) (u, t) :=
      (hf.differentiable one_ne_zero (u, t)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
    exact (h1.comp_hasDerivAt t h2).deriv
  have hcd : Continuous fun p : ℝ × ℝ => deriv (f p.1) p.2 := by
    have h : Continuous fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p (0, 1) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h.congr fun p => (hd p.1 p.2).symm
  have hc : Continuous fun u => ∫ t in (0 : ℝ)..T, deriv (f u) t / f u t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u t => deriv (f u) t / f u t) (hcd.div hf.continuous fun p => hne p.1 p.2) 0 T
  choose n hn using fun u => exists_int_integral_div_eq (z := f u) (z' := deriv (f u))
    (fun t => ((hfu u).differentiable one_ne_zero t).hasDerivAt) (hfu u).continuous_deriv_one
    (hne u) (hT u)
  have hre : ∀ u, ((∫ t in (0 : ℝ)..T, deriv (f u) t / f u t) / (2 * π * I)).re = n u := by
    intro u
    rw [hn u, mul_div_assoc, div_self (by simp [Real.pi_ne_zero]), mul_one, intCast_re]
  have hcn : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have h : Continuous fun u => ((∫ t in (0 : ℝ)..T, deriv (f u) t / f u t) / (2 * π * I)).re :=
      continuous_re.comp (hc.div_const _)
    exact h.congr hre
  rw [hn u, hn u', PreconnectedSpace.constant inferInstance hcn (x := u) (y := u')]

/-- The derivative of `t ↦ i e^{it} + 2 c i e^{2it}`, the velocity of the curve
`t ↦ e^{it} + c e^{2it}`. -/
theorem hasDerivAt_limacon_velocity (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => I * exp (t * I) + 2 * c * I * exp (2 * t * I))
      (-exp (t * I) - 4 * c * exp (2 * t * I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).cexp
  have h2 : HasDerivAt (fun t : ℝ => exp (2 * t * I)) (exp (2 * t * I) * (2 * I)) t := by
    simpa using ((((hasDerivAt_id t).ofReal_comp).const_mul (2 : ℂ)).mul_const I).cexp
  refine ((h1.const_mul I).add (h2.const_mul (2 * c * I))).congr_deriv ?_
  linear_combination (exp (t * I) + 4 * c * exp (2 * t * I)) * I_sq

/-- The velocity `i e^{it}` of the unit circle turns once: the integral of its logarithmic
derivative over `[0, 2π]` is `2πi`. The velocity is written as the case `c = 0` of the velocity
`i e^{it} + 2 c i e^{2it}` of the curve `e^{it} + c e^{2it}`. -/
theorem integral_circle_velocity {c : ℝ} (hc : c = 0) :
    ∫ t in (0 : ℝ)..2 * π, deriv (fun t : ℝ => I * exp (t * I) + 2 * c * I * exp (2 * t * I)) t /
      (I * exp (t * I) + 2 * c * I * exp (2 * t * I)) = 2 * π * I := by
  subst hc
  have key : ∀ t : ℝ, deriv (fun t : ℝ => I * exp (t * I) + 2 * ((0 : ℝ) : ℂ) * I *
      exp (2 * t * I)) t / (I * exp (t * I) + 2 * ((0 : ℝ) : ℂ) * I * exp (2 * t * I)) = I := by
    intro t
    rw [(hasDerivAt_limacon_velocity _ t).deriv, div_eq_iff (by simp [exp_ne_zero]), ofReal_zero]
    linear_combination (-exp (t * I)) * I_sq
  simp_rw [key]
  simp

/-- The velocity `i e^{it} + 2 i e^{2it}` of the limaçon `e^{it} + e^{2it}` turns twice: the
integral of its logarithmic derivative over `[0, 2π]` is `4πi`. The velocity is written as the
case `c = 1` of the velocity `i e^{it} + 2 c i e^{2it}` of the curve `e^{it} + c e^{2it}`. -/
theorem integral_limacon_velocity {c : ℝ} (hc : c = 1) :
    ∫ t in (0 : ℝ)..2 * π, deriv (fun t : ℝ => I * exp (t * I) + 2 * c * I * exp (2 * t * I)) t /
      (I * exp (t * I) + 2 * c * I * exp (2 * t * I)) = 4 * π * I := by
  subst hc
  have hne : ∀ t : ℝ, exp (t * I) + 1 / 2 ≠ 0 := by
    intro t h
    have h1 : ‖exp (t * I)‖ = 1 := norm_exp_ofReal_mul_I t
    rw [eq_neg_of_add_eq_zero_left h] at h1
    norm_num at h1
  have key : ∀ t : ℝ, deriv (fun t : ℝ => I * exp (t * I) + 2 * ((1 : ℝ) : ℂ) * I *
      exp (2 * t * I)) t / (I * exp (t * I) + 2 * ((1 : ℝ) : ℂ) * I * exp (2 * t * I)) =
      I + deriv (circleMap 0 1) t • (circleMap 0 1 t - (-(1 / 2)))⁻¹ := by
    intro t
    have h2 : exp (2 * t * I) = exp (t * I) * exp (t * I) := by
      rw [← Complex.exp_add]
      ring_nf
    have h3 : I * exp (t * I) + 2 * ((1 : ℝ) : ℂ) * I * exp (2 * t * I) ≠ 0 := by
      rw [h2, ofReal_one]
      have : I * exp (t * I) + 2 * 1 * I * (exp (t * I) * exp (t * I)) =
          2 * I * exp (t * I) * (exp (t * I) + 1 / 2) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by simp) (exp_ne_zero _)) (hne t)
    rw [(hasDerivAt_limacon_velocity _ t).deriv, deriv_circleMap, circleMap_zero, div_eq_iff h3,
      smul_eq_mul, sub_neg_eq_add, ofReal_one, one_mul, h2, add_mul, mul_assoc (exp (t * I) * I),
      inv_mul_eq_div]
    have h4 : (I * exp (t * I) + 2 * 1 * I * (exp (t * I) * exp (t * I))) /
        (exp (t * I) + 1 / 2) = 2 * I * exp (t * I) := by
      rw [div_eq_iff (hne t)]
      ring
    rw [h4]
    linear_combination (-exp (t * I) - 4 * exp (t * I) * exp (t * I)) * I_sq
  simp_rw [key]
  have hw : (-(1 / 2) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have hint : CircleIntegrable (fun z : ℂ => (z - (-(1 / 2)))⁻¹) 0 1 := by
    rw [circleIntegrable_sub_inv_iff]
    right
    intro h
    rw [mem_sphere_zero_iff_norm] at h
    norm_num at h
  have hcircle : ∫ t in (0 : ℝ)..2 * π,
      deriv (circleMap 0 1) t • (circleMap 0 1 t - (-(1 / 2) : ℂ))⁻¹ = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball hw
  rw [intervalIntegral.integral_add intervalIntegrable_const hint.out, hcircle,
    intervalIntegral.integral_const]
  simp only [sub_zero, real_smul, ofReal_mul, ofReal_ofNat]
  ring

end WindingIntegral
