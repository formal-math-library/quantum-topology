/-
Periodic functions of the argument of a map to the circle.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Periodic functions of the argument

A smooth function of period `2 π` composed with the argument of a smooth map to the circle is
smooth, and it moves at the slope of the function times the angular speed.  The exponential of a
real function turns at the speed of the function.

## Main results

* `Circle.contMDiff_periodic_arg`, `Circle.realDifferential_periodic_arg`
* `Circle.contMDiff_exp_comp`, `Circle.angularSpeed_exp_comp`
-/

open scoped Topology Manifold ContDiff Real
open Filter

namespace Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : M → Circle} {P : ℝ → ℝ} {n : WithTop ℕ∞}

omit [TopologicalSpace M] in
/-- A periodic function of the argument is, near a point, a function of the argument relative to
that point. -/
theorem periodic_arg_eventuallyEq (hP : Function.Periodic P (2 * π)) (x : M) :
    (fun y => P (Complex.arg (g y))) = fun y =>
      P (Complex.arg (g x) + (Complex.log ((g y : ℂ) / (g x : ℂ))).im) := by
  funext y
  have h : Circle.exp (Complex.arg (g y)) =
      Circle.exp (Complex.arg (g x) + (Complex.log ((g y : ℂ) / (g x : ℂ))).im) := by
    rw [Circle.exp_add, exp_arg, exp_arg, Complex.log_im, ← coe_div, exp_arg]
    exact (mul_div_cancel (g x) (g y)).symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [hm]
  exact hP.int_mul m _

/-- The relative argument near a point. -/
theorem contMDiffAt_relArg (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ)) (x : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => (Complex.log ((g y : ℂ) / (g x : ℂ))).im) x := by
  have hq : ContDiffAt ℝ n (fun z : ℂ => (Complex.log (z / (g x : ℂ))).im) (g x : ℂ) := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.log (z / (g x : ℂ))) (g x : ℂ) := by
      refine (analyticAt_clog ?_).comp (analyticAt_id.fun_div analyticAt_const (coe_ne_zero _))
      simp
    exact Complex.imCLM.contDiff.contDiffAt.comp _ (h1.contDiffAt.restrict_scalars ℝ)
  exact ContDiffAt.comp_contMDiffAt (f := fun y => (g y : ℂ)) hq (hg x)

/-- A periodic function of the argument of a smooth map is smooth. -/
theorem contMDiff_periodic_arg (hP : Function.Periodic P (2 * π)) (hPs : ContDiff ℝ n P)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℝ) n fun y => P (Complex.arg (g y)) := fun x => by
  rw [periodic_arg_eventuallyEq hP x]
  exact (hPs.comp (contDiff_const.add contDiff_id)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_relArg hg x)

/-- A periodic function of the argument moves at its slope times the angular speed. -/
theorem realDifferential_periodic_arg (hP : Function.Periodic P (2 * π)) (hPs : Differentiable ℝ P)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) (x : M) (X : E) :
    realDifferential I (fun y => P (Complex.arg (g y))) x X =
      deriv P (Complex.arg (g x)) * angularSpeed I g x X := by
  have hre := ((contMDiff_re hg) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have him := ((contMDiff_im hg) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hd := (hg x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hsplit : ∀ u : E, (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x u) =
      (realDifferential I (fun y => (g y : ℂ).re) x u : ℂ) +
        (realDifferential I (fun y => (g y : ℂ).im) x u : ℂ) * Complex.I := fun u => by
    have h1 := (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
    have h2 := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
    simp only [realDifferential]
    rw [show (fun y => (g y : ℂ).re) = Complex.reCLM ∘ fun y => (g y : ℂ) from rfl,
      show (fun y => (g y : ℂ).im) = Complex.imCLM ∘ fun y => (g y : ℂ) from rfl, h1, h2]
    exact (Complex.re_add_im _).symm
  have hlog : HasFDerivAt (fun z : ℂ => (Complex.log (z / (g x : ℂ))).im)
      (Complex.imCLM.comp ((g x : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ))) (g x : ℂ) := by
    have h1 : HasFDerivAt (fun z : ℂ => z * (g x : ℂ)⁻¹) ((g x : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ))
        (g x : ℂ) := (hasFDerivAt_id (𝕜 := ℝ) (g x : ℂ)).mul_const _
    have h2 := (Complex.hasStrictFDerivAt_log_real (x := (g x : ℂ) * (g x : ℂ)⁻¹)
      (by simp [Complex.one_mem_slitPlane])).hasFDerivAt.comp (g x : ℂ) h1
    simp only [Function.comp_def, mul_inv_cancel₀ (coe_ne_zero (g x)), inv_one, one_smul,
      ← div_eq_mul_inv] at h2
    exact Complex.imCLM.hasFDerivAt.comp _ h2
  have hP' : HasFDerivAt (fun t : ℝ => P (Complex.arg (g x) + t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv P (Complex.arg (g x))))
      ((Complex.log ((g x : ℂ) / (g x : ℂ))).im) := by
    simp only [div_self (coe_ne_zero (g x)), Complex.log_one, Complex.zero_im]
    have h := (hPs (Complex.arg (g x) + 0)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add (Complex.arg (g x)))
    simp only [add_zero, mul_one] at h
    exact h.hasFDerivAt
  rw [periodic_arg_eventuallyEq hP x]
  have h3 := (HasFDerivAt.comp (g := fun t : ℝ => P (Complex.arg (g x) + t))
    (f := fun z : ℂ => (Complex.log (z / (g x : ℂ))).im) (g x : ℂ) hP' hlog).hasMFDerivAt.comp x hd
  unfold realDifferential
  rw [show (fun y => P (Complex.arg (g x) + (Complex.log ((g y : ℂ) / (g x : ℂ))).im)) =
    ((fun t : ℝ => P (Complex.arg (g x) + t)) ∘ fun z : ℂ =>
      (Complex.log (z / (g x : ℂ))).im) ∘ fun y => (g y : ℂ) from rfl, h3.mfderiv]
  show ((g x : ℂ)⁻¹ * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun y => (g y : ℂ)) x X)).im *
    deriv P (Complex.arg (g x)) = _
  rw [hsplit, ← coe_inv, coe_inv_eq_conj]
  simp only [angularSpeed, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- The exponential of a smooth real function is smooth. -/
theorem contMDiff_exp_comp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) n f) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun y => (Circle.exp (f y) : ℂ) := by
  simp only [coe_exp]
  exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp hf

/-- The exponential of a real function turns at the speed of the function. -/
theorem angularSpeed_exp_comp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (x : M) (X : E) :
    angularSpeed I (fun y => Circle.exp (f y)) x X = realDifferential I f x X := by
  have hd := (hf x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have h1 := ((Real.hasDerivAt_cos (f x)).hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
  have h2 := ((Real.hasDerivAt_sin (f x)).hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv
  simp only [angularSpeed, coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [realDifferential]
  rw [show (fun y => Real.cos (f y)) = Real.cos ∘ f from rfl,
    show (fun y => Real.sin (f y)) = Real.sin ∘ f from rfl, h1, h2]
  show Real.cos (f x) * ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x X) * Real.cos (f x)) -
    Real.sin (f x) * ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x X) * -Real.sin (f x)) =
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x X)
  linear_combination (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x X) * Real.cos_sq_add_sin_sq (f x)

end Circle
