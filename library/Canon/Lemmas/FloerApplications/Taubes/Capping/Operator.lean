/-
The operator of an end, in the frame of a capping plane, is a Cauchy-Riemann operator on the plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.Capping.Frame
import Canon.Lemmas.FloerApplications.Taubes.Capping.Plane
import Canon.Lemmas.FloerApplications.Taubes.Frames.TurnedLoop
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderSpace
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Injective

/-!
# The operator of a capping plane

Let the potential `V` on the cylinder be the real function `σ` for `s ≤ -1` and the loop `S` for
`s ≥ 0`.  In the frame `cappingFrame σ k` the operator `∂ₛ + i ∂ₜ + V` has no term of order zero for
`s < -1`.  So it is a Cauchy-Riemann operator on the plane, and on the end it is the operator of the
loop `S` in a frame that turns `k` times.

## Main definition

* `FarFloer.Taubes.planePotential V u`: the term of order zero on the plane.

## Main results

* `FarFloer.Taubes.contDiff_planePotential`: it is smooth.
* `FarFloer.Taubes.pullbackTarget_planePotential_of_pos`: the end.
* `FarFloer.Taubes.cylinderOperator_frame`: the operator on the plane.
-/

open Complex GaugeAnalysis Topology
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

open HyperboloidPlane

variable {V : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ} {σ : ℝ → ℝ} {u : CylinderField} {k : ℤ}
  {s : ℝ}

/-- The value at `v` of the term of order zero of the operator `∂ₛ + i ∂ₜ + V` in the frame `u`. -/
def frameTerm (V : ℝ → ℝ → ℂ →L[ℝ] ℂ) (u : CylinderField) (v : ℂ) : CylinderField := fun s t =>
  (u s t)⁻¹ * (dbarField u s t * v + V s t (u s t * v))

/-- The term of order zero on the plane. -/
def planePotential (V : ℝ → ℝ → ℂ →L[ℝ] ℂ) (u : CylinderField) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (planeTarget (frameTerm V u 1) w) +
    imCLM.smulRight (planeTarget (frameTerm V u I) w)

theorem isPeriodicField_frameTerm (hV : IsSwitched V S σ) (hu : IsPeriodicField u)
    (h0 : ∀ s t, u s t ≠ 0) (v : ℂ) : IsPeriodicField (frameTerm V u v) := by
  have h1 := hu.dbarField
  refine ⟨(hu.smooth.inv fun q => h0 q.1 q.2).mul ((h1.smooth.mul contDiff_const).add
    (hV.smooth.clm_apply (hu.smooth.mul contDiff_const))), fun s t => ?_⟩
  simp only [frameTerm, hu.periodic s t, h1.periodic s t, hV.periodic s t]

/-- The operator in the frame. -/
theorem cylinderOperator_mul (hu : IsPeriodicField u) (h0 : ∀ s t, u s t ≠ 0) {f : CylinderField}
    (hf : IsPeriodicField f) (s t : ℝ) : cylinderOperator V (fun s t => u s t * f s t) s t =
      u s t * (dbarField f s t + frameTerm V u (f s t) s t) := by
  rw [cylinderOperator_eq_dbarField, dbarField_mul (hu.hasDerivAt_fst s t).differentiableAt
    (hu.hasDerivAt_snd s t).differentiableAt (hf.hasDerivAt_fst s t).differentiableAt
    (hf.hasDerivAt_snd s t).differentiableAt, frameTerm, mul_add, mul_inv_cancel_left₀ (h0 s t)]
  ring

/-- The term of order zero in the frame of a solution. -/
theorem frameTerm_of_lt (hV : IsSwitched V S σ) (hs : s < -1) (t : ℝ) (v : ℂ) :
    frameTerm V (cappingFrame σ k) v s t = 0 := by
  have h1 : dbarField (cappingFrame σ k) s t = dbarField (leftMode σ k) s t := by
    have h2 : (fun s => cappingFrame σ k s t) =ᶠ[𝓝 s] fun s => leftMode σ k s t := by
      filter_upwards [Iio_mem_nhds hs] with s hs using cappingFrame_of_le (le_of_lt hs) t
    rw [dbarField, dbarField, timeDerivative, timeDerivative, h2.deriv_eq, circleDerivative,
      circleDerivative, funext (cappingFrame_of_le hs.le)]
  rw [frameTerm, h1, dbarField_leftMode (contDiff_of_isSwitched hV).1.continuous, hV.neg s hs.le,
    cappingFrame_of_le hs.le]
  simp
  ring_nf
  simp

/-- The term of order zero in a frame that turns. -/
theorem frameTerm_of_pos (hV : IsSwitched V S σ) (hs : 0 < s) (t : ℝ) (v : ℂ) :
    frameTerm V (cappingFrame σ k) v s t = turnedLoop k S t v := by
  have h1 : dbarField (cappingFrame σ k) s t = -(2 * Real.pi * k : ℝ) * character k t := by
    have h2 : (fun s => cappingFrame σ k s t) =ᶠ[𝓝 s] fun s => character k t := by
      filter_upwards [Ioi_mem_nhds hs] with s hs using cappingFrame_of_nonneg (le_of_lt hs) t
    rw [dbarField, timeDerivative, h2.deriv_eq, deriv_const, circleDerivative,
      funext (cappingFrame_of_nonneg hs.le), (hasDerivAt_character k t).deriv]
    linear_combination (2 * Real.pi * k : ℝ) * character k t * I_mul_I
  have h3 : character k t = exp (2 * Real.pi * k * t * I) := by simp [character]
  rw [frameTerm, h1, hV.pos s hs.le, cappingFrame_of_nonneg hs.le, turnedLoop_apply, h3, exp_neg]
  have h4 := exp_ne_zero (2 * Real.pi * k * t * I)
  field_simp
  ring

variable (hV : IsSwitched V S σ) (k)
include hV

theorem IsSwitched.isPeriodicField : IsPeriodicField (cappingFrame σ k) :=
  isPeriodicField_cappingFrame (contDiff_of_isSwitched hV).1 (contDiff_of_isSwitched hV).2 k

theorem contDiff_planePotential : ContDiff ℝ ∞ (planePotential V (cappingFrame σ k)) := by
  have h1 (v : ℂ) : ContDiff ℝ ∞ (planeTarget (frameTerm V (cappingFrame σ k) v)) :=
    contDiff_planeTarget (isPeriodicField_frameTerm hV (hV.isPeriodicField k)
      (cappingFrame_ne_zero σ k) v) fun s hs t => frameTerm_of_lt hV hs t v
  exact (contDiff_const.smulRight (h1 1)).add (contDiff_const.smulRight (h1 I))

/-- The term of order zero on the plane, read on the cylinder. -/
theorem pullbackTarget_planePotential (v : ℂ) :
    pullbackTarget (fun w => planePotential V (cappingFrame σ k) w v) =
      frameTerm V (cappingFrame σ k) v := by
  have h1 (v : ℂ) := pullbackTarget_planeTarget (isPeriodicField_frameTerm hV
    (hV.isPeriodicField k) (cappingFrame_ne_zero σ k) v)
  have h2 : (fun w => planePotential V (cappingFrame σ k) w v) =
      v.re • planeTarget (frameTerm V (cappingFrame σ k) 1) +
        v.im • planeTarget (frameTerm V (cappingFrame σ k) I) := rfl
  rw [h2, pullbackTarget_add, pullbackTarget_smul, pullbackTarget_smul, h1, h1]
  funext s t
  have h3 (v : ℂ) : V s t (cappingFrame σ k s t * v) =
      v.re • V s t (cappingFrame σ k s t * 1) + v.im • V s t (cappingFrame σ k s t * I) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    conv_lhs => rw [← re_add_im v]
    simp only [real_smul]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, frameTerm, h3 v, real_smul]
  linear_combination (cappingFrame σ k s t)⁻¹ * dbarField (cappingFrame σ k) s t * re_add_im v

/-- **The end** of the operator on the plane. -/
theorem pullbackTarget_planePotential_of_pos (hs : 0 < s) (t : ℝ) (v : ℂ) :
    pullbackTarget (fun w => planePotential V (cappingFrame σ k) w v) s t = turnedLoop k S t v := by
  rw [pullbackTarget_planePotential k hV, frameTerm_of_pos hV hs]

/-- **The operator on the plane**, read on the cylinder in the frame. -/
theorem cylinderOperator_frame {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) :
    cylinderOperator V (fun s t => cappingFrame σ k s t * pullback h s t) = fun s t =>
      cappingFrame σ k s t *
        pullbackTarget (planeOperator (planePotential V (cappingFrame σ k)) h) s t := by
  funext s t
  have h1 := congrFun₂ (pullbackTarget_planePotential k hV (pullback h s t)) s t
  rw [cylinderOperator_mul (hV.isPeriodicField k) (cappingFrame_ne_zero σ k)
    (isPeriodicField_pullback hh), dbarField_pullback hh, ← h1]
  simp only [pullback, pullbackTarget, planeOperator]
  ring

end FarFloer.Taubes
