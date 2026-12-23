/-
The smoothed step on the circle.
-/
import Canon.Lemmas.Topology.Grid.Step
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Basic

/-!
# The smoothed step on the circle

The step of the line commutes with integer translations, so it descends to the circle, where it is
the identity turned by a real function of the point.  Hence composing a map to the circle with it
changes the map by a homotopy only, and keeps smoothness.  The step rises strictly in the windows.

## Main definitions

* `Circle.stepShift`, `Circle.stepMap`

## Main results

* `Circle.stepMap_exp`, `Circle.homotopic_stepMap_comp`, `Circle.contMDiff_stepMap_comp`
* `Topology.Grid.exists_hasDerivAt_step_pos`
-/

noncomputable section

open scoped Real ContDiff Manifold
open Set Filter Topology

namespace Topology.Grid

open Real (smoothTransition)

/-- The derivative of the step is positive inside the windows. -/
theorem exists_hasDerivAt_step_pos {w t : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) {k : ℤ}
    (ht : |t - k| < w) : ∃ d, 0 < d ∧ HasDerivAt (step w) d t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  set x := (t - k + w) / (2 * w) with hx
  have hx0 : 0 < x := div_pos (by linarith) (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hE : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hd := Real.smoothTransition.pos_denom x
  have hS : HasDerivAt smoothTransition
      (((x⁻¹) ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * ((x⁻¹) ^ 2 * expNegInvGlue x +
          ((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x) * (-1))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    (hE x).div ((hE x).add ((hE (1 - x)).comp x ((hasDerivAt_id x).const_sub 1))) hd.ne'
  have hpos : (0 : ℝ) < ((x⁻¹) ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * ((x⁻¹) ^ 2 * expNegInvGlue x +
          ((1 - x)⁻¹) ^ 2 * expNegInvGlue (1 - x) * (-1))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
    refine div_pos ?_ (pow_pos hd 2)
    have ha := expNegInvGlue.pos_of_pos hx0
    have hb := expNegInvGlue.pos_of_pos (sub_pos.2 hx1)
    have hab : 0 < expNegInvGlue x * expNegInvGlue (1 - x) * ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2) := by
      have := sub_pos.2 hx1
      positivity
    linarith
  have hcomp : HasDerivAt (fun s => (k : ℝ) - 1 / 2 + smoothTransition ((s - k + w) / (2 * w)))
      (_ * (1 / (2 * w))) t :=
    ((hS.comp t
      ((((hasDerivAt_id t).sub_const (k : ℝ)).add_const w).div_const (2 * w)))).const_add _
  refine ⟨_, mul_pos hpos (by positivity), hcomp.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 / 2 < t by linarith)
    (show t < k + 1 / 2 by linarith)] with s hs
  exact step_eq_transition hw hw' ⟨hs.1.le, hs.2.le⟩

end Topology.Grid

namespace Circle

open Topology.Grid (step contDiff_step step_add_intCast)

variable {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)

omit hw hw' in
/-- The shift of the step at a point of the circle does not depend on the chosen lift. -/
private theorem shift_arg (t : ℝ) :
    step w (Complex.arg (Circle.exp (2 * π * t)) / (2 * π)) -
      Complex.arg (Circle.exp (2 * π * t)) / (2 * π) = step w t - t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * t)))
  rw [show Complex.arg (Circle.exp (2 * π * t)) / (2 * π) = t + (m : ℝ) by rw [hm]; field_simp,
    step_add_intCast]
  ring

/-- How far the step moves a point of the circle, in turns. -/
def stepShift : C(Circle, ℝ) :=
  ⟨fun z => step w (Complex.arg z / (2 * π)) - Complex.arg z / (2 * π), by
    have hq : IsQuotientMap fun t : ℝ => Circle.exp (2 * π * t) :=
      (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).comp
        (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isQuotientMap
    rw [hq.continuous_iff]
    exact ((contDiff_step hw hw').continuous.sub continuous_id).congr fun t =>
      (shift_arg t).symm⟩

/-- The smoothed step on the circle. -/
def stepMap : C(Circle, Circle) :=
  ⟨fun z => z * Circle.exp (2 * π * stepShift hw hw' z), by fun_prop⟩

/-- The shift of the step on the circle is that on the line. -/
theorem stepShift_exp (t : ℝ) :
    stepShift hw hw' (Circle.exp (2 * π * t)) = step w t - t :=
  shift_arg t

/-- The step on the circle is the step on the line read modulo one. -/
theorem stepMap_exp (t : ℝ) :
    stepMap hw hw' (Circle.exp (2 * π * t)) = Circle.exp (2 * π * step w t) := by
  show _ * Circle.exp (2 * π * stepShift hw hw' _) = _
  rw [stepShift_exp, ← Circle.exp_add]
  ring_nf

/-- Composing with the step changes a map to the circle by a homotopy only. -/
theorem homotopic_stepMap_comp {N : Type*} [TopologicalSpace N] (g : C(N, Circle)) :
    ((stepMap hw hw').comp g).Homotopic g :=
  ⟨{  toFun := fun q => g q.2 * Circle.exp ((1 - (q.1 : ℝ)) * (2 * π * stepShift hw hw' (g q.2)))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [stepMap]
      map_one_left := fun x => by simp }⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth map to the circle stays smooth after the step. -/
theorem contMDiff_stepMap_comp {g : C(M, Circle)}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (stepMap hw hw' (g y) : ℂ) := by
  intro x
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp (2 * π * s) = g x :=
    ⟨Complex.arg (g x) / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  -- near the point the lift is an arcsine
  let h : M → ℝ := fun y =>
    (g x : ℂ).re * (g y : ℂ).im - (g x : ℂ).im * (g y : ℂ).re
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h :=
    (((g x : ℂ).re • Complex.imCLM - (g x : ℂ).im • Complex.reCLM).contDiff.contMDiff).comp hg
  have hhx : h x = 0 := by simp only [h]; ring
  have hF : ContDiffAt ℝ ∞ (fun t => Complex.exp
      ((2 * π * step w (s + Real.arcsin t / (2 * π)) : ℝ) * Complex.I)) (h x) := by
    have h1 : ContDiffAt ℝ ∞ Real.arcsin (h x) :=
      Real.contDiffAt_arcsin (by rw [hhx]; norm_num) (by rw [hhx]; norm_num)
    have h2 : ContDiffAt ℝ ∞ (fun t => 2 * π * step w (s + Real.arcsin t / (2 * π))) (h x) :=
      contDiffAt_const.mul ((contDiff_step hw hw').contDiffAt.comp _
        (contDiffAt_const.add (h1.div_const _)))
    exact Complex.contDiff_exp.contDiffAt.comp _
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h2).mul contDiffAt_const)
  refine (hF.contMDiffAt.comp x (hh x)).congr_of_eventuallyEq ?_
  have hnear : {z : Circle | 0 < ((z / g x : Circle) : ℂ).re} ∈ 𝓝 (g x) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_id.div' continuous_const)))).mem_nhds
      (show 0 < ((g x / g x : Circle) : ℂ).re by simp)
  filter_upwards [g.continuous.continuousAt.preimage_mem_nhds hnear] with y hy
  set a := Complex.arg (g y / g x : Circle) with ha
  have hy' : Circle.exp (2 * π * (s + a / (2 * π))) = g y := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity), Circle.exp_add, hs, ha, Circle.exp_arg]
    simp
  have hhy : h y = Real.sin a := by
    have : a = 2 * π * (s + a / (2 * π)) - 2 * π * s := by field_simp; ring
    rw [this, Real.sin_sub]
    simp only [h, ← hy', ← hs, coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hrange : |a| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (le_of_lt hy)
  show (stepMap hw hw' (g y) : ℂ) = Complex.exp _
  rw [← hy', stepMap_exp, coe_exp, hhy,
    Real.arcsin_sin (abs_le.1 hrange).1 (abs_le.1 hrange).2]

end Circle
