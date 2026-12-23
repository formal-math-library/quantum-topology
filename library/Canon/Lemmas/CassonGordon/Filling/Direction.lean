/-
The direction of a non-zero complex number as a point of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The direction of a complex number

The direction `Complex.circleArg w = exp (i arg w)` of a complex number is defined for every `w`
and is multiplicative and smooth off zero.

## Main definitions and results

* `Complex.circleArg`: the direction.
* `Complex.contMDiffAt_circleArg`: it is smooth off zero.
* `Complex.circleArg_eq_mul_exp`: two functions which are never opposite differ by the exponential
  of the argument of their quotient.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Complex

/-- The direction of a complex number. -/
def circleArg (w : ℂ) : Circle := Circle.exp w.arg

/-- The direction of a non-zero number is the number over its norm. -/
theorem coe_circleArg {w : ℂ} (hw : w ≠ 0) : (circleArg w : ℂ) = w / ‖w‖ := by
  rw [eq_div_iff (by simp [hw]), circleArg, Circle.coe_exp, mul_comm]
  exact norm_mul_exp_arg_mul_I w

/-- A number is its norm times its direction. -/
theorem norm_mul_circleArg (w : ℂ) : (‖w‖ : ℂ) * circleArg w = w := by
  rw [circleArg, Circle.coe_exp]
  exact norm_mul_exp_arg_mul_I w

/-- The direction of a point of the circle is the point. -/
theorem circleArg_coe (z : Circle) : circleArg z = z :=
  Circle.exp_arg z

/-- The direction of a product is the product of the directions. -/
theorem circleArg_mul {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    circleArg (v * w) = circleArg v * circleArg w := by
  apply Circle.coe_injective
  rw [Circle.coe_mul, coe_circleArg (mul_ne_zero hv hw), coe_circleArg hv, coe_circleArg hw,
    norm_mul, div_mul_div_comm, ofReal_mul]

/-- A positive factor does not change the direction. -/
theorem circleArg_ofReal_mul {r : ℝ} (hr : 0 < r) (w : ℂ) : circleArg (r * w) = circleArg w := by
  rw [circleArg, arg_real_mul w hr, circleArg]

/-- The direction of a positive multiple of a point of the circle is the point. -/
theorem circleArg_ofReal_mul_coe {r : ℝ} (hr : 0 < r) (z : Circle) :
    circleArg (r * (z : ℂ)) = z := by
  rw [circleArg_ofReal_mul hr, circleArg_coe]

/-- The direction of an integral power. -/
theorem circleArg_zpow {w : ℂ} (hw : w ≠ 0) (n : ℤ) : circleArg (w ^ n) = circleArg w ^ n := by
  induction n using Int.induction_on with
  | zero => simp [circleArg]
  | succ k ih => rw [zpow_add_one₀ hw, circleArg_mul (zpow_ne_zero _ hw) hw, ih, zpow_add_one]
  | pred k ih =>
    have h := congrArg (· * (circleArg w)⁻¹) ih
    have h' : circleArg (w ^ (-(k : ℤ))) = circleArg (w ^ (-(k : ℤ) - 1)) * circleArg w := by
      rw [← circleArg_mul (zpow_ne_zero _ hw) hw, ← zpow_add_one₀ hw, sub_add_cancel]
    rw [h', mul_inv_cancel_right] at h
    rw [h, zpow_sub_one]

/-- The direction of a product over a finite set. -/
theorem circleArg_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    circleArg (∏ i ∈ s, f i) = ∏ i ∈ s, circleArg (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [circleArg]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, circleArg_mul (hf a (Finset.mem_cons_self a s))
      (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

/-- The direction of an exponential. -/
theorem circleArg_exp (w : ℂ) : circleArg (exp w) = Circle.exp w.im := by
  apply Circle.coe_injective
  rw [coe_circleArg (exp_ne_zero w), Circle.coe_exp, norm_exp, ofReal_exp, ← exp_sub]
  congr 1
  apply Complex.ext <;> simp

/-- If `g` is never a non-positive multiple of `f`, their directions differ by the exponential
of the argument of the quotient. -/
theorem circleArg_eq_mul_exp {f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    circleArg g = circleArg f * Circle.exp (g / f).arg := by
  show _ = circleArg f * circleArg (g / f)
  rw [← circleArg_mul hf (div_ne_zero hg hf), mul_div_cancel₀ g hf]

/-- The argument is smooth on the slit plane. -/
theorem contDiffAt_arg {w : ℂ} (hw : w ∈ slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n arg w := by
  have h := (contDiffAt_log hw (n := n)).restrict_scalars ℝ
  have h' : ContDiffAt ℝ n (fun z => (log z).im) w := imCLM.contDiff.contDiffAt.comp w h
  simpa only [log_im] using h'

/-- The direction is smooth off zero. -/
theorem contMDiffAt_circleArg {w : ℂ} (hw : w ≠ 0) {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) n circleArg w := by
  have h1 : ContDiffAt ℝ n (fun v => w.arg + (v / w).arg) w := by
    refine contDiffAt_const.add ?_
    have : w / w ∈ slitPlane := by simp [hw]
    exact (contDiffAt_arg this).comp w (f := fun v : ℂ => v / w) (contDiffAt_id.div_const w)
  have h2 := (contMDiff_circleExp (m := n)).contMDiffAt.comp w h1.contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  show circleArg v = Circle.exp (w.arg + (v / w).arg)
  rw [Circle.exp_add]
  exact circleArg_eq_mul_exp hw hv

/-- The direction is continuous off zero. -/
theorem continuousAt_circleArg {w : ℂ} (hw : w ≠ 0) : ContinuousAt circleArg w :=
  (contMDiffAt_circleArg hw (n := 0)).continuousAt

end Complex
