/-
The disc as a polarised manifold, and a function on the circle that is not smooth.
-/
import Canon.Bordism.TwoDim
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Bordism.OutEndBoundary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The disc as a polarised manifold

The disc, a bordism from the empty manifold to the circle, with its circle in the
`A`-representation.  On the circle the absolute value of the imaginary part is continuous and not
smooth.

## Main definitions

* `BVBFV.DiscModel.disc`: the disc.
* `BVBFV.DiscModel.absHeight`: the absolute value of the imaginary part on the circle.
-/

open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.DiscModel

open Manifold

/-- The disc with the circle in the `A`-representation. -/
def disc : PolarisedManifold 1 where
  M := BordismB.disc.carrier
  orientation := BordismB.disc.orientation
  N := BordismB.circle.carrier
  boundaryOrientation := BordismB.circle.orientation
  incl := BordismB.disc.outEnd
  smooth_incl := BordismB.disc.contMDiff_outEnd
  isBoundary := BordismB.isBoundary_outEnd_of_empty BordismB.disc
  aPart := Set.univ
  isClopen_aPart := isClopen_univ

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- The inclusion of the circle in the plane is smooth. -/
theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun x : Circle => (x : ℂ) := by
  exact contMDiff_coe_sphere

/-- The imaginary part on the circle. -/
def height (x : Circle) : ℝ :=
  (x : ℂ).im

/-- The imaginary part is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ height :=
  Complex.imCLM.contMDiff.comp contMDiff_coe_circle

/-- The absolute value of the imaginary part on the circle. -/
def absHeight (x : Circle) : ℝ :=
  |height x|

/-- It is continuous. -/
theorem continuous_absHeight : Continuous absHeight :=
  continuous_abs.comp contMDiff_height.continuous

/-- The imaginary part of `exp (i t)` is `sin t`. -/
theorem height_exp (t : ℝ) : height (Circle.exp t) = Real.sin t := by
  simp [height, Complex.exp_ofReal_mul_I_im]

/-- It is not smooth. -/
theorem not_contMDiff_absHeight : ¬ ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ absHeight := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t => |Real.sin t|) 0 := by
    have h0 := ((h.comp contMDiff_circleExp).contDiff.differentiable (by simp)).differentiableAt
      (x := (0 : ℝ))
    simpa [Function.comp_def, absHeight, height_exp] using h0
  have h2 : DifferentiableAt ℝ (fun x : ℝ => |Real.sin (Real.arcsin x)|) 0 :=
    DifferentiableAt.comp (g := fun t => |Real.sin t|) 0 (by simpa using h1)
      ((Real.hasDerivAt_arcsin (by norm_num) (by norm_num)).differentiableAt)
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with x hx
  simp only [Real.sin_arcsin hx.1.le hx.2.le]

end BVBFV.DiscModel

end
