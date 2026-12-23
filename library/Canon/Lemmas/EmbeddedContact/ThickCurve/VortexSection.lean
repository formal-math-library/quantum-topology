/-
Sections of line bundles that are nearly holomorphic and have length one away from their zeros.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vortex sections

The first part of a solution of the Seiberg-Witten equations with a large perturbation `r` is a
section of a complex line bundle. In a chart it is a complex function `w`, and its connection is
given by a one-form `A`. The bounds of the theory say that `w` is nearly holomorphic, that the
curvature is nearly negative on complex lines, and that it is large where `w` is small.

The zeros of a section are described by a closed two-form that vanishes where the section is long.
Its integrals over discs are the winding numbers of the section along their boundaries.

## Main definitions

* `EmbeddedContact.IsVortexSection`: these bounds.
* `EmbeddedContact.windingForm w A`: the two-form.
-/

open Complex Metric
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

/-- The curvature `dA` of the connection `d + i A`. -/
def connectionCurvature (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p x y : ℂ × ℂ) : ℝ :=
  fderiv ℝ A p x y - fderiv ℝ A p y x

/-- The covariant derivative of `w` along `x` for the connection `d + i A`. -/
def covariantDeriv (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (w : ℂ × ℂ → ℂ) (p x : ℂ × ℂ) : ℂ :=
  fderiv ℝ w p x + I * A p x * w p

/-- The section `w` of a line bundle with the connection `d + i A` is nearly holomorphic for `J`.
Its length is at least `√3 / 2` at points that are far from its zeros in terms of `1 / √r`. The
curvature `dA` is large where `w` is small, and nearly negative on complex lines. -/
structure IsVortexSection (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r : ℝ) (U : Set (ℂ × ℂ))
    (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w U
  contDiffOn_form : ContDiffOn ℝ ∞ A U
  norm_le (p : ℂ × ℂ) (hp : p ∈ U) : ‖w p‖ ≤ 2
  norm_covariantDeriv_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p x‖ ≤ K * √r * ‖x‖
  norm_sub_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p (J p x) - I * covariantDeriv A w p x‖ ≤ K * ‖x‖
  abs_curvature_le (p : ℂ × ℂ) (hp : p ∈ U) (x y : ℂ × ℂ) :
    |connectionCurvature A p x y| ≤ K * r * ‖x‖ * ‖y‖
  curvature_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) :
    connectionCurvature A p x (J p x) ≤ K * √r * ‖x‖ ^ 2
  abs_curvature_sub_le (p : ℂ × ℂ) (hp : p ∈ U) (x y : ℂ × ℂ) :
    |connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y| ≤ K * √r * ‖x‖ * ‖y‖
  le_neg_curvature (p : ℂ × ℂ) (hp : p ∈ U) : r * (1 - ‖w p‖ ^ 2) ≤ K * (K * √r -
    connectionCurvature A p (1, 0) (J p (1, 0)) - connectionCurvature A p (0, 1) (J p (0, 1)))
  exists_norm_sq_lt (p : ℂ × ℂ) (hp : closedBall p (K / √r) ⊆ U) (hw : ‖w p‖ ^ 2 < 3 / 4) :
    ∃ q ∈ closedBall p (K / √r), ‖w q‖ ^ 2 < 1 / 2

/-- The function `1 / t` for `3 / 4 ≤ t`, cut off smoothly, so that it is zero for `t ≤ 5 / 8`. -/
def cutInverse (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 5) / t

/-- The closed two-form of the zeros of the section `w` of a line bundle with the connection
`d + i A`. It is the exterior derivative of `(Im (conj w D w) / |w|² - A) / 2 π`, cut off near the
zeros. -/
def windingForm (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) :
    (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • extDeriv (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ
    (0 : Fin 1) (cutInverse (‖w q‖ ^ 2) • imCLM.comp (conj (w q) •
      (fderiv ℝ w q + (I * w q) • ofRealCLM.comp (A q))) - A q)) p

end EmbeddedContact
