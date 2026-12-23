/-
The second derivative applied to vectors.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The second derivative applied to vectors

For a smooth map `φ` into a normed space, the continuity and the derivatives of the first two
derivatives of `φ` applied to vectors. Stated for an arbitrary codomain, so that they apply to
maps into spaces of multilinear forms without nested norm instances.

* `SecondDerivative.continuousOn_fderiv_apply`
* `SecondDerivative.continuousOn_fderiv_fderiv_apply`
* `SecondDerivative.hasDerivAt_fderiv_apply`
* `SecondDerivative.hasFDerivAt_fderiv_apply`
-/

open Set
open scoped ContDiff

namespace SecondDerivative

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {U : Set E} {y : E}

/-- The first derivative along a continuous family of points, applied to a continuous family of
vectors, is continuous. -/
theorem continuousOn_fderiv_apply (hφ : ContDiffOn ℝ ∞ φ U) (hU : IsOpen U) {V v : X → E}
    {K : Set X} (hV : ContinuousOn V K) (hm : MapsTo V K U) (hv : ContinuousOn v K) :
    ContinuousOn (fun p => fderiv ℝ φ (V p) (v p)) K :=
  ((hφ.continuousOn_fderiv_of_isOpen hU (by simp)).comp hV hm).clm_apply hv

/-- The second derivative along a continuous family of points, applied to continuous families of
vectors, is continuous. -/
theorem continuousOn_fderiv_fderiv_apply (hφ : ContDiffOn ℝ ∞ φ U) (hU : IsOpen U)
    {V v w : X → E} {K : Set X} (hV : ContinuousOn V K) (hm : MapsTo V K U)
    (hv : ContinuousOn v K) (hw : ContinuousOn w K) :
    ContinuousOn (fun p => fderiv ℝ (fderiv ℝ φ) (V p) (v p) (w p)) K :=
  (continuousOn_fderiv_apply (hφ.fderiv_of_isOpen hU (by simp)) hU hV hm hv).clm_apply hw

/-- The derivative of the first derivative applied to a moving vector along a curve. -/
theorem hasDerivAt_fderiv_apply {V v : ℝ → E} {V' v' : E} {s : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ (V s)) (hV : HasDerivAt V V' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => fderiv ℝ φ (V r) (v r))
      (fderiv ℝ (fderiv ℝ φ) (V s) V' (v s) + fderiv ℝ φ (V s) v') s :=
  (((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s hV).clm_apply hv

/-- The derivative of the first derivative applied to a fixed vector. -/
theorem hasFDerivAt_fderiv_apply (hφ : ContDiffAt ℝ ∞ φ y) (v : E) :
    HasFDerivAt (fun z => fderiv ℝ φ z v) ((fderiv ℝ (fderiv ℝ φ) y).flip v) y := by
  simpa using ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v y)

end SecondDerivative
