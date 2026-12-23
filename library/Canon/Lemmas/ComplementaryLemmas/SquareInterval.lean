import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The square map of the unit interval

The map `t ↦ t²` of the interval `[0, 1]`, a manifold with boundary, is a smooth embedding of
topological spaces, but its differential vanishes at the boundary point `0`.

## Main result

* `ComplementaryLemmas.mfderiv_sq_Icc_zero`: the differential at `0`.
-/

open scoped Manifold

namespace ComplementaryLemmas

/-- The differential of the square map of the interval `[0, 1]` vanishes at `0`. -/
theorem mfderiv_sq_Icc_zero :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ 2) 0 = 0 := by
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) 0 :=
    (contMDiff_subtypeVal_Icc (0 : Set.Icc (0 : ℝ) 1)).mdifferentiableAt one_ne_zero
  have h : fderiv ℝ (fun t : ℝ => t ^ 2) 0 = 0 := by
    ext
    simp
  refine ContinuousLinearMap.ext fun v => (mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
    (0 : Set.Icc (0 : ℝ) 1) (g := fun t : ℝ => t ^ 2) (differentiableAt_pow 2).mdifferentiableAt
    hv v).trans ?_
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L _) (mfderiv_eq_fderiv.trans h)

end ComplementaryLemmas
