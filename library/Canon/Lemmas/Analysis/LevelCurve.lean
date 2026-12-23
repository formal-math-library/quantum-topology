/-
Curves in the level sets of a differentiable map.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# Curves in level sets

At a point where the derivative of a map to a finite-dimensional space is onto, the vectors killed
by the derivative are the velocities of the curves in the level set.

## Main result

* `ContDiffAt.exists_curve_of_fderiv_eq_zero`
-/

open Filter Topology

noncomputable section

/-- A vector killed by the derivative at a regular point is the velocity of a curve in the level. -/
theorem ContDiffAt.exists_curve_of_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {x w : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hn : n ≠ 0) (hs : Function.Surjective (fderiv ℝ f x)) (hw : fderiv ℝ f x w = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ w 0 ∧ ∀ᶠ r in 𝓝 0, f (γ r) = f x := by
  have h := hf.hasStrictFDerivAt hn
  have hr : (fderiv ℝ f x).range = ⊤ := LinearMap.range_eq_top.2 hs
  let w' : (fderiv ℝ f x).ker := ⟨w, hw⟩
  have h0 : (0 : ℝ) • w' = 0 := zero_smul ℝ w'
  refine ⟨fun r => h.implicitFunction f (fderiv ℝ f x) hr (f x) (r • w'), ?_, ?_, ?_⟩
  · exact (congrArg _ h0).trans (h.implicitFunction_apply_image hr)
  · exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h.to_implicitFunction hr).hasFDerivAt
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w') h0.symm
  · have h1 : Continuous fun r : ℝ => (f x, r • w') := by fun_prop
    exact (h1.tendsto' 0 (f x, 0) (by rw [h0])).eventually (h.map_implicitFunction_eq hr)
