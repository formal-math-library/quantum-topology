/-
Derivatives along a convex set.
-/
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Derivatives along a convex set

The derivative of a function at a point of a convex set, in the directions along the set, is
determined by the values of the function on the set near the point.

## Main result

* `fderiv_eq_of_eventuallyEq_convex`: two functions that agree on a convex set near a point have the
  same derivatives along it.
-/

open Set Topology

/-- Two functions that agree on a convex set near one of its points have the same derivatives there
along the set. -/
theorem fderiv_eq_of_eventuallyEq_convex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : Convex ℝ s) {f g : E → F} {x : E}
    (hx : x ∈ s) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : f =ᶠ[𝓝[s] x] g)
    {v : E} (hv : v ∈ vectorSpan ℝ s) : fderiv ℝ f x v = fderiv ℝ g x v := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx] at hv
  refine LinearMap.eqOn_span (f := (fderiv ℝ f x).toLinearMap) (g := (fderiv ℝ g x).toLinearMap) ?_
    hv
  rintro _ ⟨y, hy, rfl⟩
  exact hf.hasFDerivAt.hasFDerivWithinAt.unique_on
    (hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hx))
    (mem_tangentConeAt_of_segment_subset (hs.segment_subset hx hy))
