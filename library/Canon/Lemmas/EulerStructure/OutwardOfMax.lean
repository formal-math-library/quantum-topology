/-
Outward vectors told by a function with a maximum on the boundary.
-/
import Canon.EulerStructure.RelativeVectorField
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Outward vectors told by a local maximum

## Main result

* `SmoothEulerStructure.isOutward_of_isLocalMax`: vectors that increase a function with a local
  maximum point outward.
-/

open Set Filter Topology
open scoped Manifold

namespace SmoothEulerStructure

/-- A tangent vector in whose direction a function with a local maximum increases points outward. -/
theorem isOutward_of_isLocalMax {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace m) W] {f : W → ℝ} {p : W}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} (hf : HasMFDerivAt (𝓡∂ m) 𝓘(ℝ, ℝ) f p L)
    (hmax : IsLocalMax f p) {v : EuclideanSpace ℝ (Fin m)} (hv : 0 < L v) :
    IsOutward (𝓡∂ m) p v := by
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt (𝓡∂ m) p).symm) L (range (𝓡∂ m))
      (extChartAt (𝓡∂ m) p p) := hf.2
  have h2 : IsLocalMaxOn (f ∘ (extChartAt (𝓡∂ m) p).symm) (range (𝓡∂ m))
      (extChartAt (𝓡∂ m) p p) := by
    have h3 := hmax
    rw [IsLocalMax, IsMaxFilter, ← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ m) p,
      eventually_map] at h3
    exact h3.mono fun y hy => by
      rwa [Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
  have h0 : extChartAt (𝓡∂ m) p p ∈ range (𝓡∂ m) :=
    extChartAt_target_subset_range (I := 𝓡∂ m) p (mem_extChartAt_target p)
  rw [range_modelWithCornersEuclideanHalfSpace] at h0 h1 h2
  have hneg : v 0 < 0 := by
    by_contra h
    refine hv.not_ge (h2.hasFDerivWithinAt_nonpos h1 (mem_posTangentConeAt_of_segment_subset ?_))
    rintro _ ⟨a, b, -, hb, hab, rfl⟩
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
    exact add_nonneg h0 (mul_nonneg hb (not_lt.1 h))
  rw [IsOutward, interior_range_modelWithCornersEuclideanHalfSpace]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h4 := mul_pos_of_neg_of_neg hneg (neg_lt_zero.2 (mem_Ioi.1 ht))
  change 0 < extChartAt (𝓡∂ m) p p 0 - t * v 0
  have h5 : 0 ≤ extChartAt (𝓡∂ m) p p 0 := h0
  linarith

end SmoothEulerStructure
