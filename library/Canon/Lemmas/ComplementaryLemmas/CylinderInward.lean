/-
Inward vectors at the end of a cylinder.
-/
import Canon.Lemmas.ComplementaryLemmas.CylinderHeight
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Nonnegativity of the manifold derivative

This file contains lemmas only.
-/

noncomputable section

open Set Function Manifold MulOpposite Bundle
open scoped ContDiff HnManifold Topology

universe u

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} [NeZero n]

namespace ComplementaryLemmas

omit [NeZero n] in
/-- A composite of two derivatives is odd. -/
theorem apply_apply_neg (a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    a (b (-v)) = -a (b v) := by
  rw [map_neg, map_neg]

/-- Along an inward vector a function does not decrease at a local minimum. -/
theorem mfderiv_nonneg_of_eventually_le {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] {f : W → ℝ} {x : W}
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) f x) (hx : ∀ᶠ z in 𝓝 x, f x ≤ f z)
    (v : TangentSpace (𝓡∂ n) x) (hv : 0 ≤ WithLp.ofLp v 0) :
    (0 : ℝ) ≤ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x v := by
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, ℝ) x f) (range (𝓡∂ n))
      (extChartAt (𝓡∂ n) x x) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ n) x).tendsto
    rw [extChartAt_to_inv] at h
    refine (h.eventually hx).filter_mono nhdsWithin_le_nhds |>.mono fun z hz ↦ ?_
    change f ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x)) ≤
      f ((extChartAt (𝓡∂ n) x).symm z)
    rwa [extChartAt_to_inv]
  refine hmin.hasFDerivWithinAt_nonneg hf.hasMFDerivAt.2 ?_
  have hc : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := mem_range_self _
  refine mem_posTangentConeAt_of_segment_subset ((𝓡∂ n).convex_range.segment_subset hc ?_)
  rw [range_modelWithCornersEuclideanHalfSpace] at hc ⊢
  exact add_nonneg hc hv

end ComplementaryLemmas
