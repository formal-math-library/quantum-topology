/-
The points of a graph circle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame

/-!
# The points of a graph circle

## Main results

* `FloerAnalysis.Surgery.range_graphCircle`: the points of a graph circle.
* `FloerAnalysis.Isotopy.IsBand.periodic_graph`: a graph in a band repeats with the period.
* `FloerAnalysis.Isotopy.IsBand.isSmoothEmbedding_graph`: a thin periodic graph in a band is an
  embedded circle.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

variable {S : Type*}

/-- The points of a graph circle. -/
theorem range_graphCircle {G : ℝ × ℝ → S} {h : ℝ → ℝ}
    (hper : Periodic (fun s => G (s, h s)) (2 * Real.pi)) :
    range (graphCircle G h) = range fun s => G (s, h s) := by
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨_, rfl⟩) (range_subset_iff.2 fun s => ?_)
  exact ⟨Circle.exp s, circleDescent_exp hper s⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A graph in a band repeats with the period. -/
theorem _root_.FloerAnalysis.Isotopy.IsBand.periodic_graph {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ}
    (hper : Periodic h (2 * Real.pi)) : Periodic (fun s => G (s, h s)) (2 * Real.pi) :=
  fun s => by simp only [hper s, hG.periodic]

/-- A thin periodic graph in a band is an embedded circle. -/
theorem _root_.FloerAnalysis.Isotopy.IsBand.isSmoothEmbedding_graph [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hper : Periodic h (2 * Real.pi)) (hsmall : ∀ s, |h s| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G h) :=
  isSmoothEmbedding_graphCircle hh (fun s => hG.isLocalDiffeomorphAt _ (hsmall s))
    (hG.periodic_graph hper) fun s u e => (hG.injective _ _ (hsmall s) (hsmall u) e).2

end FloerAnalysis.Surgery
