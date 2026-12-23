/-
Slices over which a map is the standard three-fold covering, and smooth curves as sets.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Standard
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Standard slices and sets of smooth curves

Near the segment from `z = -2` to `z = 2` at one angle the standard covering has three sheets
folded along two strands; a map that is the standard covering there admits Montesinos' move, which
joins the two strands crosswise.

## Main definitions

* `BranchedCover.segmentSlab θ δ`: the points `(w, φ)` with `|φ - θ| < δ` and `w` within `δ` of
  the segment `[-2, 2]`.
* `BranchedCover.IsStandardSlice p K θ δ`: over that slab `p` is the standard covering.
* `BranchedCover.IsSmoothCurves I K`: a compact set that is locally a regular arc.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

/-- The points `(w, φ)` with `|φ - θ| < δ` and `w` within `δ` of the segment `[-2, 2]`. -/
def segmentSlab (θ δ : ℝ) : Set (ℂ × ℝ) :=
  thickening δ (Complex.ofReal '' Icc (-2) 2) ×ˢ Ioo (θ - δ) (θ + δ)

/-- Over the slab at the angle `θ` the map `p` is the standard covering and `K` the standard
branch set: the preimage of the slab is parametrized by that of the standard covering. -/
structure IsStandardSlice {M : Type*} [TopologicalSpace M]
    (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (θ δ : ℝ) :
    Prop where
  pos : 0 < δ
  lt_pi : δ < Real.pi
  branch : K ∩ axisPoint '' segmentSlab θ δ = cubicBranch ∩ axisPoint '' segmentSlab θ δ
  exists_param : ∃ j : ((fun q : ℂ × ℝ => (cubic q.1, q.2)) ⁻¹' segmentSlab θ δ : Set _) → M,
    Topology.IsOpenEmbedding j ∧ range j = p ⁻¹' (axisPoint '' segmentSlab θ δ) ∧
      ∀ q, p (j q) = axisPoint (cubic q.1.1, q.1.2)

/-- The set `K` is compact and near each of its points is a regular smooth arc, embedded together
with its ends (so no end of the arc returns to it). -/
structure IsSmoothCurves {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
    (K : Set X) : Prop where
  isCompact : IsCompact K
  exists_arc : ∀ y ∈ K, ∃ (U : Set X) (γ : ℝ → X), IsOpen U ∧ y ∈ U ∧
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      InjOn γ (Icc (-1) 1) ∧ γ '' Ioo (-1) 1 = K ∩ U

end BranchedCover
