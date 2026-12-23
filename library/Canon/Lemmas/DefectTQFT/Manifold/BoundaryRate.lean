/-
The differential of a regular equation of the boundary at boundary points.
-/
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio

/-!
# A regular equation of the boundary grows inwards

At a boundary point the differential of a nonnegative regular equation of the boundary is a
positive multiple of the first coordinate of the preferred chart.

## Main results

* `Manifold.HalfSpace.mfderiv_pos_of_coord_pos`: it is positive on inward vectors.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- A regular equation of the boundary has a positive differential on inward vectors. -/
theorem mfderiv_pos_of_coord_pos {h : M → ℝ} (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h)
    (hnn : ∀ y, 0 ≤ h y) (hzero : ∀ y, (𝓡∂ n).IsBoundaryPoint y → h y = 0) {x : M}
    (hx : (𝓡∂ n).IsBoundaryPoint x) (hreg : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) (hv : 0 < v 0) :
    (0 : ℝ) < NormedSpace.fromTangentSpace (h x) (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x v) := by
  obtain ⟨ε, hε, G, hG, hGy⟩ := exists_halfBall_eq_coord_mul hx hs hnn hzero hreg
  set φ := extChartAt (𝓡∂ n) x with hφ
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y 0} ∩ ball (φ x) ε with hK
  have hp : φ x 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  have hxK : φ x ∈ K := ⟨hp.ge, mem_ball_self hε⟩
  have hd : UniqueDiffWithinAt ℝ K (φ x) := by
    have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ n) ∩ ball (φ x) ε) (φ x) :=
      ((𝓡∂ n).uniqueDiffWithinAt_image).inter (ball_mem_nhds _ hε)
    rwa [range_modelWithCornersEuclideanHalfSpace] at hu
  have hprod := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.hasFDerivWithinAt
    (s := K) (x := φ x)).mul ((hG.differentiableOn (by simp)) _ hxK).hasFDerivWithinAt
  rw [MDifferentiableAt.mfderiv (hs.mdifferentiableAt (by simp))]
  show 0 < fderivWithin ℝ (h ∘ φ.symm) (range (𝓡∂ n)) (φ x) v
  rw [← fderivWithin_inter (t := ball (φ x) ε) (ball_mem_nhds _ hε),
    range_modelWithCornersEuclideanHalfSpace]
  change 0 < fderivWithin ℝ (h ∘ φ.symm) K (φ x) v
  rw [(HasFDerivWithinAt.congr hprod (f₁ := h ∘ φ.symm) (fun y hy => (hGy y hy).2.2)
    (hGy _ hxK).2.2).fderivWithin hd]
  simpa [hp] using mul_pos (hGy _ hxK).2.1 hv

end Manifold.HalfSpace

end
