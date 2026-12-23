/-
Functions on a surface that are coordinates near the points of a clock.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripClock
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The function of a clock

The points that a clock sees stay in a compact part of a coordinate disc. So there is a smooth
function on the surface that is a given linear function of the coordinates near these points, and
zero off the disc.

## Main result

* `FloerAnalysis.GenericCurves.IsStripClock.exists_weight`
-/

open Complex Filter Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff RealInnerProductSpace

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {q : ℂ → SymmetricProductSpace S d} {K : Set S} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
  {α β : ℝ → ℝ}

/-- **The function of a clock** is a coordinate near the points of the clock, and zero off a small
disc. -/
theorem IsStripClock.exists_weight (h : IsStripClock q K φ c r α β)
    (hq : ContinuousOn q (tsupport α ×ℂ tsupport β)) (e : ℂ) :
    ∃ k : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k ∧ tsupport k ⊆ φ.symm '' ball c (r / 8) ∧
      ∀ ζ : ℂ, ζ.re ∈ tsupport α → ζ.im ∈ tsupport β →
        ∀ᶠ s in 𝓝 (φ.symm (c + coordinate φ c r (q ζ))), k s = ⟪e, φ s⟫ := by
  classical
  have hR : IsCompact (tsupport α ×ℂ tsupport β) := (isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport α) (h.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
      h.hasCompactSupport
  let s (ζ : ℂ) : ℂ := c + coordinate φ c r (q ζ)
  have hs : ContinuousOn s (tsupport α ×ℂ tsupport β) := continuousOn_const.add
    ((contMDiffOn_coordinate h.mem_maximalAtlas h.closedBall_subset).continuousOn.comp hq
      fun ζ hζ => h.mem_onePoint ζ hζ.1 hζ.2)
  have h1 {ζ : ℂ} (hζ : ζ ∈ tsupport α ×ℂ tsupport β) : s ζ ∈ ball c (r / 8) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact h.norm_coordinate_lt ζ hζ.1 hζ.2
  have h0 {z : ℂ} (hz : z ∈ ball c (r / 8)) : z ∈ φ.target := h.closedBall_subset <| by
    have h2 := mem_ball.1 hz
    exact mem_closedBall.2 (by linarith [dist_nonneg (x := z) (y := c)])
  obtain ⟨χ, h2, h3, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    (isOpen_ball (x := c) (ε := r / 8)).isClosed_compl (hR.image_of_continuousOn hs).isClosed
    (disjoint_compl_left_iff_subset.2 (image_subset_iff.2 fun ζ hζ => h1 hζ))
  rw [eventually_nhdsSet_iff_forall] at h2 h3
  have h4 : tsupport χ ⊆ ball c (r / 8) := fun z hz => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (h2 z h) hz
  have h5 : IsCompact (φ.symm '' tsupport χ) := ((isCompact_closedBall c (r / 8)).of_isClosed_subset
    (isClosed_tsupport χ) fun z hz => ball_subset_closedBall (h4 hz)).image_of_continuousOn
      (φ.continuousOn_symm.mono fun z hz => h0 (h4 hz))
  let k (s : S) : ℝ := φ.source.indicator (fun s => χ (φ s) * ⟪e, φ s⟫) s
  have h6 : tsupport k ⊆ φ.symm '' tsupport χ := closure_minimal (fun s hs => by
    obtain ⟨h6, h7⟩ := indicator_apply_ne_zero.1 hs
    exact ⟨φ s, subset_tsupport χ (mul_ne_zero_iff.1 h7).1, φ.left_inv h6⟩) h5.isClosed
  refine ⟨k, contMDiff_of_tsupport fun s hs => ?_, h6.trans (image_mono h4), fun ζ hα hβ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h6 hs
    have h7 := φ.map_target (h0 (h4 hz))
    have h8 := contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas h7
    have h9 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (φ.symm z) :=
      ⟨h8.1, (h8.2.restrict_scalars ℝ).of_le le_top⟩
    refine ((χ.contMDiff.contMDiffAt.comp _ h9).mul
      ((innerSL ℝ e).contMDiff.contMDiffAt.comp _ h9)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds h7] with s hs using indicator_of_mem hs _
  · have h7 := h0 (h1 (ζ := ζ) ⟨hα, hβ⟩)
    have h8 : Tendsto φ (𝓝 (φ.symm (s ζ))) (𝓝 (s ζ)) := by
      simpa only [ContinuousAt, φ.right_inv h7] using φ.continuousAt (φ.map_target h7)
    filter_upwards [φ.open_source.mem_nhds (φ.map_target h7),
      h8.eventually (h3 _ (mem_image_of_mem s ⟨hα, hβ⟩))] with s h9 h10
    exact (indicator_of_mem h9 _).trans (by rw [h10, one_mul])

end FloerAnalysis.GenericCurves
