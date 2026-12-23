/-
Charts of pairs of pants after the half twist.
-/
import Canon.Surface.PieceChart
import Canon.Lemmas.Surface.HalfTwistModel
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# Charts after the half twist

The half twist keeps the standard pair of pants, its circles and their lowest points, and preserves
orientation, so a chart of a pair of pants composed with it is a chart of the same pair of pants.

## Main result

* `BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel

noncomputable section

namespace BordismPresentation.ArbitrarySeams

/-- A chart of a pair of pants after the half twist is a chart of it. -/
theorem isPieceChart_comp_halfTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S}
    {φ : ℂ → S} (hφ : IsPieceChart X D V 2 pantsHoles φ) :
    IsPieceChart X D V 2 pantsHoles (φ ∘ halfTwist) := by
  obtain ⟨hc, hi, hcut, hori, hcirc, hv⟩ := hφ
  have hcircles : ∀ C ∈ circles 2 pantsHoles, halfTwist '' C ∈ circles 2 pantsHoles := by
    simp only [circles, pantsHoles, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨.inl ((image_congr fun z hz => halfTwist_outer ?_).trans (image_id' _)),
      .inr (.inr ((image_congr fun z hz => halfTwist_left ?_).trans ?_)),
      .inr (.inl ((image_congr fun z hz => halfTwist_right ?_).trans ?_))⟩
    · exact (mem_sphere_zero_iff_norm.1 hz).ge
    · rw [← sub_neg_eq_add, ← mem_sphere_iff_norm.1 hz]
    · exact ((IsometryEquiv.addRight (2 : ℂ)).image_sphere _ _).trans (by norm_num)
    · rw [← mem_sphere_iff_norm.1 hz]
    · exact ((IsometryEquiv.addRight (-2 : ℂ)).image_sphere _ _).trans (by norm_num)
  have hmaps : MapsTo halfTwist (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) := by
    rintro z ⟨hz, hz'⟩
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_ball, dist_eq_norm, mem_closedBall, sub_zero,
      sub_neg_eq_add, not_or, not_lt] at hz hz'
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, sub_zero]
      by_contra h
      rw [not_le] at h
      exact h.not_ge ((halfTwistHomeo.injective
        (show halfTwist (halfTwist z) = halfTwist z from halfTwist_outer h.le)).symm ▸ hz)
    · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left, mem_union, mem_ball, dist_eq_norm, sub_neg_eq_add, not_or, not_lt]
      refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
      · have e := halfTwistHomeo.injective (show halfTwist z = halfTwist (halfTwist z + 2) by
          rw [halfTwist_right (show ‖halfTwist z + 2 - 1‖ ≤ 1 / 2 by ring_nf at h ⊢; linarith)]
          ring)
        have h2 := hz'.2
        rw [e] at h2
        ring_nf at h h2
        linarith
      · have e := halfTwistHomeo.injective (show halfTwist z = halfTwist (halfTwist z - 2) by
          rw [halfTwist_left (show ‖halfTwist z - 2 + 1‖ ≤ 1 / 2 by ring_nf at h ⊢; linarith)]
          ring)
        have h2 := hz'.1
        rw [e] at h2
        ring_nf at h h2
        linarith
  refine ⟨hc.comp halfTwistHomeo.continuous.continuousOn hmaps,
    hi.comp halfTwistHomeo.injective.injOn fun z hz => halfTwist_mem_iff.2 hz,
    by rwa [image_comp, halfTwist_image_open], fun z hz => ?_, fun C hC => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hdeg⟩ := hori _ (halfTwist_mem_iff.2 hz)
    exact ⟨A, hA, hdeg.comp (isOrientationPreservingAt_halfTwist z)⟩
  · exact (hcirc _ (hcircles C hC)).1.comp halfTwistHomeo.injective.injOn (mapsTo_image _ _)
  · rw [image_comp]
    exact (hcirc _ (hcircles C hC)).2
  · refine hv.comp fun z hz => ?_
    rw [vertices_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl <;>
      simp [halfTwist_leftPoint, halfTwist_rightPoint, halfTwist_outerPoint]

end BordismPresentation.ArbitrarySeams
