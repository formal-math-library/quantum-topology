/-
Compact convex sets of the plane with interior points are closed discs.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Convex bodies of the plane are closed discs

A compact convex set of the plane with an interior point is the image of the closed unit disc
under an embedding, and such an embedding may be chosen to carry the unit circle onto the
frontier of the set.

## Main results

* `CurveDiagram.exists_isEmbedding_range_eq_of_convex`: the embedding of the closed unit disc
  onto a compact convex set with an interior point, with the unit circle sent onto the frontier.
  In particular such a set is a closed disc (`CurveDiagram.IsClosedDisc`).
-/

open Set Topology

namespace CurveDiagram

/-- A compact convex set of the plane with an interior point is the image of the closed unit
disc under an embedding which carries the unit circle onto the frontier of the set. -/
theorem exists_isEmbedding_range_eq_of_convex {K : Set ℂ} (hc : Convex ℝ K) (hK : IsCompact K)
    (hne : (interior K).Nonempty) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → ℂ, IsEmbedding e ∧ range e = K ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = frontier K := by
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hK.isBounded
  rw [hK.isClosed.closure_eq] at hcl
  have hcl' : h.symm '' Metric.closedBall 0 1 = K := by
    rw [← hcl, ← image_comp, h.symm_comp_self, image_id]
  have hfr' : h.symm '' Metric.sphere 0 1 = frontier K := by
    rw [← hfr, ← image_comp, h.symm_comp_self, image_id]
  refine ⟨fun z => h.symm z, h.symm.isEmbedding.comp IsEmbedding.subtypeVal, ?_, ?_⟩
  · rw [← hcl']
    exact (range_comp h.symm Subtype.val).trans (by rw [Subtype.range_coe])
  · rw [← hfr']
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨⟨z, Metric.mem_closedBall.2 (by rw [dist_zero_right, hz'])⟩, hz', rfl⟩

end CurveDiagram
