/-
The identity and the squaring of the last coordinate as smooth cyclic branched covers.
-/
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Lemmas.BranchedCover.SphereSquareCover
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex

/-!
# The smooth cyclic branched covers along the great circle

The identity of the 3-sphere and the squaring of the last coordinate are the smooth cyclic
covers of one and of two sheets branched along the great circle.

## Main results

* `Knot.isSmoothCyclicBranchedCover_greatCircle_id`.
* `Knot.isSmoothCyclicBranchedCover_greatCircle_sphereSq`.
-/

open scoped Manifold ContDiff
open Metric SphereSquareCover BranchedCover Knot.OpenBook

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The great circle of the standard tube is the great circle of the open book. -/
private theorem carrier_sphereTubeGreatCircle :
    SphereTube.greatCircle.carrier = Sphere3.greatCircle := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, mem_greatCircle_iff_z₂]
  constructor
  · rintro ⟨i, t, rfl⟩
    simp [z₂, SphereTube.coe_greatCircle]
  · intro hx
    refine ⟨0, (z₁ x.1).arg, BranchedCover.sphere_ext ?_ ?_⟩
    · have hn : ‖z₁ x.1‖ = 1 := norm_z₁_eq_one ((mem_greatCircle_iff_z₂ x).2 hx)
      have hne : z₁ x.1 ≠ 0 := fun h0 => by simp [h0] at hn
      rw [SphereTube.coe_greatCircle]
      have hc : Real.cos (z₁ x.1).arg = (z₁ x.1).re := by rw [Complex.cos_arg hne, hn, div_one]
      have hs : Real.sin (z₁ x.1).arg = (z₁ x.1).im := by rw [Complex.sin_arg, hn, div_one]
      apply Complex.ext
      · rw [z₁_re, ← hc]; rfl
      · rw [z₁_im, ← hs]; rfl
    · rw [hx, SphereTube.coe_greatCircle]; simp [z₂]

/-- The identity is the one-sheeted cover. -/
theorem isSmoothCyclicBranchedCover_greatCircle_id :
    IsSmoothCyclicBranchedCover 1 SphereTube.greatCircle (Manifold.sphereOrientation 3) id := by
  rw [IsSmoothCyclicBranchedCover, carrier_sphereTubeGreatCircle]
  exact ⟨⟨Sphere3.isBranchedCoveringOverLink_id, Sphere3.isTame_greatCircle,
    Sphere3.isConnected_compl_greatCircle,
    fun x => (Sphere3.range_map_restrictPreimage_id_eq_iff x 1).2 rfl⟩, contMDiff_id,
    fun x hx => hasSmoothBranchingIndex_id hx, fun x _ =>
      (Manifold.sphereOrientation 3).preservesAt_id x⟩

/-- The squaring of the last coordinate is the two-sheeted cover. -/
theorem isSmoothCyclicBranchedCover_greatCircle_sphereSq :
    IsSmoothCyclicBranchedCover 2 SphereTube.greatCircle (Manifold.sphereOrientation 3)
      sphereSq := by
  rw [IsSmoothCyclicBranchedCover, carrier_sphereTubeGreatCircle]
  refine ⟨isCyclic_sphereSq, contMDiff_sphereSq, fun x hx => ?_, fun x hx => ?_⟩
  · exact hasSmoothBranchingIndex_sphereSq (preimage_sphereSq.subset hx)
  · exact preservesAt_sphereSq fun h => hx (preimage_sphereSq.symm.subset h)

end Knot
