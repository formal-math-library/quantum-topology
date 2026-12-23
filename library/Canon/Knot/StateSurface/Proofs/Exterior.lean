/-
An all-A state surface in an adapted exterior.
-/
import Canon.Knot.StateSurface.Proofs.ExteriorCharts
import Canon.Knot.StateSurface.Proofs.Flat
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# An all-`A` state surface in an adapted exterior

The part of an all-`A` state surface in an exterior adapted to it is closed and has a side chart
at each of its points, so it is a proper surface of the exterior.

## Main results

* `SkeinStructure.StateSurface.isClosed_exterior_allAStateSurface`
* `SkeinStructure.StateSurface.exists_sideChart_allAStateSurface`
-/

noncomputable section

open scoped Manifold
open Diagram Metric Set Topology

namespace SkeinStructure.StateSurface

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- An all-`A` state surface meets an exterior in a closed set. -/
theorem isClosed_exterior_allAStateSurface (h : D.IsAllAStateSurface L F) :
    IsClosed (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) :=
  ((isCompact_allAStateSurface h).image
    Knot.isOpenEmbedding_stereoInv.continuous).isClosed.preimage continuous_subtype_val

/-- An all-`A` state surface in an exterior adapted to it has a side chart at each of its
points. -/
theorem exists_sideChart_allAStateSurface (h : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) :
    ∀ x ∈ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E),
      ∃ e, Manifold3.IsSideChart (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) e ∧
        x ∈ e.source := by
  refine exists_sideChart_exterior hE ?_
  rintro _ ⟨y, hy, rfl⟩ hyL
  rw [Knot.Link.carrier_toSphere] at hyL
  obtain ⟨e, hye, he⟩ := exists_flatChart_allAStateSurface h hy fun hc =>
    hyL (mem_image_of_mem _ hc)
  let s := Knot.isOpenEmbedding_stereoInv.toOpenPartialHomeomorph Knot.stereoInv
  have hs : ∀ z, s.symm (Knot.stereoInv z) = z := fun z =>
    Knot.isOpenEmbedding_stereoInv.toOpenPartialHomeomorph_left_inv Knot.stereoInv
  have ht : s.target = range Knot.stereoInv := by simp [s]
  refine ⟨s.symm.trans e, ⟨?_, ?_⟩, ?_⟩
  · show Knot.stereoInv y ∈ s.target
    rw [ht]
    exact mem_range_self y
  · show s.symm (Knot.stereoInv y) ∈ e.source
    rwa [hs]
  · intro q hq
    obtain ⟨hqt, hqe⟩ : q ∈ s.target ∧ s.symm q ∈ e.source := hq
    rw [ht] at hqt
    obtain ⟨z, rfl⟩ := hqt
    rw [hs] at hqe
    show _ ↔ (e (s.symm (Knot.stereoInv z))).2 = 0
    rw [hs, Knot.stereoInv_injective.mem_set_image]
    exact he z hqe

end SkeinStructure.StateSurface
