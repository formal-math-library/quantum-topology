import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The trace of the dual sphere

The map of a gluing is an open embedding of the complement of the knot. So the preimage of a dual
sphere, its trace off the knot, is a locally connected surface, closed with the knot.

## Main results

* `Canon.SpherePair.Gluing.isOpenEmbedding_map`
* `Canon.SpherePair.Gluing.locallyConnectedSpace_trace`
* `Canon.SpherePair.Gluing.isClosed_trace_union`
* `Canon.SpherePair.Gluing.contMDiffAt_side_map`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.SpherePair.Gluing

variable (S : Gluing)

/-- The map is an open embedding of the complement of the knot. -/
theorem isOpenEmbedding_map : IsOpenEmbedding ((coreCircle S.tube)ᶜ.domRestrict S.map) := by
  refine .of_continuous_injective_isOpenMap S.contMDiffOn_map.continuousOn.domRestrict
    S.injOn_map.injective (isOpenMap_iff_nhds_le.2 fun x => ?_)
  obtain ⟨Φ, hx, heq⟩ := S.isLocalDiffeomorphAt_map x.1 x.2
  intro s hs
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 (Filter.mem_map.1 hs)
  refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    ((S.isOpen_compl_coreCircle.isOpenMap_subtype_val U hU).inter Φ.open_source)
    inter_subset_right).mem_nhds ⟨x.1, ⟨⟨x, hxU, rfl⟩, hx⟩, (heq hx).symm⟩) ?_
  rintro _ ⟨a, ⟨⟨y, hy, rfl⟩, ha⟩, rfl⟩
  show Φ y.1 ∈ s
  rw [← heq ha]
  exact hUs hy

variable {S} (L : SphereLevel S.dualTube)

/-- Where the map lands in the collar of the dual sphere, its height is smooth. -/
theorem contMDiffAt_side_map {x : S.source.carrier}
    (hx : x ∈ (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range L.collar) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => L.side (S.map y)) x :=
  (L.contMDiffAt_side hx.2).comp x (S.isLocalDiffeomorphAt_map x hx.1).contMDiffAt

/-- The part off the knot that the map sends into the collar of the dual sphere is open. -/
theorem isOpen_collarPart : IsOpen ((coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range L.collar) :=
  S.contMDiffOn_map.continuousOn.isOpen_inter_preimage S.isOpen_compl_coreCircle
    L.collar_isOpenEmbedding.isOpen_range

/-- The trace lies in the part that the map sends into the collar. -/
theorem trace_eq : (coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0} =
    ((coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range L.collar) ∩ (fun x => L.side (S.map x)) ⁻¹' {0} :=
  ext fun _ => ⟨fun h => ⟨⟨h.1, L.mem_range_of_side_eq_zero h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The trace of a dual sphere is closed with the knot. -/
theorem isClosed_trace_union :
    IsClosed (((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) ∪ coreCircle S.tube) := by
  have : (((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) ∪ coreCircle S.tube)ᶜ =
      (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' (range fun y => L.collar (y, 0))ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      ← L.side_eq_zero_iff]
    tauto
  rw [← isOpen_compl_iff, this]
  exact S.contMDiffOn_map.continuousOn.isOpen_inter_preimage S.isOpen_compl_coreCircle
    L.isClosed_middle.isOpen_compl

/-- The trace of a dual sphere is an open piece of the sphere, so it is locally connected. -/
theorem locallyConnectedSpace_trace :
    LocallyConnectedSpace ↥((coreCircle S.tube)ᶜ ∩ {x | L.side (S.map x) = 0}) := by
  set K : Set S.source.carrier := coreCircle S.tube
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hsection : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      L.collar (y, 0) :=
    L.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hzero : range (fun y => L.collar (y, 0)) = {p | L.side p = 0} :=
    ext fun p => ((L.side_eq_zero_iff p)).symm
  let W : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (fun y => L.collar (y, 0)) ⁻¹' range (Kᶜ.domRestrict S.map)
  have : LocallyConnectedSpace W :=
    (S.isOpenEmbedding_map.isOpen_range.preimage hsection.continuous).locallyConnectedSpace
  let P : Set ↥Kᶜ := Kᶜ.domRestrict S.map ⁻¹' {p | L.side p = 0}
  have himg : Kᶜ.domRestrict S.map '' P = (fun y => L.collar (y, 0)) '' W := by
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, hzero, inter_comm]
  have : LocallyConnectedSpace (Kᶜ.domRestrict S.map '' P) := himg ▸
    (hsection.homeomorphImage W).symm.locallyConnectedSpace
  have : LocallyConnectedSpace P :=
    (S.isOpenEmbedding_map.isEmbedding.homeomorphImage P).locallyConnectedSpace
  have hval : Subtype.val '' P = Kᶜ ∩ {x | L.side (S.map x) = 0} := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  exact hval ▸ (IsEmbedding.subtypeVal.homeomorphImage P).symm.locallyConnectedSpace

end Canon.SpherePair.Gluing

end
