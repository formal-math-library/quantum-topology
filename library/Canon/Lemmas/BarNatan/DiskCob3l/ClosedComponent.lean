/-
Closed surfaces among the connected components of cobordisms in the cylinder.
-/
import Canon.BarNatan.Bracket.DiskCob3l
import Canon.Lemmas.BarNatan.DiscSystem.SurfaceType

/-!
# Closed components of cobordisms

## Main results

* `BarNatan.DiskCob3.IsCobordism.subset_interior`: a closed surface among the connected components
  of a cobordism lies inside the cylinder.
* `BarNatan.DiskCob3.IsCobordism.sdiff_component`: the other components form a cobordism.
-/

open Set Metric Topology Filter TopManifold FurtherNotions

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open DiscSystem (incl preimageHomeomorph)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C P : Set (ℂ × ℝ)}

/-- A cobordism without an open and closed part inside the cylinder is a cobordism. -/
theorem IsCobordism.sdiff (hC : IsCobordism S S' C) (hP : IsCompact P)
    (hPs : P ⊆ interior solidCylinder) (h : IsClosed (C \ P)) : IsCobordism S S' (C \ P) := by
  have hlevel : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → ∀ᶠ s in 𝓝 t, ∀ z, (z, s) ∉ P := fun t ht => by
    filter_upwards [(hP.image continuous_snd).isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, hpt⟩ =>
      ht (hpt ▸ (mem_interior_solidCylinder.1 (hPs hp)).2)] with s hs z hz
    exact hs ⟨_, hz, rfl⟩
  refine ⟨hC.isCompact.of_isClosed_subset h sdiff_subset,
    sdiff_subset.trans hC.subset_solidCylinder, fun p hp hp' =>
      (hC.isFlat p hp.1 hp').of_inter_eq hP.isClosed.isOpen_compl hp.2 ?_, ?_, ?_, ?_⟩
  · ext q
    exact and_congr_left fun hq => (and_iff_left hq).symm
  · filter_upwards [hC.top, nhdsWithin_le_nhds (hlevel 1 (by simp))] with t ht ht' z
    exact (and_iff_left (ht' z)).trans (ht z)
  · filter_upwards [hC.bottom, nhdsWithin_le_nhds (hlevel 0 (by simp))] with t ht ht' z
    exact (and_iff_left (ht' z)).trans (ht z)
  · have h1 : ∀ᶠ r : ℝ in 𝓝 1, |r| ∉ (fun p : ℂ × ℝ => ‖p.1‖) '' P :=
      (continuous_abs.tendsto 1).eventually
        ((hP.image (by fun_prop)).isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, hp1⟩ =>
          (mem_interior_solidCylinder.1 (hPs hp)).1.ne (hp1.trans abs_one))
    filter_upwards [hC.wall, nhdsWithin_le_nhds h1] with r hr hr' b hb t ht
    refine (and_iff_left fun hP => hr' ⟨_, hP, ?_⟩).trans (hr b hb t ht)
    change ‖r • b‖ = |r|
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_eq_abs]

/-- **A closed surface among the components of a cobordism** lies inside the cylinder. -/
theorem IsCobordism.subset_interior (hC : IsCobordism S S' C) (hP : P ∈ pieces C) {M : Type*}
    [TopologicalSpace M] (hM : boundary 2 M = ∅) (f : P ≃ₜ M) : P ⊆ interior solidCylinder := by
  intro p hp
  have hPs := (subset_of_mem_pieces hP).trans hC.subset_solidCylinder
  obtain ⟨q, hq⟩ := (preimageHomeomorph hPs).surjective ⟨p, hp⟩
  have h1 : q ∉ boundary 2 ↥(incl ⁻¹' P) := by
    rw [← preimage_boundary ((preimageHomeomorph hPs).trans f), hM]
    exact id
  rw [(DiscSystem.isProperSubmanifold_of_mem_pieces S.finite hC hP).mem_boundary_subtype_iff,
    DiscSystem.mem_boundary_iff, not_not] at h1
  rwa [show incl q = p from congrArg Subtype.val hq] at h1

/-- **The components of a cobordism other than a closed surface** form a cobordism. -/
theorem IsCobordism.sdiff_component (hC : IsCobordism S S' C) (hP : P ∈ pieces C) {M : Type*}
    [TopologicalSpace M] (hM : boundary 2 M = ∅) (f : P ≃ₜ M) : IsCobordism S S' (C \ P) := by
  have := DiscSystem.locallyConnectedSpace_of_isCobordism S.finite hC
  exact hC.sdiff (hC.isCompact.of_isClosed_subset (isClosed_of_mem_pieces hC.isCompact.isClosed hP)
    (subset_of_mem_pieces hP)) (hC.subset_interior hP hM f)
    (isClosed_sdiff_of_mem_pieces hC.isCompact.isClosed hP)

/-- If a cobordism consists of a smaller one and of a connected compact space, then this space is
one of its components. -/
theorem IsCobordism.sdiff_mem_pieces {C' : Set (ℂ × ℝ)} (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] (f : ↥(C \ C') ≃ₜ M) :
    C \ C' ∈ pieces C := by
  have := f.symm.compactSpace
  have := f.symm.surjective.connectedSpace f.symm.continuous
  have h1 := pieces_union hC'.isCompact.isClosed (isCompact_iff_compactSpace.2 ‹_›).isClosed
    disjoint_sdiff_right
  rw [union_sdiff_cancel h, pieces_of_isConnected (isConnected_iff_connectedSpace.2 this)] at h1
  exact h1.symm.subset (Or.inr rfl)

end BarNatan.DiskCob3
