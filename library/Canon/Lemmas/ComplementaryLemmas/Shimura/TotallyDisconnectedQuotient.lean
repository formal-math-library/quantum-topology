/-
Quotients of locally compact groups by subgroups that contain the neutral component.
-/
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Profinite

/-!
# Connected components of coset spaces of locally compact groups

A totally disconnected locally compact group has small compact open subgroups (van Dantzig). So the
quotient of a locally compact group `P` by a closed normal subgroup `N` that contains the neutral
component of `P` is totally disconnected. If `N` contains a subgroup `Γ`, too, then `N` contains
every `g` such that `gΓ` lies in the connected component of `Γ` in the coset space `P/Γ`.

* `ComplementaryLemmas.TotallyDisconnected.exists_openSubgroup_subset`: van Dantzig's theorem.
* `ComplementaryLemmas.TotallyDisconnected.totallyDisconnectedSpace_quotient`: `P/N` is totally
  disconnected.
* `ComplementaryLemmas.TotallyDisconnected.mem_of_mem_connectedComponent`: the connected component of `Γ`
  in `P/Γ` lies in `N/Γ`.
-/

open Topology Pointwise Set

namespace ComplementaryLemmas.TotallyDisconnected

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every neighbourhood `K` of the neutral element that is compact and open contains an open
subgroup. -/
theorem exists_openSubgroup_subset_of_isCompact {K : Set G} (hK : IsCompact K) (hKo : IsOpen K)
    (h1 : (1 : G) ∈ K) : ∃ H : OpenSubgroup G, (H : Set G) ⊆ K := by
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_mul_right hK hKo subset_rfl
  let S : Subgroup G :=
    { carrier := {g | ∀ x ∈ K, x * g ∈ K ∧ x * g⁻¹ ∈ K}
      one_mem' := fun x hx => by simpa only [mul_one, inv_one, and_self] using hx
      mul_mem' := fun {a b} ha hb x hx => by
        rw [mul_inv_rev, ← mul_assoc, ← mul_assoc]
        exact ⟨(hb _ (ha x hx).1).1, (ha _ (hb x hx).2).2⟩
      inv_mem' := fun {a} ha x hx => by simpa only [inv_inv] using (ha x hx).symm }
  have hS : (S : Set G) ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset (Filter.inter_mem hV (inv_mem_nhds_one G hV)) fun g hg x hx =>
      ⟨hKV (mul_mem_mul hx hg.1), hKV (mul_mem_mul hx hg.2)⟩
  exact ⟨⟨S, S.isOpen_of_mem_nhds hS⟩, fun g hg => by simpa only [one_mul] using (hg 1 h1).1⟩

/-- **Van Dantzig's theorem.** In a totally disconnected locally compact group every neighbourhood
of the neutral element contains a compact open subgroup. -/
theorem exists_openSubgroup_subset [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ (H : Set G) ⊆ U := by
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  obtain ⟨K, hK, h1, hKC⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 hC
  obtain ⟨H, hH⟩ := exists_openSubgroup_subset_of_isCompact
    (hCc.of_isClosed_subset hK.isClosed hKC) hK.isOpen h1
  exact ⟨H, hCc.of_isClosed_subset H.isClosed (hH.trans hKC), hH.trans (hKC.trans hCU)⟩

/-- The fibres of the projection from a topological group onto its quotient by a connected subgroup
are connected. -/
theorem isConnected_preimage_mk {C : Subgroup G} (hC : IsConnected (C : Set G)) (y : G ⧸ C) :
    IsConnected ((QuotientGroup.mk : G → G ⧸ C) ⁻¹' {y}) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  convert hC.image (fun x => g * x) (continuous_const_mul g).continuousOn using 1
  ext x
  rw [mem_preimage, mem_singleton_iff, eq_comm, QuotientGroup.eq]
  exact ⟨fun h => ⟨_, h, mul_inv_cancel_left g x⟩, by rintro ⟨c, hc, rfl⟩; simpa using hc⟩

variable (G) in
/-- The neutral component of a topological group is a normal subgroup. -/
theorem normal_connectedComponentOfOne : (Subgroup.connectedComponentOfOne G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h := ((continuous_mul_const g⁻¹).comp (continuous_const_mul g)).mapsTo_connectedComponent
    (1 : G) hn
  rwa [Function.comp_apply, Function.comp_apply, mul_one, mul_inv_cancel] at h

/-- The quotient of a locally compact group by a closed normal subgroup that contains the neutral
component is totally disconnected. -/
theorem totallyDisconnectedSpace_quotient [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (h0 : Subgroup.connectedComponentOfOne G ≤ N) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  set C := Subgroup.connectedComponentOfOne G
  have hC : C.Normal := normal_connectedComponentOfOne G
  have hCc : IsClosed (C : Set G) := isClosed_connectedComponent
  have hQ : TotallyDisconnectedSpace (G ⧸ C) := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_one, ← QuotientGroup.mk_one,
      ← (QuotientGroup.isQuotientMap_mk (N := C)).isCoinducing.image_connectedComponent
        (isConnected_preimage_mk isConnected_connectedComponent)]
    exact Subset.antisymm (by rintro _ ⟨g, hg, rfl⟩; exact (QuotientGroup.eq_one_iff g).2 hg)
      (by rintro _ rfl; exact ⟨1, mem_connectedComponent, rfl⟩)
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 mem_connectedComponent)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  by_contra hx
  have hW : (QuotientGroup.mk '' {w : G | (w : G ⧸ N) ≠ x} : Set (G ⧸ C)) ∈ 𝓝 1 :=
    (QuotientGroup.isOpenMap_coe _ (isClosed_singleton.isOpen_compl.preimage
      QuotientGroup.continuous_mk)).mem_nhds ⟨1, fun h => hx h.symm, rfl⟩
  obtain ⟨H, -, hH⟩ := exists_openSubgroup_subset hW
  let K : OpenSubgroup (G ⧸ N) :=
    ⟨(H.toSubgroup.comap (QuotientGroup.mk' C)).map (QuotientGroup.mk' N),
      QuotientGroup.isOpenMap_coe _ (H.isOpen.preimage QuotientGroup.continuous_mk)⟩
  obtain ⟨h, hh, hxh⟩ := K.isClopen.connectedComponent_subset K.one_mem hy
  obtain ⟨w, hw, hwh⟩ := hH hh
  exact hw ((QuotientGroup.eq.2 (h0 (QuotientGroup.eq.1 hwh))).trans hxh)

/-- Let `N` be a closed normal subgroup of a locally compact group `G` that contains the neutral
component of `G` and a subgroup `Γ`. Then the connected component of the coset `Γ` in the coset
space `G/Γ` consists of cosets of elements of `N`. -/
theorem mem_of_mem_connectedComponent [LocallyCompactSpace G] {N Γ : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (h0 : Subgroup.connectedComponentOfOne G ≤ N) (hΓ : Γ ≤ N) {g : G}
    (hg : (g : G ⧸ Γ) ∈ connectedComponent ((1 : G) : G ⧸ Γ)) : g ∈ N := by
  have := totallyDisconnectedSpace_quotient hN h0
  let f : G ⧸ Γ → G ⧸ N := Quotient.map' id fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact hΓ h
  have hf : Continuous f := continuous_quot_lift _ QuotientGroup.continuous_mk
  have h := hf.mapsTo_connectedComponent _ hg
  rw [connectedComponent_eq_singleton] at h
  exact (QuotientGroup.eq_one_iff g).1 h

end ComplementaryLemmas.TotallyDisconnected
