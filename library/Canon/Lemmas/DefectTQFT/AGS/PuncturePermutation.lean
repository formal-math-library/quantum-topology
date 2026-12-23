import Canon.Lemmas.ComplementaryLemmas.CuspEnds.ConnectedFilter
import Canon.Lemmas.DefectTQFT.AGS.PlaquettePlanes

/-!
# Homeomorphisms permute the punctures

A homeomorphism of a surface that arises from a compact surface by taking out finitely many points
permutes these points: near each of them it runs into another one.

## Main results

* `DefectTQFT.AGS.exists_perm_tendsto`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {X S : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace S] {j : S → X}

/-- A missing point is a limit of the surface, along connected neighbourhoods. -/
theorem exists_isConnected_comap (hj : IsOpenEmbedding j) (hfin : (range j)ᶜ.Finite) {p : X}
    (hp : p ∉ range j) {s : Set S} (hs : s ∈ comap j (𝓝 p)) :
    ∃ t ∈ comap j (𝓝 p), t ⊆ s ∧ IsConnected t := by
  obtain ⟨V, hV, hVs⟩ := hs
  obtain ⟨d, -, hd, hd0, hdV⟩ := exists_plane_centre p (inter_mem hV
    ((hfin.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hdj : j '' (j ⁻¹' range d) = d '' {0}ᶜ := by
    rw [image_preimage_eq_range_inter]
    ext y
    constructor
    · rintro ⟨hy, v, rfl⟩
      exact mem_image_of_mem d fun h => hp (hd0 ▸ h ▸ hy)
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by_contra fun h => (hdV ⟨v, rfl⟩).2
        ⟨h, fun h' => hv (hd.injective (h'.trans hd0.symm))⟩, v, rfl⟩
  refine ⟨j ⁻¹' range d, preimage_mem_comap (hd.isOpen_range.mem_nhds ⟨0, hd0⟩),
    (preimage_mono fun y hy => (hdV hy).1).trans hVs, ?_⟩
  have h := (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 2))).image d hd.continuous.continuousOn
  rw [← hdj] at h
  exact ⟨h.nonempty.of_image, hj.isInducing.isPreconnected_image.1 h.isPreconnected⟩

/-- **A homeomorphism permutes the punctures.** -/
theorem exists_perm_tendsto [CompactSpace X] (hj : IsOpenEmbedding j) (hfin : (range j)ᶜ.Finite)
    (h : S ≃ₜ S) : ∃ τ : Equiv.Perm ↥(range j)ᶜ, ∀ p : ↥(range j)ᶜ,
      Tendsto h (comap j (𝓝 p)) (comap j (𝓝 (τ p))) := by
  have hne : ∀ p : ↥(range j)ᶜ, (comap j (𝓝 (p : X))).NeBot := fun p => neBot_iff.2 fun hb => by
    obtain ⟨t, -, ht, h⟩ := exists_isConnected_comap hj hfin p.2 (s := ∅) (hb ▸ mem_bot)
    exact h.nonempty.ne_empty (subset_empty_iff.1 ht)
  let c : S ≃ₜ ↥(range j)ᶜᶜ := hj.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  have key : ∀ (h : S ≃ₜ S) (p : ↥(range j)ᶜ), ∃ q : ↥(range j)ᶜ,
      Tendsto h (comap j (𝓝 p)) (comap j (𝓝 (q : X))) := fun h p => by
    have hc : comap j (𝓝 (p : X)) ≤ cocompact S := fun s hs => by
      obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
      exact mem_of_superset (preimage_mem_comap
        ((hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨k, _, hk⟩ => p.2 ⟨k, hk⟩))
        fun s hs => hKs fun h => hs (mem_image_of_mem j h)
    obtain ⟨q, hq, hqt⟩ := ComplementaryLemmas.CuspEnds.exists_tendsto_nhds hfin
      (fun s hs => let ⟨t, ht, hts, h⟩ := exists_isConnected_comap hj hfin p.2 hs
        ⟨t, ht, hts, h.isPreconnected⟩) (h.trans c).continuous
      ((h.trans c).isClosedEmbedding.tendsto_cocompact.mono_left hc)
    exact ⟨⟨q, hq⟩, tendsto_comap_iff.2 hqt⟩
  choose τ hτ using key
  have hinv : ∀ (h : S ≃ₜ S) (p), τ h.symm (τ h p) = p := fun h p => by
    have := hne p
    refine Subtype.ext (tendsto_nhds_unique (f := j) (l := comap j (𝓝 (p : X))) ?_ tendsto_comap)
    exact (tendsto_comap.comp ((hτ h.symm _).comp (hτ h p))).congr fun s =>
      congrArg j (h.symm_apply_apply s)
  exact ⟨⟨τ h, τ h.symm, hinv h, hinv h.symm⟩, hτ h⟩

end DefectTQFT.AGS
