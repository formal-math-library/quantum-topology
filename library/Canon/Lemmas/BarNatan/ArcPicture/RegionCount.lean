/-
The number of regions of a picture of a planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Collar

/-!
# The number of regions of a picture

## Main results

* `BarNatan.ArcPicture.eq_of_sides`: any two regions are joined across the arcs.
* `BarNatan.ArcPicture.finite_regions`: there are finitely many regions.
-/

open Set Metric Filter Topology

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}

theorem isClosed_sUnion {S : Set (Set ℂ)} (hS : S ⊆ P.arcs) : IsClosed (⋃₀ S) := by
  rw [sUnion_eq_biUnion]
  exact (P.finite_arcs.subset hS).isClosed_biUnion fun _ hB =>
    (isCompact_of_mem_arcs (hS hB)).isClosed

variable [Fintype ι]

/-- A function which takes the same value on the two sides of every arc is constant on the
regions. -/
theorem eq_of_sides {Y : Type*} {f : Set ℂ → Y} (h : ∀ A ∈ P.arcs, ∃ R ∈ P.regions,
    ∃ R' ∈ P.regions, f R = f R' ∧ ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface → p ∈ A ∪ R ∪ R')
    {R R' : Set ℂ} (hR : R ∈ P.regions) (hR' : R' ∈ P.regions) : f R = f R' := by
  classical
  choose! S hS S' hS' hf hnear using h
  -- the function on the surface
  set g : ℂ → Y := fun z => if h : ∃ A ∈ P.arcs, z ∈ A then f (S h.choose) else
    f (connectedComponentIn (P.surface \ ⋃₀ P.arcs) z) with hg
  have hgA : ∀ A ∈ P.arcs, ∀ z ∈ A, g z = f (S A) := fun A hA z hz => by
    have h : ∃ A ∈ P.arcs, z ∈ A := ⟨A, hA, hz⟩
    simp only [hg, dif_pos h]
    rw [P.disjoint_arcs.elim_set h.choose_spec.1 hA z h.choose_spec.2 hz]
  have hgR : ∀ T ∈ P.regions, ∀ z ∈ T, g z = f T := by
    rintro _ ⟨w, -, rfl⟩ z hz
    have h : ¬∃ A ∈ P.arcs, z ∈ A := (connectedComponentIn_subset _ _ hz).2
    simp only [hg, dif_neg h]
    rw [connectedComponentIn_eq hz]
  have hloc : ∀ z ∈ P.surface, ∀ᶠ p in 𝓝[P.surface] z, g p = g z := by
    intro z hz
    by_cases hzA : z ∈ ⋃₀ P.arcs
    · obtain ⟨A, hA, hzA⟩ := hzA
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear A hA z hzA)] with p hp hp'
      rw [hgA A hA z hzA]
      rcases hp' hp with (h | h) | h
      · exact hgA A hA p h
      · exact hgR _ (hS A hA) p h
      · exact (hgR _ (hS' A hA) p h).trans (hf A hA).symm
    · obtain ⟨T, hT, hTc, hTz⟩ := HoledDisc.exists_isPreconnected_nhds hz
        ((isClosed_sUnion Subset.rfl).compl_mem_nhds hzA)
      have hzT := mem_of_mem_nhdsWithin hz hTz
      filter_upwards [hTz] with p hp
      have h1 := hTc.subset_connectedComponentIn hzT hT
      rw [hgR _ ⟨z, hT hzT, rfl⟩ p (h1 hp), hgR _ ⟨z, hT hzT, rfl⟩ z (h1 hzT)]
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  obtain ⟨z, hz⟩ := id hR
  obtain ⟨z', hz'⟩ := id hR'
  have h1 := P.isPreconnected_surface.constant (f := g)
    (fun z hz => tendsto_const_nhds.congr' ((hloc z hz).mono fun p hp => hp.symm)) hz.1.1 hz'.1.1
  rwa [hgR R hR z (hz.2 ▸ mem_connectedComponentIn hz.1),
    hgR R' hR' z' (hz'.2 ▸ mem_connectedComponentIn hz'.1)] at h1

/-- There are finitely many regions. -/
theorem finite_regions (h : ∀ A ∈ P.arcs, ∃ R ∈ P.regions, ∃ R' ∈ P.regions,
    ∀ z ∈ A, ∀ᶠ p in 𝓝 z, p ∈ P.surface → p ∈ A ∪ R ∪ R') : P.regions.Finite := by
  choose! S hS S' hS' hnear using h
  have hfin : (S '' P.arcs ∪ S' '' P.arcs).Finite :=
    (P.finite_arcs.image S).union (P.finite_arcs.image S')
  refine (hfin.union (t := P.regions \ (S '' P.arcs ∪ S' '' P.arcs)) ?_).subset fun T hT => ?_
  · refine Set.Subsingleton.finite fun T hT T' hT' => ?_
    have h1 := eq_of_sides (f := fun R => R = T) (fun A hA => ⟨S A, hS A hA, S' A, hS' A hA, ?_,
      hnear A hA⟩) hT'.1 hT.1
    · exact (h1.symm ▸ rfl : T' = T).symm
    · refine propext ⟨?_, ?_⟩
      · rintro rfl
        exact absurd (Or.inl (mem_image_of_mem S hA)) hT.2
      · rintro rfl
        exact absurd (Or.inr (mem_image_of_mem S' hA)) hT.2
  · by_cases h : T ∈ S '' P.arcs ∪ S' '' P.arcs
    · exact Or.inl h
    · exact Or.inr ⟨hT, h⟩

end BarNatan.ArcPicture
