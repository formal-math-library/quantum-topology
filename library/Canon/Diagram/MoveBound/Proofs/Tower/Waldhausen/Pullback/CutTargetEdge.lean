/-
The boundary of the cut of a target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutProducer
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary

/-!
# The boundary of a cut target

Seen in space, what the open bands leave has as frontier its part of the old frontier and of the
closed bands.  So the boundary of the list of the cut is what goes to the boundary of the target
or to the surface when the bands are closed.

## Main results

* `LowDimensionalTopology.Tower.frontier_image_sdiff`: the frontier of a space less open bands.
* `LowDimensionalTopology.Tower.mem_edgeSet_of_support`: the boundary of a list is a union of faces.
* `LowDimensionalTopology.Tower.IsBandCollapse.edgeSet_eq`: **the boundary of the list of a cut.**

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The frontier of an embedded compact set less a set `O`, with `O ⊆ B ⊆ closure O` and `B`
compact. -/
theorem frontier_image_sdiff {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] [T2Space E]
    {e : M → E} {Y O B : Set M} (he : Continuous e) (hinj : InjOn e Y) (hBY : B ⊆ Y)
    (hOB : O ⊆ B) (hBO : B ⊆ closure O) (hB : IsCompact B) (hC : IsCompact (Y \ O)) :
    frontier (e '' (Y \ O)) = e '' (Y \ O) ∩ (frontier (e '' Y) ∪ e '' B) := by
  rw [(hC.image he).isClosed.frontier_eq]
  ext a
  constructor
  · rintro ⟨ha, hni⟩
    refine ⟨ha, by_contra fun hcon => hni ?_⟩
    rw [mem_union, not_or] at hcon
    have haY : a ∈ e '' Y := image_mono sdiff_subset ha
    refine mem_interior.2 ⟨interior (e '' Y) ∩ (e '' B)ᶜ, ?_,
      isOpen_interior.inter (hB.image he).isClosed.isOpen_compl,
      by_contra fun hi => hcon.1 ⟨subset_closure haY, hi⟩, hcon.2⟩
    rintro b ⟨hb, hbB⟩
    obtain ⟨m, hm, rfl⟩ := interior_subset hb
    exact ⟨m, ⟨hm, fun hmO => hbB ⟨m, hOB hmO, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨m, ⟨hmY, hmO⟩, rfl⟩, hfr | ⟨m', hm', hme⟩⟩
    · exact ⟨⟨m, ⟨hmY, hmO⟩, rfl⟩,
        fun hint => hfr.2 (interior_mono (image_mono sdiff_subset) hint)⟩
    · refine ⟨⟨m, ⟨hmY, hmO⟩, rfl⟩, fun hint => ?_⟩
      obtain rfl := hinj (hBY hm') hmY hme
      obtain ⟨m'', ho, hO⟩ := mem_closure_iff.1 (hBO hm') _ (isOpen_interior.preimage he) hint
      obtain ⟨n, ⟨hnY, hnO⟩, hn⟩ := interior_subset (show e m'' ∈ interior _ from ho)
      exact hnO (hinj hnY (hBY (hOB hO)) hn ▸ hO)

/-- Whether a point is on the boundary of a list depends only on its carrier. -/
theorem mem_edgeSet_of_support {c : ℕ × List (List ℕ)}
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {z z' : Fin (c.1 + 1) → ℝ}
    (hz : z ∈ edgeSet (tetrahedraSpace c)) (hz' : z' ∈ tetrahedraSpace c)
    (hsupp : ∀ i, z i = 0 → z' i = 0) : z' ∈ edgeSet (tetrahedraSpace c) := by
  classical
  rw [edgeSet, Haken.image_boundary_eq_sideSpace hman, space_spanComplex, mem_iUnion₂] at hz ⊢
  obtain ⟨w, hw, hzw⟩ := hz
  obtain ⟨l, -, h1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz'
  exact ⟨w, hw, h1, fun i hi => hsupp i (hzw.2 i hi)⟩

namespace IsBandCollapse

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ} {dZ : ℕ × List (List ℕ)}
  {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}

/-- **The boundary of the list of a cut** lies over the old boundary and the surface. -/
theorem edgeSet_eq (hc : IsBandCollapse d V y dZ L Q) (hd : IsTetrahedronList d)
    (hy : IsTargetCut s j d V y) (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    edgeSet (tetrahedraSpace dZ) =
      tetrahedraSpace dZ ∩ Q ⁻¹' (edgeSet (tetrahedraSpace d) ∪ placedBand V y {0}) := by
  classical
  obtain ⟨e, he⟩ := hemb
  have : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  set C : Set (tetrahedraSpace d) := Subtype.val ⁻¹' cutComplement V y with hCdef
  set O : Set (tetrahedraSpace d) := Subtype.val ⁻¹' placedBand V y {r | |r| < 1 / 4}
  set B : Set (tetrahedraSpace d) := Subtype.val ⁻¹' placedBand V y {r | |r| ≤ 1 / 4}
  have hcutY : cutComplement V y ⊆ tetrahedraSpace d := cutComplement_subset_space hd hy.label y
  obtain ⟨h₁, h₂, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  have hCO : C = univ \ O := by
    ext ⟨z, hz⟩
    rw [Set.mem_sdiff, and_iff_right (mem_univ _)]
    constructor
    · intro h hb
      obtain ⟨u, a, ha, he⟩ := mem_iUnion.1 (show z ∈ cutComplement V y from h)
      obtain ⟨u', a', ha', he'⟩ := mem_iUnion.1 hb
      exact ha ((hy.numbers.mem_flatBand_iff h₁ h₂ (he'.trans he.symm)).2 ha')
    · intro h
      rw [← iUnion_placeMap_eq_space hd hy.label] at hz
      obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨t, ⟨w, hw⟩, fun hb => h (mem_iUnion.2 ⟨t, _, hb, rfl⟩), rfl⟩
  have hBc : IsCompact B := by
    refine (IsClosed.preimage continuous_subtype_val (IsCompact.isClosed ?_)).isCompact
    refine isCompact_iUnion fun t => (IsClosed.isCompact ?_).image
      ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)
    rw [show flatBand y t {r | |r| ≤ 1 / 4} =
      ⋃ (k : Fin 7) (i : Fin (y (t, k.castLE (by norm_num)))),
        {w : stdSimplex ℝ (Fin 4) | |discLevel y t k w - ((i : ℕ) + 1)| ≤ 1 / 4} from ext fun w =>
      ⟨fun ⟨k, i, hi, hr⟩ => mem_iUnion₂.2 ⟨k, ⟨i, hi⟩, hr⟩, fun hw => by
        obtain ⟨k, i, hr⟩ := mem_iUnion₂.1 hw
        exact ⟨k, i, i.isLt, hr⟩⟩]
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun i =>
      isClosed_le (((by simp only [discLevel_eq_sum]; exact continuous_finsetSum _ fun b _ =>
        ((continuous_apply b).comp continuous_subtype_val).mul continuous_const :
        Continuous fun w : stdSimplex ℝ (Fin 4) => discLevel y t k w)).sub continuous_const).abs
        continuous_const
  have hOB : O ⊆ B := fun z hz => by
    obtain ⟨t, w, ⟨k, i, hi, hr⟩, hw⟩ :=
      mem_iUnion.1 (show (z : Fin (d.1 + 1) → ℝ) ∈ placedBand V y _ from hz)
    exact mem_iUnion.2 ⟨t, w, ⟨k, i, hi, le_of_lt (show |_| < (1 : ℝ) / 4 from hr)⟩, hw⟩
  have hBO : B ⊆ closure O := by
    rintro ⟨z, hz⟩ hzB
    obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 (show z ∈ placedBand V y _ from hzB)
    rw [closure_subtype]
    refine closure_mono ?_ (image_closure_subset_closure_image
      ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)
      (mem_image_of_mem _ (flatBand_subset_closure hy.numbers.numbers t hw)))
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨⟨_, iUnion_placeMap_eq_space hd hy.label ▸
      mem_iUnion.2 ⟨t, _, w'.2, rfl⟩⟩, mem_iUnion.2 ⟨t, w', hw', rfl⟩, rfl⟩
  -- both seen in space
  have himg : ∀ S : Set (tetrahedraSpace d), IsEmbedding (S.domRestrict e) := fun S =>
    he.comp .subtypeVal
  have hedge : ∀ S : Set (tetrahedraSpace d), IsCompact S →
      TopManifold.IsTopologicalManifold 3 S → e '' edgeSet S = frontier (e '' S) := by
    intro S hS hman
    obtain ⟨φ, -⟩ := exists_homeomorph_image (himg S)
    rw [← edgeSet_image (himg S), edgeSet,
      boundary_eq_preimage_frontier (hman.of_homeomorph φ), Subtype.image_preimage_coe,
      inter_eq_right]
    exact (hS.image he.continuous).isClosed.frontier_subset
  have hvalC : Subtype.val '' C = cutComplement V y := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact hcutY
  have hresC : IsEmbedding (C.domRestrict Subtype.val) :=
    IsEmbedding.subtypeVal.comp .subtypeVal
  obtain ⟨φC, -⟩ := exists_homeomorph_image hresC
  have hCman : TopManifold.IsTopologicalManifold 3 C :=
    hy.isManifold.of_homeomorph (φC.trans (Homeomorph.setCongr hvalC)).symm
  have hCc : IsCompact C := by
    have h : IsClosed (cutComplement V y) := by
      rw [← hc.image_place]
      exact ((isCompact_iff_compactSpace.2 inferInstance).image
        L.continuous_of_finiteDimensional).isClosed
    exact (h.preimage continuous_subtype_val).isCompact
  obtain ⟨φY, -⟩ := exists_homeomorph_image (himg univ)
  have hmanU : TopManifold.IsTopologicalManifold 3 (univ : Set (tetrahedraSpace d)) :=
    hman.of_homeomorph (Homeomorph.Set.univ _).symm
  have hedgeC : edgeSet C = C ∩ (edgeSet univ ∪ B) := by
    apply he.injective.image_injective
    rw [hedge C hCc hCman, Set.image_inter he.injective, image_union,
      hedge univ isCompact_univ hmanU, hCO]
    exact frontier_image_sdiff he.continuous he.injective.injOn (subset_univ _) hOB hBO hBc
      (hCO ▸ hCc)
  have hedgeCut : edgeSet (cutComplement V y) =
      cutComplement V y ∩ (edgeSet (tetrahedraSpace d) ∪ placedBand V y {r | |r| ≤ 1 / 4}) := by
    rw [← hvalC, edgeSet_image hresC, hedgeC, Set.image_inter Subtype.val_injective, image_union,
      Subtype.image_preimage_coe, Subtype.image_preimage_coe]
    have hu : Subtype.val '' edgeSet (univ : Set (tetrahedraSpace d)) =
        edgeSet (tetrahedraSpace d) := by
      rw [← edgeSet_image (IsEmbedding.subtypeVal.comp .subtypeVal), image_univ,
        Subtype.range_coe]
    rw [hu]
    ext z
    simp only [mem_inter_iff, mem_union]
    tauto
  -- pulled to the list
  have hL : IsEmbedding ((tetrahedraSpace dZ).domRestrict L) :=
    ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
      hc.injOn_place.injective).isEmbedding
  have hLedge : edgeSet (cutComplement V y) = L '' edgeSet (tetrahedraSpace dZ) := by
    rw [← hc.image_place, edgeSet_image hL]
  ext u
  constructor
  · intro hu
    have huS := edgeSet_subset _ hu
    refine ⟨huS, ?_⟩
    obtain ⟨-, h | h⟩ := hedgeCut.subset
      (hLedge.superset (mem_image_of_mem L hu))
    · exact Or.inl (mem_edgeSet_of_support hman h (hc.mapsTo huS) fun i => (hc.supp u huS i).2)
    · exact Or.inr ((hc.band u huS).2 h)
  · rintro ⟨huS, hu⟩
    have hcut := hc.image_place.subset (mem_image_of_mem L huS)
    have h : L u ∈ edgeSet (cutComplement V y) := by
      rw [hedgeCut]
      refine ⟨hcut, hu.imp (fun h => ?_) fun h => (hc.band u huS).1 h⟩
      exact mem_edgeSet_of_support hman h (hcutY hcut) fun i => (hc.supp u huS i).1
    obtain ⟨v, hv, hve⟩ := hLedge.subset h
    rwa [← hc.injOn_place (edgeSet_subset _ hv) huS hve]

end IsBandCollapse

end LowDimensionalTopology.Tower
