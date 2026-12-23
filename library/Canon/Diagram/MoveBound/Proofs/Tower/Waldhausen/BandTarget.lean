/-
The cut of a target along a level of a family of bands.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandLevel
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Bottom
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutInjective
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Entry
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetStep

/-!
# The target cut along a band family

A bounded injective family of bands whose components meet the boundary gives, at one of its levels
and after a subdivision, the cut of a target; the height is that of what the open bands leave.

## Main results

* `LowDimensionalTopology.Tower.IsBandFamily.exists_target`: the cut along an injective family.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A three-manifold that embeds in space is orientable. -/
theorem isOrientableManifold_of_embedding {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] (hY : TopManifold.IsTopologicalManifold 3 Y)
    (hemb : ∃ e : Y → EuclideanSpace ℝ (Fin 3), IsEmbedding e) :
    Canon.IsOrientableManifold 3 Y := by
  obtain ⟨e, he⟩ := hemb
  have := hY.t2Space
  have hr : TopManifold.IsTopologicalManifold 3 (range e) := hY.of_homeomorph he.toHomeomorph
  exact (isOrientableManifold_of_space hr (closure_nonempty_iff.1 ((range_nonempty e).mono
    (subset_closure_interior_of_manifold hr)))).of_homeomorph he.toHomeomorph.symm

/-- A homeomorphism carries irreducibility along. -/
private theorem isIrreducible_of_homeomorph_band {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : Manifold3.IsIrreducible X) (h : X ≃ₜ Y) :
    Manifold3.IsIrreducible Y := fun c hc => by
  obtain ⟨f, hf, ho, hS⟩ := hX (h.symm ∘ c) (h.symm.isOpenEmbedding.comp hc)
  refine ⟨h ∘ f, h.isEmbedding.comp hf, ?_, ?_⟩
  · rw [Set.image_comp]
    exact h.isOpenMap _ ho
  · rw [Set.image_comp, hS]
    ext y
    simp

/-- The height is invariant under homeomorphisms. -/
private theorem hasLevelHeight_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] {k : ℕ} (h : HasLevelHeight k X) (e : X ≃ₜ Y) :
    HasLevelHeight k Y := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, ?_, h.imp_right fun h => ⟨h.1, ?_⟩⟩
  · first
      | exact hj.of_homeomorph e
      | exact hj.of_homeomorph e.symm
  · have hE : edgeSet (univ : Set Y) = e '' edgeSet (univ : Set X) := by
      rw [← edgeSet_image (e.isEmbedding.comp IsEmbedding.subtypeVal),
        image_univ_of_surjective e.surjective]
    have he : IsEmbedding ((univ : Set X).domRestrict (⇑e)) :=
      e.isEmbedding.comp IsEmbedding.subtypeVal
    have h' := discsRetreat_image he (subset_univ _) h.2
    rwa [image_univ_of_surjective e.surjective, ← hE] at h'

/-- **The cut of a target along an injective family of bands with edge.** -/
theorem IsBandFamily.exists_target {dY : ℕ × List (List ℕ)} {s K k : ℕ}
    {S : Set (tetrahedraSpace dY)} {c : S × ℝ → tetrahedraSpace dY}
    (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hb : IsBandFamily K S c) (hne : S.Nonempty) (hinj : DiscsRetreat univ S)
    (hedge : ∀ x : S, ∃ w ∈ connectedComponent x,
      (w : tetrahedraSpace dY) ∈ edgeSet (univ : Set (tetrahedraSpace dY)))
    (hmanC : TopManifold.IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ)
    (hk : HasLevelHeight k ↥(c '' {p | |p.2| < 1})ᶜ) :
    ∃ d R V y, IsSubdividedTarget (iteratedExp 4 (s + K + 10)) dY d R ∧
      IsTargetCut (iteratedExp 4 (s + K + 10)) k d V y := by
  have := compactSpace_tetrahedraSpace (d := dY)
  obtain ⟨z, hz⟩ := hne
  have : Nonempty (tetrahedraSpace dY) := ⟨z⟩
  obtain ⟨hirrC, -, hlev⟩ := hb.cut_of_injective hman hirr hinj hedge
  obtain ⟨a, ha, d, R, V, y, hR, hV, hy, hw, honce, hpos, hν, Φ, hΦ⟩ :=
    hb.exists_level hdY hs hl
  obtain ⟨χ⟩ := hb.nonempty_homeomorph_cutComplement (abs_lt.2 ha) hR.isList
    (isOrientableManifold_of_embedding hman hemb) hV hy hν Φ hΦ
  have hband : placedBand V y {0} = Subtype.val '' (Φ.symm '' (c '' {p | p.2 = a})) := by
    rw [← hΦ, ← image_comp Φ.symm, Φ.symm_comp_self, image_id, image_preimage_eq_of_subset]
    intro q hq
    obtain ⟨t, v, -, rfl⟩ := mem_iUnion.1 hq
    rw [Subtype.range_coe, ← iUnion_placeMap_eq_space hR.isList hV]
    exact mem_iUnion.2 ⟨t, mem_image_of_mem _ v.2⟩
  have hedged : edgeSet (tetrahedraSpace d) =
      Subtype.val '' (Φ.symm '' edgeSet (univ : Set (tetrahedraSpace dY))) := by
    rw [← edgeSet_image (Φ.symm.isEmbedding.comp IsEmbedding.subtypeVal),
      image_univ_of_surjective Φ.symm.surjective,
      ← edgeSet_image (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), Subtype.coe_image_univ]
  have := hmanC.t2Space
  refine ⟨d, R, V, y, hR, {
    label := hV
    numbers := hy
    weight_le := fun t => (hw t).trans
      (le_trans (by omega) (self_le_iteratedExp 4 (s + K + 10)))
    once := honce
    two_sided := hpos
    nonempty := hband ▸ ⟨_, mem_image_of_mem _
      (mem_image_of_mem _ (mem_image_of_mem c (show (⟨⟨z, hz⟩, a⟩ : S × ℝ).2 = a from rfl)))⟩
    meets_boundary := fun q hq => ?_
    discsRetreat := ?_
    isManifold := hmanC.of_homeomorph χ.symm
    isIrreducible := isIrreducible_of_homeomorph_band hirrC χ.symm
    height := hasLevelHeight_of_homeomorph hk χ.symm }⟩
  · rw [hband] at hq ⊢
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hq
    obtain ⟨u, hu, hue⟩ := (hlev a ha).2 p hp
    refine ⟨(Φ.symm u).1, ?_, ?_⟩
    · rw [← image_connectedComponentIn_val (mem_image_of_mem _ hp),
        ← Φ.symm.image_connectedComponentIn hp]
      exact mem_image_of_mem _ (mem_image_of_mem _ hu)
    · rw [hedged]
      exact mem_image_of_mem _ (mem_image_of_mem _ hue)
  · have hΦe : IsEmbedding ((univ : Set (tetrahedraSpace dY)).domRestrict
        (Subtype.val ∘ Φ.symm)) :=
      (IsEmbedding.subtypeVal.comp Φ.symm.isEmbedding).comp IsEmbedding.subtypeVal
    have h := discsRetreat_image hΦe (subset_univ _) (hlev a ha).1
    rwa [image_comp, image_comp, ← hband, image_univ_of_surjective Φ.symm.surjective,
      Subtype.coe_image_univ] at h

end LowDimensionalTopology.Tower
