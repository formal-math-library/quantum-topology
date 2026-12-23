/-
Towers of cuts are carried along homeomorphisms.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTower
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Hierarchy.Proofs.WitnessImage
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset

/-!
# Towers of cuts along homeomorphisms

A homeomorphism carries a marking to its image and a cut of the source to a cut of the target with
the same cut space, so only the first cut of a tower changes.

## Main definitions

* `Manifold3.Pattern.Marking.image`: the image of a marking.

## Main results

* `Manifold3.Pattern.HasCutTower.of_homeomorph`.
-/

noncomputable section

open Set TopManifold Topology
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' Y : Type}

/-- The image of a marking. -/
def Marking.image (f : X → Y) (m : Marking X) : Marking Y :=
  ⟨f '' m.cusp, f '' m.sides, f '' m.traces, f '' m.vertices,
    (fun σ => (f ∘ σ.1, f ∘ σ.2)) '' m.left⟩

/-- The left pairs of an image. -/
theorem Marking.mem_left_image {f : X → Y} (hf : Function.Injective f) (m : Marking X)
    {α γ : unitInterval → X} : (f ∘ α, f ∘ γ) ∈ (m.image f).left ↔ (α, γ) ∈ m.left :=
  ⟨fun ⟨σ, hσ, h⟩ => by
    rwa [← show σ = (α, γ) from Prod.ext (hf.comp_left (congrArg Prod.fst h))
      (hf.comp_left (congrArg Prod.snd h))],
    fun h => ⟨(α, γ), h, rfl⟩⟩

variable [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- The patterned part of the image is the image of the patterned part. -/
theorem Marking.patterned_image (e : X ≃ₜ Y) (m : Marking X) :
    (m.image e).patterned = e '' m.patterned := by
  rw [Marking.patterned, Marking.patterned, e.image_closure, image_sdiff e.injective,
    TopManifold.image_boundary]
  rfl

/-- A collared set is carried along a homeomorphism. -/
def imageCut (e : X ≃ₜ Y) (C : Canon.TwoSidedCut X) : Canon.TwoSidedCut Y where
  surface := e '' C.surface
  collar := e ∘ C.collar ∘ ((e.image C.surface).symm.prodCongr (Homeomorph.refl ℝ))
  isCompact := C.isCompact.image e.continuous
  isOpenEmbedding := e.isOpenEmbedding.comp
    (C.isOpenEmbedding.comp (Homeomorph.isOpenEmbedding _))
  collar_zero s := (congrArg e (C.collar_zero _)).trans
    (congrArg Subtype.val ((e.image C.surface).apply_symm_apply s))

/-- A splitting followed by a homeomorphism is a splitting. -/
theorem isSplitting_homeomorph_comp {q : X' → X} {S : Set X} {A B : Set X'}
    (h : IsSplitting q S A B) (e : X ≃ₜ Y) : IsSplitting (e ∘ q) (e '' S) A B := by
  have hS : e ⁻¹' (e '' S) = S := e.injective.preimage_image S
  refine ⟨e.continuous.comp h.continuous, e.surjective.comp h.surjective, h.isClosed_left,
    h.isClosed_right, h.disjoint, by rw [image_comp, h.image_left],
    by rw [image_comp, h.image_right], e.injective.comp_injOn h.injOn_left,
    e.injective.comp_injOn h.injOn_right, by rw [preimage_comp, hS, h.preimage_eq], ?_, ?_⟩
  · rw [preimage_comp, preimage_compl, hS]
    exact e.injective.comp_injOn h.injOn_compl
  · rw [preimage_comp, TopManifold.preimage_boundary, h.boundary_eq]

/-- Components of images are images of components, empty ones included. -/
theorem connectedComponentIn_image (e : X ≃ₜ Y) (F : Set X) (x : X) :
    connectedComponentIn (e '' F) (e x) = e '' connectedComponentIn F x := by
  by_cases hx : x ∈ F
  · exact (e.image_connectedComponentIn hx).symm
  · rw [connectedComponentIn_eq_empty hx, image_empty,
      connectedComponentIn_eq_empty (mt e.injective.mem_set_image.1 hx)]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Coverings with the same deck transformations have the same indices of stabilisers. -/
theorem relIndex_stabilizer_congr {W : Type} [TopologicalSpace W] {p : W → X} {p' : W → Y}
    (h : Canon.deckTransformations p = Canon.deckTransformations p') (s t : Set W) :
    (MulAction.stabilizer (Canon.deckTransformations p) s).relIndex
        (MulAction.stabilizer (Canon.deckTransformations p) t) =
      (MulAction.stabilizer (Canon.deckTransformations p') s).relIndex
        (MulAction.stabilizer (Canon.deckTransformations p') t) := by
  have key : ∀ u : Set W, (MulAction.stabilizer (Canon.deckTransformations p) u).map
      (MulEquiv.subgroupCongr h).toMonoidHom =
      MulAction.stabilizer (Canon.deckTransformations p') u := fun u => by
    ext g
    rw [Subgroup.mem_map_equiv]
    exact Iff.rfl
  rw [← key s, ← key t, Subgroup.relIndex_map_map_of_injective _ _ (MulEquiv.injective _)]

/-- A cut followed by a homeomorphism is a cut of the image marking. -/
def Cut.image {m : Marking X} {m' : Marking X'} (c : Cut m m') (e : X ≃ₜ Y)
    (hY : IsTopologicalManifold 3 Y) : Cut (m.image e) m' := by
  have hpre : ∀ s : Set X, (e ∘ c.q) ⁻¹' (e '' s) = c.q ⁻¹' s := fun s => by
    rw [preimage_comp, e.injective.preimage_image]
  have hrim : e '' c.C.surface ∩ boundary 3 Y = e '' (c.C.surface ∩ boundary 3 X) := by
    rw [image_inter e.injective, TopManifold.image_boundary]
  have hcover : ∀ (W : Type) [TopologicalSpace W] (p : W → Y), Canon.IsUniversalCover p →
      Canon.IsUniversalCover (e.symm ∘ p) := fun W _ p hp =>
    ⟨hp.isCoveringMap.homeomorph_comp e.symm, e.symm.surjective.comp hp.surjective,
      hp.simplyConnectedSpace⟩
  have hlift : ∀ {W : Type} (p : W → Y) (s : Set X), p ⁻¹' (e '' s) = (e.symm ∘ p) ⁻¹' s :=
    fun p s => by rw [preimage_comp, e.preimage_symm]
  refine
    { C := imageCut e c.C
      q := e ∘ c.q
      A := c.A
      B := c.B
      splitting := isSplitting_homeomorph_comp c.splitting e
      isManifold := c.isManifold
      witness := NormalSurfaces.Haken.Hierarchy.isWitness_image_of_isOpenEmbedding c.witness
        e.isOpenEmbedding e.isClosedEmbedding.isClosed_range hY
      meets_boundary := ?_
      injective := c.injective.image e
      isClosed_cusp := e.isClosedMap _ c.isClosed_cusp
      cusp_subset := (image_mono c.cusp_subset).trans (TopManifold.image_boundary e).le
      isClosed_sides := e.isClosedMap _ c.isClosed_sides
      locallyConnectedSpace_sides :=
        have := c.locallyConnectedSpace_sides
        (e.image m.sides).symm.isOpenEmbedding.locallyConnectedSpace
      sides_subset := image_mono c.sides_subset
      rim_frontier := by
        rw [m.patterned_image e]
        simp only [Marking.image, imageCut, ← image_inter e.injective]
        exact image_mono c.rim_frontier
      locallyConnectedSpace_patterned :=
        have := c.locallyConnectedSpace_patterned
        ((e.image m.patterned).trans
          (Homeomorph.setCongr (Marking.patterned_image e m).symm)).symm.isOpenEmbedding.locallyConnectedSpace
      isClosed_trace := e.isClosedMap _ c.isClosed_trace
      trace_subset := (image_mono c.trace_subset).trans (TopManifold.image_boundary e).le
      finite_vertices := c.finite_vertices.image e
      rim_subset := hrim.le.trans (image_mono c.rim_subset)
      rim_branch := ?_
      cusp_eq := c.cusp_eq.trans (hpre _).symm
      sides_eq := ?_
      left_eq := fun α γ hα hγ hA hb =>
        (c.left_eq α γ hα hγ hA hb).trans (m.mem_left_image e.injective).symm
      exists_triangulation := ?_
      vertices_subset := ?_
      vertices_old := by rw [Marking.image, hpre]; exact c.vertices_old
      vertices_rim := ?_
      vertices_old_rim := ?_
      once := ?_
      span := ?_
      rim_arc := ?_
      crossing := ?_
      outside_connected := ?_
      cusp_sides := ?_
      noAnnulus := ?_
      strips := ?_
      hyperbolic := ?_
      noProduct := ?_ }
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyb⟩ := c.meets_boundary x hx
    change (connectedComponentIn (e '' c.C.surface) (e x) ∩ _).Nonempty
    rw [connectedComponentIn_image]
    exact ⟨e y, mem_image_of_mem e hy, (TopManifold.image_boundary (n := 3) e).subset (mem_image_of_mem e hyb)⟩
  · change ∀ y ∈ e '' c.C.surface ∩ boundary 3 Y, y ∉ e '' m.vertices →
      connectedComponentIn (e '' m.traces \ e '' m.vertices) y ⊆ e '' c.C.surface
    rw [hrim, ← image_sdiff e.injective]
    rintro _ ⟨x, hx, rfl⟩ hv
    rw [connectedComponentIn_image]
    exact image_mono (c.rim_branch x hx fun h => hv (mem_image_of_mem e h))
  · refine c.sides_eq.trans ?_
    ext w
    simp only [mem_preimage, mem_union, mem_ofPred_eq, Function.comp_apply, Marking.image,
      imageCut, e.injective.mem_set_image, ← image_inter e.injective, connectedComponentIn_image,
      disjoint_image_iff e.injective]
  · obtain ⟨ι, hι, L, f, R, T, hRT, hd, hR, hT, hV, hRV, Pos, hPos, hco, hleft⟩ :=
      c.exists_triangulation
    have himg : ∀ s : Set L.stdRealization,
        Subtype.val '' (f.trans (e.image c.C.surface) '' s) = e '' (Subtype.val '' (f '' s)) :=
      fun s => by simp only [← image_comp]; rfl
    refine ⟨ι, hι, L, f.trans (e.image c.C.surface), R, T, hRT, hd, ?_, ?_, ?_,
      fun s hs i hi => mem_image_of_mem e (hRV s hs i hi), Pos, hPos, hco, ?_⟩
    · exact (himg _).trans ((congrArg (e '' ·) hR).trans hrim.symm)
    · refine hT.trans ?_
      simp only [Marking.image, imageCut, ← image_sdiff e.injective, hpre]
      exact congrArg (_ ∪ ·) ((hpre _).symm.trans (congrArg ((e ∘ c.q) ⁻¹' ·) (himg _).symm))
    · rw [image_comp]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := hV hx
      exact ⟨i, rfl⟩
    · intro i j k hp side α α' γ hα hγ hαe hmono hq hside hγ0
      obtain ⟨h1, h2⟩ := hleft i j k hp side α α' γ hα hγ hαe hmono
        (fun t => e.injective (hq t)) hside hγ0
      refine ⟨fun hs ⟨ε, hε, h⟩ => h1 hs ⟨ε, hε, fun t h0 ht => ?_⟩, fun hs hb hε => ?_⟩
      · obtain ⟨hA, z, hz, hz'⟩ := h t h0 ht
        exact ⟨hA, z, e.injective hz, hz'⟩
      · exact ⟨(m.mem_left_image e.injective).trans (h2 hs hb hε).1,
          (m.mem_left_image e.injective).trans (h2 hs hb hε).2⟩
  · change m'.vertices ⊆ (e ∘ c.q) ⁻¹' (e '' m.vertices ∪ e '' c.C.surface)
    rw [← image_union, hpre]
    exact c.vertices_subset
  · change m'.traces ∩ (e ∘ c.q) ⁻¹' (e '' c.C.surface ∩ boundary 3 Y) ⊆ m'.vertices
    rw [hrim, hpre]
    exact c.vertices_rim
  · rw [m.patterned_image e]
    change m'.vertices ∩ (e ∘ c.q) ⁻¹' (e '' c.C.surface ∩ boundary 3 Y) ⊆
      (e ∘ c.q) ⁻¹' (e '' m.vertices ∩ e '' m.patterned) ∪ m'.sides
    rw [hrim, ← image_inter e.injective, hpre, hpre]
    exact c.vertices_old_rim
  · intro W _ p hp u v
    simpa only [Marking.image, imageCut, hlift] using c.once W _ (hcover W p hp) u v
  · intro W _ p hp w hw
    simp only [m.patterned_image e] at hw ⊢
    simp only [Marking.image, imageCut, ← image_inter e.injective, ← image_union, hlift] at hw ⊢
    exact c.span W _ (hcover W p hp) w hw
  · intro W _ p hp w hw
    simp only [Marking.image, imageCut, ← image_inter e.injective, hlift] at hw ⊢
    obtain ⟨h₁, h₂⟩ := c.rim_arc W _ (hcover W p hp) w hw
    refine ⟨h₁, fun hd => (h₂ hd).imp_left fun h => ?_⟩
    rw [← e.apply_symm_apply (p w), connectedComponentIn_image, disjoint_image_iff e.injective]
    exact h
  · intro W _ p hp u w hu hw
    rw [m.patterned_image e]
    simp only [Marking.image, imageCut, ← image_compl_eq e.bijective,
      ← image_inter e.injective, ← image_union, ← image_sdiff e.injective, hlift]
    exact c.crossing W _ (hcover W p hp) u w
      (fun h => hu ((Set.ext_iff.1 (hlift p _) u).2 h)) ((Set.ext_iff.1 (hlift p _) w).1 hw)
  · rw [m.patterned_image e]
    simp only [Marking.image, ← image_inter e.injective]
    rintro _ ⟨x, hx, rfl⟩ U hU
    obtain ⟨N, hN, hNU, hN'⟩ := c.outside_connected x hx (e ⁻¹' U)
      (e.continuous.continuousAt hU)
    refine ⟨e '' N, e.isOpenMap.image_mem_nhds hN, image_subset_iff.2 hNU, ?_⟩
    rw [← TopManifold.image_boundary e, ← image_sdiff e.injective, ← image_inter e.injective]
    exact hN'.image e e.continuous.continuousOn
  · intro W _ p hp w hw hK
    rw [m.patterned_image e]
    simp only [Marking.image, hlift] at hw hK ⊢
    exact c.cusp_sides W _ (hcover W p hp) w hw hK
  · intro W _ p hp g hg a v ha hv hga hgv
    simp only [Marking.image, imageCut, hlift] at hga hgv ⊢
    refine c.noAnnulus W _ (hcover W p hp) ⟨g.1, fun w => congrArg e.symm (g.2 w)⟩
      (fun h => hg (Subtype.ext (congrArg Subtype.val h :))) a v
      ((Set.ext_iff.1 (hlift p _) a).1 ha) ((Set.ext_iff.1 (hlift p _) v).1 hv) hga hgv
  · intro W _ p hp
    have hdeck : Canon.deckTransformations p = Canon.deckTransformations (e.symm ∘ p) := by
      ext h
      exact forall_congr' fun w => e.symm.injective.eq_iff.symm
    have hmem : ∀ {w : W} {s : Set X}, p w ∈ e '' s ↔ e.symm (p w) ∈ s := fun {w s} =>
      Set.ext_iff.1 (hlift p s) w
    have himg : (e ∘ c.q) '' m'.sides = e '' (c.q '' m'.sides) := image_comp _ _ _
    intro g hg a v ha hv hva hga hgv
    simp only [Marking.image, imageCut, ← image_compl_eq e.bijective, hlift, himg] at hva hga hgv ⊢
    let φ : Canon.deckTransformations p →* Canon.deckTransformations (e.symm ∘ p) :=
      Subgroup.inclusion hdeck.le
    rcases c.strips W _ (hcover W p hp) (φ g)
        (fun h => hg (Subtype.ext (congrArg Subtype.val h :))) a v (fun h => ha (hmem.2 h))
        (hmem.1 hv) hva hga hgv with h | ⟨x, hx, y, hy, hne, heq, hle, hcyc⟩
    · exact .inl h
    refine .inr ⟨x, hx, y, hy, hne, heq, fun δ hδ => hle (x := φ δ) hδ, ?_⟩
    refine isCyclic_of_injective ((φ.comp (Subgroup.subtype _)).codRestrict
      (MulAction.stabilizer (Canon.deckTransformations (e.symm ∘ p))
          (connectedComponentIn ((e.symm ∘ p) ⁻¹' c.C.surfaceᶜ) a) ⊓
        MulAction.stabilizer (Canon.deckTransformations (e.symm ∘ p))
          (connectedComponentIn ((e.symm ∘ p) ⁻¹' m.cusp) v)) fun δ => by
      have h := δ.2
      simp only [← image_compl_eq e.bijective, hlift] at h
      exact h) ?_
    exact fun δ δ' h => Subtype.ext (Subgroup.inclusion_injective hdeck.le (congrArg Subtype.val h))
  · intro W _ p hp a ha
    have hdeck : Canon.deckTransformations (e.symm ∘ p) = Canon.deckTransformations p := by
      ext h
      exact forall_congr' fun w => e.symm.injective.eq_iff
    have hpat : (⟨e '' m.cusp, e '' m.sides, e '' m.traces, e '' m.vertices,
      (fun σ => (e ∘ σ.1, e ∘ σ.2)) '' m.left⟩ : Marking Y).patterned =
      e '' m.patterned := m.patterned_image e
    simp only [Marking.image, imageCut, hpat, ← image_inter e.injective, hlift] at ha ⊢
    rcases c.hyperbolic W _ (hcover W p hp) a ((Set.ext_iff.1 (hlift p _) a).1 ha) with
      ⟨g, g', hg, hg', hgg⟩ | h
    · exact .inl ⟨Subgroup.inclusion hdeck.le g, Subgroup.inclusion hdeck.le g', hg, hg',
        fun m n hm hn hc => hgg m n hm hn (Subgroup.inclusion_injective hdeck.le (by
          simpa only [map_mul, map_pow] using hc.eq))⟩
    · exact .inr h
  · intro W _ p hp a v ha hv hne
    have hdeck : Canon.deckTransformations (e.symm ∘ p) = Canon.deckTransformations p := by
      ext h
      exact forall_congr' fun w => e.symm.injective.eq_iff
    simp only [Marking.image, imageCut, ← image_compl_eq e.bijective, hlift] at hne ⊢
    rw [← relIndex_stabilizer_congr hdeck]
    have hmem : ∀ {w : W} {s : Set X}, p w ∈ e '' s ↔ e.symm (p w) ∈ s := fun {w s} =>
      Set.ext_iff.1 (hlift p s) w
    refine (c.noProduct W _ (hcover W p hp) a v (hmem.1 ha) (fun h => hv (hmem.2 h)) hne).imp_right
      fun h => ?_
    rwa [show (⟨e '' m.cusp, e '' m.sides, e '' m.traces, e '' m.vertices,
      (fun σ => (e ∘ σ.1, e ∘ σ.2)) '' m.left⟩ : Marking Y).patterned =
      e '' m.patterned from m.patterned_image e, ← image_sdiff e.injective, hlift]

/-- **Towers of cuts are carried along homeomorphisms.** -/
theorem HasCutTower.of_homeomorph {m : Marking X} (h : HasCutTower X m) (e : X ≃ₜ Y) :
    HasCutTower Y (m.image e) := by
  cases h with
  | ball f hcusp hsides hconn hoff =>
    refine .ball (f.trans e) (e.isClosed_image.2 hcusp) (e.isClosed_image.2 hsides) ?_ ?_
    · rw [Marking.patterned_image]
      exact hconn.image e e.continuous.continuousOn
    · rw [Marking.patterned_image]
      exact (hoff.image e).mono (image_sdiff e.injective _ _).le
  | cut hX hor hi c h =>
    have := e.t2Space
    have := e.compactSpace
    have := e.surjective.connectedSpace e.continuous
    exact .cut (hX.of_homeomorph e) (hor.of_homeomorph e)
      (hi.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
        e.symm.isClosedEmbedding.isClosed_range)
      (c.image e (hX.of_homeomorph e)) h

end Manifold3.Pattern

end
