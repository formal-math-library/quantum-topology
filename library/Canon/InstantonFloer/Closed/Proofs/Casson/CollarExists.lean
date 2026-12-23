/-
Collar layers exist over the middle surface of a Heegaard flow.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarDisc
import Canon.InstantonFloer.Closed.Proofs.Casson.SideCuts
import Canon.InstantonFloer.Closed.Proofs.Casson.TwistBandExists
import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# Existence of collar layers

The middle surface of a Heegaard flow has its collar, and the slabs over the saddles of each index
cut the side below and the side above into balls.  So a basis of the surface with the sense of a
boundary gives collar layers, whose words are those of the basis in any free generators of the
sides, up to automorphisms of the free groups.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_simplyConnected_slabs`
* `FarTopology.InstantonClosed.Casson.exists_collarLayers`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

open Canon

/-- The side below the middle surface is cut by slabs over the saddles of index one into a simply
connected piece. -/
theorem exists_simplyConnected_slabs {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}
    (m : H.MiddleSurface) {g : ℕ} (hg : (H.zeros 1).card = g) :
    ∃ s : Fin g → SlabDom → M.carrier,
      SlabsInBody s (m.sideBelow 0) (m.collar '' (univ ×ˢ {0})) ∧
      IsSimplyConnected (slabComplement s (m.sideBelow 0)) := by
  let e : Fin g ≃ H.zeros 1 := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hg)).symm
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  set f := (H.isFlow.timeDiffeo (-c)).toHomeomorph
  have hU : f '' m.sideBelow c = m.sideBelow 0 := by
    rw [m.sideBelow_eq c, m.sideBelow_eq 0,
      show H.flow (-(0 : ℝ)) = id from funext fun x => by rw [neg_zero, H.isFlow.map_zero]; rfl,
      preimage_id]
    exact image_preimage_eq _ f.surjective
  have hF : f '' (m.collar '' (univ ×ˢ {c})) = m.collar '' (univ ×ˢ {0}) := by
    simp only [prod_singleton, image_image]
    exact image_congr fun p _ => (m.flow_collar p c (-c)).trans (by rw [neg_add_cancel])
  obtain ⟨hman, hbd⟩ := m.isTopologicalManifoldWithBoundary_sideBelow 0
  refine ⟨fun i => f ∘ B.slab (e i) c,
    { isManifold := hman
      isCompact := m.isCompact_sideBelow 0
      boundary_eq := hbd
      isEmbedding := fun i => f.isEmbedding.comp ((B.continuous_slab (e i)).isClosedEmbedding
        fun w w' h => (B.slab_injective (e i) hc h).2).isEmbedding
      range_subset := fun i => range_subset_iff.2 fun w =>
        hU ▸ mem_image_of_mem f (B.slab_mem_sideBelow hc (e i) w)
      mem_iff := fun i w => by
        rw [← hF, comp_apply, f.injective.mem_set_image, B.slab_mem_level_iff hc]
      disjoint := fun i j hij => disjoint_left.2 fun x ⟨w, hw⟩ ⟨w', hw'⟩ => hij (e.injective
        (B.slab_injective (e i) hc (f.injective (hw.trans hw'.symm))).1) }, ?_⟩
  have hcomp : slabComplement (fun i => f ∘ B.slab (e i) c) (m.sideBelow 0) =
      f '' B.slabFreePart c := by
    simp only [slabComplement, HeegaardFlow.MiddleSurface.SaddleBands.slabFreePart,
      image_sdiff f.injective, image_iUnion, hU, slabInterior,
      HeegaardFlow.MiddleSurface.SaddleBands.openSlab, image_comp]
    exact congrArg _ (e.surjective.iUnion_comp fun q =>
      f '' (B.slab q c '' {w | |(w.2 : ℝ)| < 1}))
  obtain ⟨E, hE⟩ := H.exists_isBasinChart
  obtain ⟨φ, -⟩ := B.exists_homeomorph_slabFreePart hc hE
  rw [hcomp, f.isEmbedding.isSimplyConnected_image]
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact φ.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A loop of a surface carried into a side, in free generators at either end of a path. -/
theorem symm_map_comp_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : ℕ} (i : C(X, Y)) (f : C(Z, X)) {z : X} {p : Z} (c : Path z (f p))
    {w : FundamentalGroup Z p} {x : FundamentalGroup X z}
    (h : FundamentalGroup.map f p w = FundamentalGroup.fundamentalGroupMulEquivOfPath c x)
    (free : FreeGroup (Fin g) ≃* FundamentalGroup Y (i (f p)))
    (e : FreeGroup (Fin g) ≃* FundamentalGroup Y (i z)) :
    free.symm (FundamentalGroup.map (i.comp f) p w) =
      ((e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath (c.map i.continuous))).trans
        free.symm) (e.symm (FundamentalGroup.map i z x)) := by
  refine congrArg free.symm ?_
  show FundamentalGroup.map (i.comp f) p w =
    FundamentalGroup.fundamentalGroupMulEquivOfPath _ (e (e.symm _))
  rw [MulEquiv.apply_symm_apply, ← Canon.map_equivOfPath, ← h]
  exact Canon.fundamentalGroup_map_comp i f w

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Collar layers exist.**  Over the middle surface of a Heegaard flow a basis of the surface
with the sense of a boundary gives collar layers, with its words in any free generators of the
sides up to automorphisms of the free groups. -/
theorem exists_collarLayers
    {D : HeegaardFlow ({ carrier := M, orientation := o.toOther } : ClosedOrientedManifold 3)}
    (S : D.MiddleSurface) {g : ℕ} (hg : (D.zeros 1).card = g) {U V : Set M}
    (hU : U = S.sideBelow 0) (hV : V = S.reverse.sideBelow 0) {z : ↥(U ∩ V)}
    {x : Fin g × Fin 2 → FundamentalGroup ↥(U ∩ V) z}
    (hx : CharacterVariety.IsStandardSurfaceGenerators (fun i => x (i, 0)) fun i => x (i, 1))
    (hb : Bridge.HasBoundaryBasis o U V x)
    (eU : FreeGroup (Fin g) ≃* FundamentalGroup ↥U (Set.inclusion Set.inter_subset_left z))
    (eV : FreeGroup (Fin g) ≃* FundamentalGroup ↥V (Set.inclusion Set.inter_subset_right z)) :
    ∃ (C : CollarLayers o g) (αU αV : FreeGroup (Fin g) ≃* FreeGroup (Fin g)),
      (∀ j, C.leftWord j = αU (eU.symm (FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ z
        (x j)))) ∧
      ∀ j, C.rightWord j = αV (eV.symm (FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ z
        (x j))) := by
  subst hU hV
  have := S.connectedSpace
  have hs : IsHeegaardSplitting g (S.sideBelow 0) (S.reverse.sideBelow 0) := by
    have h := S.isHeegaardSplitting 0
    rwa [neg_zero, hg] at h
  have hl : ∀ p t, S.collar (p, t) ∈ S.sideBelow 0 ↔ t ≤ 0 := fun p t => S.collar_mem_sideBelow_iff
  have hr : ∀ p t, S.collar (p, t) ∈ S.reverse.sideBelow 0 ↔ 0 ≤ t := fun p t => by
    have h := S.reverse.collar_mem_sideBelow_iff (c := 0) (z := (p, -t))
    rw [show S.reverse.collar (p, -t) = S.collar (p, t) from
      (S.reverse_collar p (-t)).trans (by rw [neg_neg])] at h
    exact h.trans neg_nonpos
  have hsub : S.sideBelow 0 ∩ S.reverse.sideBelow 0 ⊆ S.collar '' (univ ×ˢ {0}) := by
    have h := S.sideBelow_inter_reverse 0
    rw [neg_zero] at h
    exact h.le
  let f : C(S.surface.carrier, ↥(S.sideBelow 0 ∩ S.reverse.sideBelow 0)) :=
    ⟨fun p => ⟨S.collar (p, 0), (hl p 0).2 le_rfl, (hr p 0).2 le_rfl⟩,
      (S.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hf : Bijective f := by
    refine ⟨fun p q h => congrArg Prod.fst (S.injective (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := hsub y.2
    exact ⟨p, Subtype.ext hp⟩
  let e : S.surface.carrier ≃ₜ ↥(S.sideBelow 0 ∩ S.reverse.sideBelow 0) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous
  let p₀ := e.symm z
  obtain ⟨disc, hd, hp, θ, c, hgen, hR⟩ := exists_puncturedBasis_disc hs S.isLocalDiffeomorph
    S.injective S.preservesOrientation hl hr e (fun p => rfl) hb p₀
  let gen : Fin g × Fin 2 → FundamentalGroup S.surface.carrier p₀ := fun j =>
    FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(({disc 0}ᶜ : Set _), S.surface.carrier)) _
      (θ (FreeGroup.of j))
  let Φ := MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph e p₀)
  have hgen' : ∀ j, gen j = Φ.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath c (x j)) :=
    fun j => Φ.eq_symm_apply.2 (hgen j)
  have hstd : CharacterVariety.IsStandardSurfaceGenerators
      (fun i => gen (i, 0)) fun i => gen (i, 1) := by
    have h := hx.map ((FundamentalGroup.fundamentalGroupMulEquivOfPath c).trans Φ.symm).bijective
      (f := ((FundamentalGroup.fundamentalGroupMulEquivOfPath c).trans Φ.symm).toMonoidHom)
    simp only [hgen']
    exact h
  obtain ⟨s, hs', hsc⟩ := exists_simplyConnected_slabs S hg
  obtain ⟨free, cut, hcut⟩ := exists_isCutSystem S.isLocalDiffeomorph S.injective hl
    hs.isHandlebody_left hs' hsc (Set.inclusion Set.inter_subset_left (f p₀))
  have hg' : (D.reverse.zeros 1).card = g := by
    rw [← hg, ← S.card_zeros_two]
    exact congrArg Finset.card (D.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))
  obtain ⟨s', hs'', hsc'⟩ := exists_simplyConnected_slabs S.reverse hg'
  obtain ⟨free', cut', hcut'⟩ := exists_isCutSystem (collar := S.reverse.collar)
    S.reverse.isLocalDiffeomorph S.reverse.injective (fun p t => S.reverse.collar_mem_sideBelow_iff)
    hs.isHandlebody_right hs'' hsc' (Set.inclusion Set.inter_subset_right (f p₀))
  have hrange : range S.reverse.collar = range S.collar :=
    Set.ext fun y => ⟨fun ⟨⟨p, t⟩, h⟩ => ⟨(p, -t), (S.reverse_collar p t).symm.trans h⟩,
      fun ⟨⟨p, t⟩, h⟩ => ⟨(p, -t), (S.reverse_collar p (-t)).trans (by rwa [neg_neg])⟩⟩
  rw [hrange] at hcut'
  let C : CollarLayers o g :=
    { U := S.sideBelow 0
      V := S.reverse.sideBelow 0
      splitting := hs
      surface := S.surface.carrier
      orientation := S.surface.orientation
      collar := S.collar
      isLocalDiffeomorph := S.isLocalDiffeomorph
      injective := S.injective
      preservesOrientation := S.preservesOrientation
      collar_mem_left := hl
      collar_mem_right := hr
      inter_subset := hsub
      inclusion := f
      coe_inclusion := fun p => rfl
      base := p₀
      generators := gen
      isStandard_generators := hstd
      freeLeft := free
      freeRight := free'
      disc := disc
      isLocalDiffeomorph_disc := hd.isLocalDiffeomorph
      injective_disc := hd.isOpenEmbedding.injective
      preservesOrientation_disc := fun v => hd.preservesOrientationAt v
      base_notMem_disc := hp
      puncturedBasis := θ
      map_puncturedBasis := fun j => rfl
      representsLoop_puncturedBasis := hR
      band := fun T => (exists_twistBand S.surface.orientation hstd T).some
      leftCut := cut
      isCutSystem_left := hcut
      rightCut := cut'
      isCutSystem_right := hcut' }
  let iU : C(↥(S.sideBelow 0 ∩ S.reverse.sideBelow 0), ↥(S.sideBelow 0)) :=
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  let iV : C(↥(S.sideBelow 0 ∩ S.reverse.sideBelow 0), ↥(S.reverse.sideBelow 0)) :=
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
  exact ⟨C, _, _, fun j => symm_map_comp_eq iU f c (hgen j) free eU,
    fun j => symm_map_comp_eq iV f c (hgen j) free' eV⟩

end FarTopology.InstantonClosed.Casson

end
