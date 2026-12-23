/-
The group of a punctured level surface is locally indicable in its side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.CapLoop
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.CappedSurface
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.LevelPush
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.PunctureFill
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.TreeSpelling.SurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups

/-!
# Punctured level surfaces in their sides

The image of the group of a connected punctured level surface in the group of its side is locally
indicable.  When each killed curve dies where the punctures with killed small loops are put back,
the image is the group of that surface.  Otherwise a disc of the side gives a tree, and the
stabilisers come from pieces of the cut surface in the cut side, which have smaller genus or fewer
punctures with small loops alive.

## Main results

* `CyclicSurgery.isLocallyIndicable_punctured`
* `CyclicSurgery.LevelSide.isLocallyIndicable_range`
-/

noncomputable section

open Set Metric Function Topology Canon MulAction TopologicalSpace
open scoped Manifold ContDiff Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open TreeSpelling (IsLocallyIndicable)

namespace CyclicSurgery

/-- The group of a closed connected oriented surface without finitely many points is locally
indicable. -/
theorem isLocallyIndicable_punctured (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {R : Set S.carrier} (hR : R.Finite) (z : (Rᶜ : Set S.carrier)) :
    IsLocallyIndicable (FundamentalGroup (Rᶜ : Set S.carrier) z) := by
  have hfree : IsFreeGroup (FundamentalGroup (Rᶜ : Set S.carrier) z) →
      IsLocallyIndicable (FundamentalGroup (Rᶜ : Set S.carrier) z) := fun hG =>
    (TreeSpelling.isLocallyIndicable_freeGroup _).of_injective
      (IsFreeGroup.toFreeGroup _).toMonoidHom (IsFreeGroup.toFreeGroup _).injective
  rcases R.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · let e : ((∅ : Set S.carrier)ᶜ : Set S.carrier) ≃ₜ S.carrier :=
      (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ _)
    obtain ⟨c⟩ := e.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv z
    rcases SurfaceCells.isFreeGroup_or_orientableWord (I := 𝓡 2) finrank_euclideanSpace_fin
      ⟨S.orientation⟩ (e.toHomotopyEquiv.toFun z) with hG | ⟨g, ⟨f⟩⟩
    · exact hfree (IsFreeGroup.ofMulEquiv c.symm)
    · exact (TreeSpelling.isLocallyIndicable_orientableWord g).of_injective
        (c.trans f).toMonoidHom (c.trans f).injective
  · have : SecondCountableTopology S.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
    let O : Opens S.carrier := ⟨Rᶜ, hR.isClosed.isOpen_compl⟩
    have := pathConnectedSpace_compl (C := S) hR ⟨_, z.2⟩
    have : NoncompactSpace (Rᶜ : Set S.carrier) := by
      refine not_compactSpace_iff.1 fun h => ?_
      have hclopen : IsClopen (Rᶜ : Set S.carrier) :=
        ⟨(isCompact_iff_compactSpace.2 h).isClosed, hR.isClosed.isOpen_compl⟩
      exact (hclopen.eq_univ ⟨_, z.2⟩).ge (mem_univ p) hp
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Rᶜ : Set S.carrier) :=
      inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) O)
    have : IsManifold (𝓡 2) ∞ (Rᶜ : Set S.carrier) :=
      inferInstanceAs (IsManifold (𝓡 2) ∞ O)
    obtain ⟨r, C, hC, hrC, hr⟩ :=
      exists_homotopic_isCompact_of_finite (EuclideanSpace ℝ (Fin 2)) (S := S.carrier) hR
    exact hfree (isFreeGroup_of_homotopic_isCompact hC hrC hr z)

namespace LevelSide

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The punctures with small loops that are not null in the side. -/
private def liveSet {S : ClosedOrientedManifold 2} {P : Set S.carrier} (L : LevelSide S P N) :
    Set S.carrier :=
  {p | p ∈ P ∧ ∀ W ∈ 𝓝 p, ∃ (x : (Pᶜ : Set S.carrier)) (l : Path x x),
    (∀ t, (l t : S.carrier) ∈ W) ∧
      ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x))}

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} [IsManifold (𝓡 3) ∞ N] [T2Space N]
  (L : LevelSide S P N)

/-- The complement of a simply connected collared set is injective in the side. -/
theorem isPi1Injective_compl_of_simplyConnected (C : TwoSidedCut L.side)
    [SimplyConnectedSpace C.surface] : IsPi1Injective C.surfaceᶜ := by
  rw [show C.surfaceᶜ = univ \ C.surface from compl_eq_univ_sdiff _]
  refine isPi1Injective_sdiff_of_collar (subset_univ _)
    (C.isCompact.isClosed.preimage continuous_subtype_val) (fun x => ?_) (fun y O hO => ?_)
    (fun s a b _ => Subsingleton.elim a b) isOpen_univ (fun _ => mem_univ _)
    (fun _ _ _ _ => mem_univ _) (k := fun q => ⟨C.collar q.1, mem_univ _⟩)
    ((Homeomorph.Set.univ L.side).symm.isOpenEmbedding.comp
      (C.isOpenEmbedding.comp (Homeomorph.Set.univ _).isOpenEmbedding)) C.collar_zero
  · refine fundamentalGroup_map_injective_of_comp
      (g := (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(L.side, (univ : Set L.side)))) ?_
    exact fundamentalGroup_map_id_injective x
  · obtain ⟨U, hUO, hU, hyU, hs⟩ := L.exists_simplyConnected_nhd y.1
      ((Homeomorph.Set.univ L.side).isOpenMap.image_mem_nhds hO)
    have := hs.simplyConnectedSpace
    let φ : (Subtype.val ⁻¹' U : Set (univ : Set L.side)) ≃ₜ U :=
      { toFun := fun w => ⟨w.1.1, w.2⟩
        invFun := fun w => ⟨⟨w.1, mem_univ _⟩, w.2⟩
        left_inv := fun w => rfl
        right_inv := fun w => rfl }
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hyU, fun w hw => ?_,
      φ.toHomotopyEquiv.simplyConnectedSpace⟩
    obtain ⟨w', hw', hww⟩ := hUO hw
    exact (Subtype.ext hww : w' = w) ▸ hw'

/-- **A piece.**  A piece of the surface cut along the rim of a disc lies as a level side in the
cut side, is simpler, and carries local indicability back to the side. -/
private theorem exists_piece_side [ConnectedSpace S.carrier] (C : TwoSidedCut L.side)
    [SimplyConnectedSpace C.surface] (D : TwoSidedCut (Pᶜ : Set S.carrier))
    (hDs : D.surface = L.inclusion ⁻¹' C.surface) {σ : SimpleClosedCurve (𝓡 2) S.carrier}
    (hσr : σ.range = Subtype.val '' D.surface)
    (hdisc : ∀ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f → σ.range ⊆ range f →
      (range f ∩ L.liveSet).Nonempty)
    {χ : ℤ} (hχ : HasEulerChar S.carrier χ) {y : (Pᶜ : Set S.carrier)} (hy : y ∈ D.surfaceᶜ) :
    ∃ (S₁ : ClosedOrientedManifold 2) (_ : ConnectedSpace S₁.carrier) (P₁ : Set S₁.carrier)
      (L₁ : LevelSide S₁ P₁ N) (χ₁ : ℤ), HasEulerChar S₁.carrier χ₁ ∧
        (2 - χ₁).toNat + L₁.liveSet.ncard < (2 - χ).toNat + L.liveSet.ncard ∧
        ((∀ z₁, IsLocallyIndicable (FundamentalGroup.map L₁.inclusion z₁).range) →
          IsLocallyIndicable (FundamentalGroup.map (L.inclusion.comp
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(connectedComponentIn D.surfaceᶜ y, (Pᶜ : Set S.carrier))))
            ⟨y, mem_connectedComponentIn hy⟩).range) := by
  classical
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨cc⟩ := σ.nonempty_cutAndCap
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) cc.surface.carrier
  have hPo : IsOpen (Pᶜ : Set S.carrier) := L.finite.isClosed.isOpen_compl
  have hσP : ∀ x ∈ σ.range, x ∈ (Pᶜ : Set S.carrier) := fun x hx => by
    obtain ⟨w, -, rfl⟩ := hσr.subset hx
    exact w.2
  have hoff : ∀ x : (Pᶜ : Set S.carrier), x ∈ D.surface ↔ (x : S.carrier) ∈ σ.range := fun x => by
    rw [hσr, Subtype.val_injective.mem_set_image]
  have hyσ : (y : S.carrier) ∉ σ.range := (hoff y).not.1 hy
  -- the component of the capped surface
  let K : Opens cc.surface.carrier :=
    ⟨connectedComponent (cc.toFun y), isOpen_connectedComponent⟩
  have hKc : IsClosed (K : Set cc.surface.carrier) := isClosed_connectedComponent
  let S₁ := cc.surface.part K hKc
  have hS₁ : ConnectedSpace S₁.carrier :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let v : S₁.carrier → cc.surface.carrier := Subtype.val
  let Z : Set cc.surface.carrier := {cc.disc₁ 0, cc.disc₂ 0} ∪ cc.toFun '' P
  have hZ : Z.Finite := (toFinite _).union (L.finite.image _)
  let P₁ : Set S₁.carrier := v ⁻¹' Z
  have hP₁ : P₁.Finite := hZ.preimage Subtype.val_injective.injOn
  -- the piece of the old surface
  let Q := connectedComponentIn σ.rangeᶜ (y : S.carrier)
  have hQo : IsOpen Q := σ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hQσ : Q ⊆ σ.rangeᶜ := connectedComponentIn_subset _ _
  let F := connectedComponentIn D.surfaceᶜ y
  have hmem : ∀ {w}, w ∈ (K : Set cc.surface.carrier) → w ∉ Z →
      cc.invFun w ∈ Q \ P := by
    intro w hwK hwZ
    have hcon : IsPreconnected ((K : Set cc.surface.carrier) \ Z) :=
      Canon.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) one_lt_rank K.isOpen
        isPreconnected_connectedComponent hZ
    have hmaps : ∀ u ∈ (K : Set cc.surface.carrier) \ Z,
        u ∈ ({cc.disc₁ 0, cc.disc₂ 0} : Set _)ᶜ := fun u hu h => hu.2 (.inl h)
    have himg := hcon.image _ (cc.contMDiffOn_invFun.continuousOn.mono hmaps)
    have hyZ : cc.toFun (y : S.carrier) ∉ Z := by
      rintro (h | ⟨p, hp, hpy⟩)
      · exact cc.mapsTo_toFun hyσ h
      · exact y.2 (cc.leftInvOn.injOn (fun h => hσP p h hp) hyσ hpy ▸ hp)
    refine ⟨himg.subset_connectedComponentIn ⟨_, ⟨mem_connectedComponent, hyZ⟩,
      cc.leftInvOn hyσ⟩ ?_ ⟨w, ⟨hwK, hwZ⟩, rfl⟩, fun hp => hwZ (.inr ⟨_, hp, ?_⟩)⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact cc.mapsTo_invFun (hmaps u hu)
    · exact cc.rightInvOn (hmaps w ⟨hwK, hwZ⟩)
  have hQK : ∀ {x}, x ∈ Q → cc.toFun x ∈ (K : Set cc.surface.carrier) := fun {x} hx =>
    image_connectedComponentIn_subset cc hyσ (mem_image_of_mem _ hx)
  have hQZ : ∀ {x}, x ∈ Q → x ∉ P → cc.toFun x ∉ Z := by
    rintro x hx hxP (h | ⟨p, hp, hpx⟩)
    · exact cc.mapsTo_toFun (hQσ hx) h
    · exact hxP (cc.leftInvOn.injOn (fun h => hσP p h hp) (hQσ hx) hpx ▸ hp)
  have hFQ : ∀ x : (Pᶜ : Set S.carrier), x ∈ F ↔ (x : S.carrier) ∈ Q := fun x => by
    constructor
    · intro hx
      have h : Subtype.val '' F ⊆ Q := (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩ fun z ⟨w, hw, hwz⟩ =>
          hwz ▸ (hoff w).not.1 (connectedComponentIn_subset _ _ hw)
      exact h ⟨x, hx, rfl⟩
    · intro hx
      have hc : IsPreconnected (Subtype.val ⁻¹' Q : Set (Pᶜ : Set S.carrier)) := by
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_inter_range, Subtype.range_coe, ← sdiff_eq_compl_inter.trans
          (inter_comm _ _)]
        exact Canon.isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2)) one_lt_rank hQo
          isPreconnected_connectedComponentIn L.finite
      exact hc.subset_connectedComponentIn (show (y : S.carrier) ∈ Q from
        mem_connectedComponentIn hyσ) (fun z hz => (hoff z).not.2 (hQσ hz)) hx
  -- the cut side and what is removed from it
  let X₁ : Set L.side := connectedComponentIn C.surfaceᶜ (L.inclusion y)
  have hX₁o : IsOpen X₁ := C.isCompact.isClosed.isOpen_compl.connectedComponentIn
  have hyC : L.inclusion y ∈ C.surfaceᶜ := fun h => hy (hDs ▸ h)
  have hXC : X₁ ⊆ C.surfaceᶜ := connectedComponentIn_subset _ _
  have hFX : ∀ x ∈ F, L.inclusion x ∈ X₁ := fun x hx => by
    refine (isPreconnected_connectedComponentIn.image _
      L.inclusion.continuous.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hy, rfl⟩ ?_ ⟨x, hx, rfl⟩
    rintro _ ⟨w, hw, rfl⟩ h
    exact connectedComponentIn_subset _ _ hw (hDs ▸ h)
  obtain ⟨A, hA, hAeq⟩ := isClosed_induced_iff.1 hX₁o.isClosed_compl
  have hFo : IsOpen F := by
    have := (hasPlaneCharts_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := S.carrier))).subtype hPo
    have := this.locallyPathConnectedSpace
    exact D.isCompact.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨B, hB, hBeq⟩ := isClosed_induced_iff.1
    (L.isClosedEmbedding_inclusion.isClosedMap _ hFo.isClosed_compl)
  let V : Set N := L.domain \ (A ∩ {n | n ∈ L.domain ∧ 0 ≤ L.height n})
  let Lv : Set N := B ∩ {n | n ∈ L.domain ∧ 0 ≤ L.height n}
  have hclosed : ∀ {E : Set N}, IsClosed E →
      IsOpen (L.domain \ (E ∩ {n | n ∈ L.domain ∧ 0 ≤ L.height n})) := fun {E} hE => by
    have h : L.domain \ (E ∩ {n | n ∈ L.domain ∧ 0 ≤ L.height n}) =
        (L.domain \ E) ∪ (L.domain ∩ L.height ⁻¹' Iio 0) := by
      ext n
      simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union, mem_preimage, mem_Iio,
        ← not_le]
      tauto
    rw [h]
    exact (L.isOpen_domain.sdiff hE).union
      (L.contMDiffOn_height.continuousOn.isOpen_inter_preimage L.isOpen_domain isOpen_Iio)
  have hVo : IsOpen V := hclosed hA
  have hVLo : IsOpen (V \ Lv) := by
    have h : V \ Lv = L.domain \ ((A ∪ B) ∩ {n | n ∈ L.domain ∧ 0 ≤ L.height n}) := by
      ext n
      simp only [V, Lv, mem_sdiff, mem_inter_iff, mem_union]
      tauto
    rw [h]
    exact hclosed (hA.union hB)
  have hV : ∀ n : L.side, (n : N) ∈ V ↔ n ∈ X₁ := fun n => by
    have h := Set.ext_iff.1 hAeq n
    simp only [mem_preimage, mem_compl_iff] at h
    simp only [V, mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hn => by_contra fun hx => hn.2 ⟨h.2 hx, n.2⟩,
      fun hn => ⟨n.2.1, fun hm => h.1 hm.1 hn⟩⟩
  have hLv : ∀ n : L.side, (n : N) ∈ Lv ↔ n ∈ L.inclusion '' Fᶜ := fun n => by
    have h := Set.ext_iff.1 hBeq n
    simp only [mem_preimage] at h
    exact ⟨fun hn => h.1 hn.1, fun hn => ⟨h.2 hn, n.2⟩⟩
  have hLv0 : ∀ n ∈ Lv, L.height n = 0 := fun n hn => by
    obtain ⟨x, -, hx⟩ := (hLv ⟨n, hn.2⟩).1 hn
    exact congrArg (fun m : L.side => L.height m) hx ▸ (L.mem_level x).2
  have hVd : V ⊆ L.domain := sdiff_subset
  have hVh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ L.height V := L.contMDiffOn_height.mono hVd
  have hVreg : ∀ n ∈ V, L.height n = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.height n ≠ 0 :=
    fun n hn => L.regular n (hVd hn)
  have hVX : {n | n ∈ V ∧ 0 ≤ L.height n} = Subtype.val '' X₁ := Set.ext fun n =>
    ⟨fun hn => ⟨⟨n, hVd hn.1, hn.2⟩, (hV ⟨n, hVd hn.1, hn.2⟩).1 hn.1, rfl⟩,
      fun ⟨m, hm, hmn⟩ => hmn ▸ ⟨(hV m).2 hm, m.2.2⟩⟩
  have hVpc : IsPathConnected {n | n ∈ V ∧ 0 ≤ L.height n} := hVX ▸
    ((hX₁o.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hyC)).image continuous_subtype_val)
  have hpiece : ∀ x : (Pᶜ : Set S.carrier), x ∈ F →
      L.incl x ∈ V \ Lv ∧ L.height (L.incl x) = 0 := fun x hx =>
    ⟨⟨(hV (L.inclusion x)).2 (hFX x hx), fun h => by
      obtain ⟨w, hw, hwx⟩ := (hLv (L.inclusion x)).1 h
      exact hw (L.isClosedEmbedding_inclusion.injective hwx ▸ hx)⟩, (L.mem_level x).2⟩
  have hlift : ∀ w : (P₁ᶜ : Set S₁.carrier), cc.invFun (v w) ∈ Q \ P := fun w => hmem w.1.2 w.2
  have hcentres : ∀ w : (P₁ᶜ : Set S₁.carrier),
      v w ∈ ({cc.disc₁ 0, cc.disc₂ 0} : Set _)ᶜ := fun w h => w.2 (.inl h)
  -- the new side
  have hinv : ∀ w ∉ P₁, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (cc.invFun ∘ v) w := fun w hw =>
    (cc.contMDiffOn_invFun.contMDiffAt ((toFinite _).isClosed.isOpen_compl.mem_nhds
      (hcentres ⟨w, hw⟩))).comp w contMDiff_subtype_val.contMDiffAt
  have hincl : ∀ w ∉ P₁, ContMDiffAt (𝓡 2) (𝓡 3) ∞ L.incl (cc.invFun (v w)) := fun w hw =>
    L.contMDiffOn_incl.contMDiffAt (hPo.mem_nhds (hlift ⟨w, hw⟩).2)
  let η : C((P₁ᶜ : Set S₁.carrier), (Pᶜ : Set S.carrier)) :=
    ⟨fun w => ⟨cc.invFun (v w), (hlift w).2⟩, (cc.contMDiffOn_invFun.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) hcentres).subtype_mk _⟩
  let F₁ : (P₁ᶜ : Set S₁.carrier) ≃ₜ F :=
    { toFun := fun w => ⟨η w, (hFQ _).2 (hlift w).1⟩
      invFun := fun x => ⟨⟨cc.toFun x.1.1, hQK ((hFQ _).1 x.2)⟩, hQZ ((hFQ _).1 x.2) x.1.2⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (cc.rightInvOn (hcentres w)))
      right_inv := fun x => Subtype.ext (Subtype.ext (cc.leftInvOn (hQσ ((hFQ _).1 x.2))))
      continuous_toFun := η.continuous.subtype_mk _
      continuous_invFun := ((cc.contMDiffOn_toFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
        fun x => hQσ ((hFQ _).1 x.2)).subtype_mk _).subtype_mk _ }
  let L₁ : LevelSide S₁ P₁ N :=
    { domain := V \ Lv
      height := L.height
      incl := L.incl ∘ cc.invFun ∘ v
      finite := hP₁
      isOpen_domain := hVLo
      contMDiffOn_height := hVh.mono sdiff_subset
      regular := fun n hn => hVreg n hn.1
      contMDiffOn_incl := fun w hw => ((hincl w hw).comp w (hinv w hw)).contMDiffWithinAt
      injective_mfderiv := fun w hw => by
        have h1 : MDifferentiableAt (𝓡 2) (𝓡 3) L.incl (cc.invFun (v w)) :=
          (hincl w hw).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) cc.invFun (v w) :=
          ((cc.isLocalDiffeomorphAt_invFun (hcentres ⟨w, hw⟩)).contMDiffAt).mdifferentiableAt
            (by simp)
        have h3 : MDifferentiableAt (𝓡 2) (𝓡 2) v w :=
          (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) w
        rw [mfderiv_comp w h1 ((hinv w hw).mdifferentiableAt (by simp)), mfderiv_comp w h2 h3]
        exact (L.injective_mfderiv _ (hlift ⟨w, hw⟩).2).comp
          ((((cc.isLocalDiffeomorphAt_invFun (hcentres ⟨w, hw⟩)).mfderivToContinuousLinearEquiv
            (by simp)).injective).comp
            (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) K w).1)
      isEmbedding := (L.isEmbedding.comp IsEmbedding.subtypeVal).comp F₁.isEmbedding
      image_eq := by
        ext n
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hpiece (η ⟨w, hw⟩) (F₁ ⟨w, hw⟩).2
        · rintro ⟨⟨hn, hnL⟩, h0⟩
          obtain ⟨x, hx, rfl⟩ := L.image_eq.superset
            (show n ∈ {n | n ∈ L.domain ∧ L.height n = 0} from ⟨hVd hn, h0⟩)
          have hxF : (⟨x, hx⟩ : (Pᶜ : Set S.carrier)) ∈ F := by_contra fun h =>
            hnL ((hLv (L.inclusion ⟨x, hx⟩)).2 ⟨_, h, rfl⟩)
          refine ⟨(F₁.symm ⟨⟨x, hx⟩, hxF⟩).1, (F₁.symm ⟨⟨x, hx⟩, hxF⟩).2, congrArg L.incl ?_⟩
          exact congrArg (fun z : F => (z.1 : S.carrier)) (F₁.apply_symm_apply _)
      isPathConnected := isPathConnected_diff_level hVo hVh hVreg hLv0 hVpc
        ⟨L.incl y, (hpiece y (mem_connectedComponentIn hy)).1, (L.mem_level y).2.ge⟩ }
  -- the new side is injective in the old one
  let k₁ : C(L₁.side, {n // n ∈ V ∧ 0 ≤ L.height n}) :=
    ⟨fun n => ⟨n, n.2.1.1, n.2.2⟩, by fun_prop⟩
  let k₂ : C({n // n ∈ V ∧ 0 ≤ L.height n}, L.side) :=
    ⟨fun n => ⟨n, hVd n.2.1, n.2.2⟩, by fun_prop⟩
  have hk₂ : ∀ n, Injective (FundamentalGroup.map k₂ n) := fun n => by
    let j : C({n // n ∈ V ∧ 0 ≤ L.height n}, (C.surfaceᶜ : Set L.side)) :=
      ⟨fun m => ⟨k₂ m, hXC ((hV (k₂ m)).1 m.2.1)⟩, k₂.continuous.subtype_mk _⟩
    let r : C(X₁, {n // n ∈ V ∧ 0 ≤ L.height n}) :=
      ⟨fun m => ⟨m.1.1, (hV m.1).2 m.2, m.1.2.2⟩, by fun_prop⟩
    refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hg' : FundamentalGroup.map j n (qmk l) = 1 := by
      refine L.isPi1Injective_compl_of_simplyConnected C (j n) ?_
      rw [map_one]
      exact hg
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hg'
    have hH : ∀ q, (H q : L.side) ∈ X₁ := fun q => by
      have hc := (isPreconnected_range H.continuous).image _
        continuous_subtype_val.continuousOn
      refine (hc.subset_connectedComponentIn (x := (j n : L.side)) ⟨_, ⟨(0, 0), by simp⟩, rfl⟩
        ?_).trans (connectedComponentIn_eq ((hV (k₂ n)).1 n.2.1)).symm.subset
          ⟨_, mem_range_self q, rfl⟩
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun q => r ⟨H q, hH q⟩
        continuous_toFun := r.continuous.comp
          ((continuous_subtype_val.comp H.continuous).subtype_mk _)
        map_zero_left := fun t => Subtype.ext (congrArg (fun w : (C.surfaceᶜ : Set L.side) =>
          (w : N)) (H.apply_zero t))
        map_one_left := fun t => Subtype.ext (congrArg (fun w : (C.surfaceᶜ : Set L.side) =>
          (w : N)) (H.apply_one t))
        prop' := fun s t ht => Subtype.ext (congrArg (fun w : (C.surfaceᶜ : Set L.side) =>
          (w : N)) (H.eq_fst s ht)) }⟩
  have hk : ∀ n, Injective (FundamentalGroup.map (k₂.comp k₁) n) := fun n => by
    intro a b hab
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at hab
    exact injective_map_diff_level hVo hVh hVreg hLv0 n (hk₂ _ hab)
  have hback : ∀ (w : (P₁ᶜ : Set S₁.carrier)) (l : Path w w),
      ((l.map η.continuous).map L.inclusion.continuous).Homotopic (Path.refl _) →
        (l.map L₁.inclusion.continuous).Homotopic (Path.refl _) := fun w l h =>
    Path.Homotopic.Quotient.eq.1 <| (injective_iff_map_eq_one _).1 (hk (L₁.inclusion w)) _
      (Path.Homotopic.Quotient.eq.2 h)
  -- the centres are dead
  have hdead : ∀ {d : EuclideanSpace ℝ (Fin 2) → cc.surface.carrier} {e : ℝ × ℝ → S.carrier},
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d → Injective d → IsAnnularBand (𝓡 2) e →
      (∀ t, e (t, 0) = σ t) → (∀ v ≠ 0, d v = cc.toFun (bandPolar e v)) →
      (∀ v ≠ 0, bandPolar e v ∈ σ.rangeᶜ) →
      ∀ w : S₁.carrier, v w = d 0 → w ∉ L₁.liveSet := by
    intro d e hd hdi he hcore hde heσ w hw hlive
    obtain ⟨ε, hε, hl⟩ := L.exists_nhd_centre C he fun t => by
      have ht : e (t, 0) ∈ σ.range := ⟨t, (hcore t).symm⟩
      exact ⟨hσP _ ht, hDs.subset ((hoff ⟨_, hσP _ ht⟩).2 ht)⟩
    obtain ⟨x, l, hlW, hne⟩ := hlive.2 (v ⁻¹' (d '' ball 0 ε))
      (((hd.isOpenMap _ isOpen_ball).preimage continuous_subtype_val).mem_nhds
        ⟨0, mem_ball_self hε, hw.symm⟩)
    choose u hu hul using fun t => show v (l t).1 ∈ d '' ball 0 ε from hlW t
    have hemb : IsOpenEmbedding d :=
      .of_continuous_injective_isOpenMap hd.contMDiff.continuous hdi hd.isOpenMap
    have huc : Continuous u := hemb.isEmbedding.continuous_iff.2 <| by
      rw [show d ∘ u = fun t => v (l t).1 from funext hul]
      exact continuous_subtype_val.comp (continuous_subtype_val.comp l.continuous)
    have hu0 : ∀ t, u t ≠ 0 := fun t h => (l t).2 <| by
      have hvw : (l t).1 = w := Subtype.ext ((hul t).symm.trans (by rw [h, ← hw]))
      exact hvw.symm ▸ hlive.1
    refine hne (hback x l (hl _ ⟨fun t => ⟨u t, hu0 t⟩, huc.subtype_mk _⟩ ?_ fun t => ⟨?_, ?_⟩))
    · refine Subtype.ext (hdi ?_)
      show d (u 1) = d (u 0)
      rw [hul, hul, l.source, l.target]
    · simpa using hu t
    · show cc.invFun (v (l t).1) = bandPolar e (u t)
      rw [← hul, hde _ (hu0 t), cc.leftInvOn (heσ _ (hu0 t))]
  have hlive : ∀ w ∈ L₁.liveSet, v w ∉ ({cc.disc₁ 0, cc.disc₂ 0} : Set _) := by
    intro w hw h
    have hne : ∀ {q : ℝ × ℝ}, q.2 ≠ 0 → cc.band q ∈ σ.rangeᶜ := fun {q} hq =>
      cc.isAnnularBand_band.image_prod_subset_compl cc.band_core (S := {0}ᶜ) (fun h => h rfl)
        ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
    rcases h with h | h
    · refine hdead cc.isLocalDiffeomorph_disc₁ cc.injective_disc₁ cc.isAnnularBand_band
        cc.band_core (fun u hu => ?_) (fun u hu => hne (norm_ne_zero_iff.2 hu)) w h hw
      rw [bandPolar, cc.toFun_band_pos _ (norm_pos_iff.2 hu)]
      exact congrArg cc.disc₁ (turnPolar_arg u).symm
    · refine hdead cc.isLocalDiffeomorph_disc₂ cc.injective_disc₂ cc.isAnnularBand_band.flip
        (fun t => by simpa using cc.band_core t) (fun u hu => ?_)
        (fun u hu => hne (neg_ne_zero.2 (norm_ne_zero_iff.2 hu))) w h hw
      rw [bandPolar, cc.toFun_band_neg _ (neg_neg_of_pos (norm_pos_iff.2 hu)), neg_neg]
      exact congrArg cc.disc₂ (turnPolar_arg u).symm
  have hcount : L₁.liveSet.ncard ≤ (L.liveSet ∩ Q).ncard := by
    refine ncard_le_ncard_of_injOn (fun w => cc.invFun (v w)) (fun w hw => ?_)
      (fun a ha b hb hab => Subtype.ext (cc.rightInvOn.injOn (hlive a ha) (hlive b hb) hab))
      ((L.finite.subset fun p hp => hp.1).inter_of_left _)
    obtain hc | ⟨p, hp, hpw⟩ := (hw.1 : v w ∈ Z)
    · exact absurd hc (hlive w hw)
    have hpσ : p ∉ σ.range := fun h => hσP p h hp
    have hwp : cc.invFun (v w) = p := by rw [← hpw, cc.leftInvOn hpσ]
    have hpQ : p ∈ Q := by
      by_contra hpQ
      have hK' : connectedComponentIn σ.rangeᶜ p ⊆ σ.rangeᶜ := connectedComponentIn_subset _ _
      obtain ⟨x, l, hl, hne⟩ := hw.2 (v ⁻¹' (cc.toFun '' connectedComponentIn σ.rangeᶜ p))
        (((cc.isOpen_image_toFun σ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
          hK').preimage continuous_subtype_val).mem_nhds
            ⟨p, mem_connectedComponentIn hpσ, hpw⟩)
      obtain ⟨q, hq, hqx⟩ := hl 0
      refine hpQ ?_
      have hxq : cc.invFun (v (l 0).1) = q := by rw [← hqx, cc.leftInvOn (hK' hq)]
      have hQp : connectedComponentIn σ.rangeᶜ p = Q :=
        (connectedComponentIn_eq hq).trans
          (connectedComponentIn_eq (hxq ▸ (hlift (l 0)).1)).symm
      exact hQp ▸ mem_connectedComponentIn hpσ
    refine show cc.invFun (v w) ∈ L.liveSet ∩ Q from hwp ▸ ⟨⟨hp, fun W hW => ?_⟩, hpQ⟩
    obtain ⟨x, l, hl, hne⟩ := hw.2 (v ⁻¹' (cc.toFun '' (interior W ∩ σ.rangeᶜ)))
      (((cc.isOpen_image_toFun (isOpen_interior.inter σ.isCompact_range.isClosed.isOpen_compl)
        inter_subset_right).preimage continuous_subtype_val).mem_nhds
          ⟨p, ⟨mem_interior_iff_mem_nhds.2 hW, hpσ⟩, hpw⟩)
    refine ⟨η x, l.map η.continuous, fun t => ?_, fun h => hne (hback x l h)⟩
    obtain ⟨q, hq, hqt⟩ := hl t
    show cc.invFun (v (l t).1) ∈ W
    rw [← hqt, cc.leftInvOn hq.2]
    exact interior_subset hq.1
  -- the measure
  obtain ⟨χ₁, hχ₁, hle, hcase⟩ := exists_piece_hasEulerChar cc hχ hyσ
  obtain ⟨χ₀, hχ₀, hle₀⟩ := S.exists_hasEulerChar_le_two
  obtain rfl := hχ₀.unique hχ
  refine ⟨S₁, hS₁, P₁, L₁, χ₁, hχ₁, ?_, fun hLI => ?_⟩
  · have hfin : L.liveSet.Finite := L.finite.subset fun p hp => hp.1
    have hsub := ncard_le_ncard (inter_subset_left : L.liveSet ∩ Q ⊆ L.liveSet) hfin
    rcases hcase with rfl | ⟨χ₂, U, hsum, hle₂, hdis, hsphere⟩
    · omega
    · by_cases h2 : χ₂ = 2
      · obtain ⟨f, hf, hfr⟩ := hsphere h2
        obtain ⟨p, hp, hpL⟩ := hdisc f hf (hfr ▸ subset_union_right)
        have hlt : (L.liveSet ∩ Q).ncard < L.liveSet.ncard := by
          refine ncard_lt_ncard ⟨inter_subset_left, fun h => ?_⟩ hfin
          have hpQ : p ∈ Q := (h hpL).2
          rcases hfr.subset hp with hpU | hpσ
          · exact disjoint_left.1 hdis hpQ hpU
          · exact hQσ hpQ hpσ
        omega
      · omega
  · let θ : C(F, (P₁ᶜ : Set S₁.carrier)) := ⟨F₁.symm, F₁.symm.continuous⟩
    let y₀ : F := ⟨y, mem_connectedComponentIn hy⟩
    let ιF : C(F, (Pᶜ : Set S.carrier)) := ⟨Subtype.val, continuous_subtype_val⟩
    have hcomp : L.inclusion.comp ιF = (k₂.comp k₁).comp (L₁.inclusion.comp θ) :=
      ContinuousMap.ext fun x => Subtype.ext <| congrArg L.incl
        (congrArg (fun z : F => (z.1 : S.carrier)) (F₁.apply_symm_apply x)).symm
    let H₁ := (FundamentalGroup.map L₁.inclusion (θ y₀)).range
    let e := H₁.equivMapOfInjective (FundamentalGroup.map (k₂.comp k₁) _) (hk _)
    have hsub : (FundamentalGroup.map ((k₂.comp k₁).comp (L₁.inclusion.comp θ)) y₀).range ≤
        H₁.map (FundamentalGroup.map (k₂.comp k₁) _) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨FundamentalGroup.map θ y₀ a, rfl⟩,
        ((FundamentalGroup.map_comp_apply (k₂.comp k₁) (L₁.inclusion.comp θ) y₀ a).trans
          (congrArg _ (FundamentalGroup.map_comp_apply L₁.inclusion θ y₀ a))).symm⟩
    show IsLocallyIndicable (FundamentalGroup.map (L.inclusion.comp ιF) y₀).range
    rw [hcomp]
    exact (hLI (θ y₀)).of_injective (e.symm.toMonoidHom.comp (Subgroup.inclusion hsub))
      (e.symm.injective.comp (Subgroup.inclusion_injective hsub))

/-- The image of the group of a punctured surface is locally indicable, by induction on the genus
and the punctures with small loops alive. -/
private theorem isLocallyIndicable_range_aux [SigmaCompactSpace N] (n : ℕ) :
    ∀ (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (P : Set S.carrier)
      (L : LevelSide S P N) (χ : ℤ), HasEulerChar S.carrier χ →
      (2 - χ).toNat + L.liveSet.ncard ≤ n → ∀ z : (Pᶜ : Set S.carrier),
        IsLocallyIndicable (FundamentalGroup.map L.inclusion z).range := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro S _ P L χ hχ hn z
  classical
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  have hloc := L.exists_nhds_loops_nullhomotopic
  have hPo : IsOpen (Pᶜ : Set S.carrier) := L.finite.isClosed.isOpen_compl
  have hS : HasPlaneCharts S.carrier :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have := pathConnectedSpace_compl (C := S) L.finite ⟨_, z.2⟩
  have hRP : L.liveSet ⊆ P := fun p hp => hp.1
  have hR : L.liveSet.Finite := L.finite.subset hRP
  let ρ : C((Pᶜ : Set S.carrier), (L.liveSetᶜ : Set S.carrier)) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hRP)
  by_cases hex : ∃ γ : C(Circle, (Pᶜ : Set S.carrier)),
      (L.inclusion.comp γ).Nullhomotopic ∧ ¬ (ρ.comp γ).Nullhomotopic
  swap
  · -- the image is the group of the surface with the dead punctures put back
    push Not at hex
    have hker : (FundamentalGroup.map L.inclusion z).ker = (FundamentalGroup.map ρ z).ker := by
      refine le_antisymm (fun g hg => ?_) fun g hg => ?_
      · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
        have hn := hex l.circleCurve (by
          rw [comp_circleCurve_eq]
          exact nullhomotopic_circleCurve (Path.Homotopic.Quotient.eq.1 hg))
        rw [comp_circleCurve_eq] at hn
        exact Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_nullhomotopic_circleCurve hn)
      · refine map_eq_one_of_fill hS L.finite hRP L.inclusion (fun p hp hpR => ?_) hg
        by_contra hno
        push Not at hno
        exact hpR ⟨hp, hno⟩
    refine (isLocallyIndicable_punctured S hR (ρ z)).of_injective
      ((QuotientGroup.kerLift (FundamentalGroup.map ρ z)).comp
        ((QuotientGroup.quotientKerEquivRange _).symm.trans
          (QuotientGroup.quotientMulEquivOfEq hker)).toMonoidHom) ?_
    exact (QuotientGroup.kerLift_injective _).comp (MulEquiv.injective _)
  -- a disc
  obtain ⟨γ, hγ, hγρ⟩ := hex
  obtain ⟨C, D, hD, σ, c, hSC, hDs, hcol, -, -, hcr, hσr, hcρ⟩ := L.exists_disc ρ hγ hγρ
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hrim : IsPathConnected D.surface := hcr ▸ isPathConnected_range c.continuous
  have := (hS.subtype hPo).locallyPathConnectedSpace
  have hlocP := fun w => (hS.subtype hPo).exists_nhds_loops_nullhomotopic w
  have hDc : MapsTo L.inclusion D.surfaceᶜ C.surfaceᶜ := fun y hy h => hy (hDs ▸ h)
  have hT := isFreeOnEdges_graph C hloc (x₀ := L.inclusion z)
  have hdisc : ∀ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f → σ.range ⊆ range f →
      (range f ∩ L.liveSet).Nonempty := by
    intro f hf hσf
    by_contra hemp
    refine hcρ ?_
    let f' : C(closedBall (0 : ℂ) 1, (L.liveSetᶜ : Set S.carrier)) :=
      ⟨fun w => ⟨f w, fun h => hemp ⟨_, mem_range_self w, h⟩⟩, hf.continuous.subtype_mk _⟩
    have hcf : ∀ u, (c u : S.carrier) ∈ range f := fun u =>
      hσf (hσr ▸ mem_image_of_mem _ (hcr ▸ mem_range_self u))
    let m : C(Circle, closedBall (0 : ℂ) 1) := (hf.toHomeomorph.symm : C(range f, _)).comp
      ⟨fun u => (⟨c u, hcf u⟩ : range f),
        (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
    have hm : ρ.comp c = f'.comp m := ContinuousMap.ext fun u => Subtype.ext
      (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c u, hcf u⟩)).symm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    rw [hm]
    exact ((id_nullhomotopic _).comp_right f').comp_left m
  let G := (FundamentalGroup.map L.inclusion z).range
  let W : Set (Piece (L.inclusion z) C.surfaceᶜ) := range (Piece.map (x₀ := z) L.inclusion hDc)
  let act : MulAction G W :=
    { smul := fun g w => ⟨g.1 • w.1, SubTree.mem_range C D L.inclusion hDc g.2 w.2⟩
      one_smul := fun w => Subtype.ext
        (one_smul (FundamentalGroup L.side (L.inclusion z)) w.1)
      mul_smul := fun g h w => Subtype.ext (mul_smul g.1 h.1 w.1) }
  obtain ⟨s, hs⟩ := hrim.nonempty
  let e₀ : Piece z D.surface := Piece.of hs (qmk (PathConnectedSpace.somePath _ _))
  have hW : ((C.graph (L.inclusion z)).induce W).IsTree :=
    ⟨{ preconnected := SubTree.preconnected_induce C hloc D L.inclusion hlocP hD hDc hcol
       nonempty := ⟨⟨_, mem_range_self (D.minus e₀)⟩⟩ }, hT.isTree.isAcyclic.induce W⟩
  refine TreeSpelling.isLocallyIndicable_of_isTree _ hW (fun g a b h => hT.adj g.1 h)
    (fun g a b h h1 h2 => h.ne (Subtype.ext ?_))
    (fun g a b h h1 h2 => Subtype.ext (hT.eq_one (show (C.graph _).Adj a.1 b.1 from h)
      (by rw [show g.1 • a.1 = a.1 from congrArg Subtype.val h1,
        show g.1 • b.1 = b.1 from congrArg Subtype.val h2]))) ?_
  · have h1' : g.1 • a.1 = b.1 := congrArg Subtype.val h1
    have h2' : g.1 • b.1 = a.1 := congrArg Subtype.val h2
    have hg : g.1 = 1 := hT.eq_one (show (C.graph _).Adj a.1 b.1 from h)
      (by rw [h1', h2', Sym2.eq_swap])
    rw [hg, one_smul] at h1'
    exact h1'
  rintro ⟨_, u, rfl⟩
  obtain ⟨x, hx, p, rfl⟩ := u.exists_of
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨S₁, _, P₁, L₁, χ₁, hχ₁, hlt, hLI⟩ :=
    L.exists_piece_side C D hDs hσr hdisc hχ (y := x) hx
  have hI := hLI (ih _ (hlt.trans_le hn) S₁ P₁ L₁ χ₁ hχ₁ le_rfl)
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map L.inclusion.continuous)
  have hmem : ∀ g : stabilizer G (⟨Piece.map L.inclusion hDc (Piece.of hx (qmk p)),
      mem_range_self _⟩ : W), E g.1.1 ∈ (FundamentalGroup.map (L.inclusion.comp
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(connectedComponentIn D.surfaceᶜ x, (Pᶜ : Set S.carrier))))
        ⟨x, mem_connectedComponentIn hx⟩).range := by
    intro g
    obtain ⟨a, ha, hag⟩ := SubTree.stabilizer_le C hloc D L.inclusion hlocP hD hDc hcol hrim
      (Piece.of hx (qmk p)) g.1.2 (congrArg Subtype.val (mem_stabilizer_iff.1 g.2))
    rw [← hag, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    rw [mem_stabilizer_iff, Piece.smul_of] at ha
    obtain ⟨η, hη, hp⟩ := Piece.of_eq_of_iff.1 ha
    have hsub : range η ⊆ connectedComponentIn D.surfaceᶜ x :=
      (isConnected_range η.continuous).isPreconnected.subset_connectedComponentIn
        ⟨0, η.source⟩ (range_subset_iff.2 hη)
    let η' : Path (⟨x, mem_connectedComponentIn hx⟩ : connectedComponentIn D.surfaceᶜ x)
        ⟨x, mem_connectedComponentIn hx⟩ :=
      ⟨⟨fun t => ⟨η t, hsub (mem_range_self t)⟩, η.continuous.subtype_mk _⟩,
        Subtype.ext η.source, Subtype.ext η.target⟩
    refine ⟨FundamentalGroup.fromPath (qmk η'), ?_⟩
    rw [FundamentalGroup.map_comp_apply]
    refine congrArg (FundamentalGroup.map L.inclusion x) ?_
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    show qmk η = _
    have ha' : a.toPath = ((qmk p).trans (qmk η)).trans (qmk p).symm := by
      have h1 := congrArg (fun r => a.toPath.trans r) hp
      change a.toPath.trans (qmk p) =
        a.toPath.trans ((a⁻¹.toPath.trans (qmk p)).trans (qmk η)) at h1
      rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
        show a.toPath.trans a⁻¹.toPath = Quotient.refl z from
          Path.Homotopic.Quotient.trans_symm a.toPath, Path.Homotopic.Quotient.refl_trans] at h1
      rw [← h1, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    rw [ha', Path.Homotopic.Quotient.mk_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  refine hI.of_injective
    { toFun := fun g => ⟨E g.1.1, hmem g⟩
      map_one' := Subtype.ext (map_one E)
      map_mul' := fun g h => Subtype.ext (map_mul E g.1.1 h.1.1) } fun g h hgh => ?_
  exact Subtype.ext (Subtype.ext (E.injective (congrArg Subtype.val hgh)))

/-- **The image of the group of a connected punctured level surface in the group of its side is
locally indicable.** -/
theorem isLocallyIndicable_range [SigmaCompactSpace N] [ConnectedSpace S.carrier]
    (z : (Pᶜ : Set S.carrier)) :
    IsLocallyIndicable (FundamentalGroup.map L.inclusion z).range := by
  obtain ⟨χ, hχ, -⟩ := S.exists_hasEulerChar_le_two
  exact isLocallyIndicable_range_aux _ S P L χ hχ le_rfl z

end LevelSide

end CyclicSurgery

end
