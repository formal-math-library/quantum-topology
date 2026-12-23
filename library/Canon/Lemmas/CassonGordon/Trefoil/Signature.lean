/-
The signature of the piece above the level of the germs.
-/
import Canon.Lemmas.CassonGordon.Signature.QuotientPieceSignature
import Canon.Lemmas.CassonGordon.Trefoil.CopiesPair
import Canon.Lemmas.CassonGordon.Trefoil.SignatureCuts
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# The signature of the filling piece

Upstairs the piece is the glued space off the zero tubes of the radius of the germs, so twice its
signature, for the orientation descended from the standard one of the torus, is the signature of
the four-torus minus the one weighted by the reflection in the invariant classes: `0 - 4`.  For
the orientation which the germs keep it is `2`.

## Main results

* `Knot.CassonGordon.Hex.isSignature_fillingPiece`.
-/

open Set Function Topology AlgebraicTopology MonoidAlgebra
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The filling in the glued space carries the orientation pulled back from the quotient to that
of the glued space. -/
theorem mapsOrientation_filling {oX : Manifold.Orientation (𝓡 4) Closed}
    {oV : Manifold.Orientation (𝓡 4) FillingQuotient}
    (hV : (oX.restrictOpens Filling).Preserves oV toFillingQuotient) :
    MapsOrientation (⟨Subtype.val, continuous_subtype_val⟩ : C(Filling, Closed))
      (pullbackOrientation fillingProjection
        fun (z : singularChain FillingQuotient 4) v => Manifold.IsLocalCycleAt oV z v)
      (closedChainOrientation oX) := by
  have hOV : IsOrientation
      fun (z : singularChain FillingQuotient 4) v => Manifold.IsLocalCycleAt oV z v :=
    Manifold.isOrientation_isLocalCycleAt oV (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hOF : IsOrientation
      fun (z : singularChain Filling 4) y =>
        Manifold.IsLocalCycleAt (oX.restrictOpens Filling) z y :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  rintro z y ⟨V, hV', hyV, hinj, z', hz'V, hzz', hOz'⟩
  obtain ⟨c, hcV, hc⟩ :=
    exists_isOrientedFundamentalChain_mem hOF (isCompact_singleton (x := y)) hV'
      (singleton_subset_iff.2 hyV)
  have hcy := hc.2 y rfl
  have hπc := hcy.push_of_mem (by simp) fillingProjection
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := y))
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
    (isLocalDiffeomorph_toFillingQuotient.contMDiff.mdifferentiableAt (x := y) (n := ∞) (by simp))
    (hV y) hV' hyV (fun q hq h => hinj hq hyV h) hcV
  have h1 : HomologousRel {fillingProjection y}ᶜ
      (singularChainPush 4 fillingProjection (c - z')) 0 := by
    rw [map_sub]
    exact (hOV.homologousRel hOz' hπc).sub_zero
  have h2 := homologousRel_compl_singleton_of_singularChainPush
    isQuotientCoveringMap_fillingProjection.isCoveringMap.isLocalHomeomorph hV' hinj hyV
    (Submodule.sub_mem _ hcV hz'V) h1
  have hz : Manifold.IsLocalCycleAt (oX.restrictOpens Filling) z y :=
    hOF.of_homologousRel hcy (hzz'.trans (HomologousRel.of_sub h2)).symm
  have hy : (𝓡 4).IsInteriorPoint y := BoundarylessManifold.isInteriorPoint
  have hy' : (𝓡 4).IsInteriorPoint (y : Closed) := BoundarylessManifold.isInteriorPoint
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : Filling → Closed) y :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  exact Manifold.IsLocalCycleAt.push (o := oX.restrictOpens Filling) (o' := oX) (by simp)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Filling, Closed)) hy hy' hd
    (oX.restrictOpens_preserves Filling y) (fun _ h => Subtype.ext h) hz

/-- The interior of the piece, upstairs, is the glued space off the zero tubes. -/
theorem image_interior_fillingPiece :
    (Subtype.val : Filling → Closed) '' (fillingProjection ⁻¹' (fillingPieceMap ''
        (fillingPieceMap ⁻¹' (heightQuotient ⁻¹' {germLevel}))ᶜ)) =
      (capGluing.inl '' {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ ≤ germRadius})ᶜ := by
  ext p
  rw [mem_compl_iff, ← germLevel_lt_height_iff]
  constructor
  · rintro ⟨y, ⟨w, hw, hwy⟩, rfl⟩
    have h : germLevel ≤ heightQuotient (fillingPieceMap w) := sub_nonneg.1 w.2
    have hne : heightQuotient (fillingPieceMap w) ≠ germLevel := hw
    rw [hwy] at h hne
    exact lt_of_le_of_ne h hne.symm
  · intro hp
    refine ⟨⟨p, germLevel_pos.trans hp⟩, ?_, rfl⟩
    exact ⟨⟨toFillingQuotient ⟨p, germLevel_pos.trans hp⟩, sub_nonneg.2 hp.le⟩, hp.ne', rfl⟩

/-- **The signature of the piece**: `2` for the orientation opposite to that descended from the
standard orientation of the torus. -/
theorem isSignature_fillingPiece {oX : Manifold.Orientation (𝓡 4) Closed}
    (hX : ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl)
    (hgX : ∀ g : Multiplicative Deck, oX.Preserves oX (g • · : Closed → Closed))
    {oV : Manifold.Orientation (𝓡 4) FillingQuotient}
    (hV : (oX.restrictOpens Filling).Preserves oV toFillingQuotient)
    [ChartedSpace (EuclideanHalfSpace 4) FillingPiece] [IsManifold (𝓡∂ 4) ∞ FillingPiece]
    {oW : Manifold.Orientation (𝓡∂ 4) FillingPiece}
    (hv : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fillingPieceMap)
    (hpres : oW.Preserves (-oV) fillingPieceMap)
    (hbd : (𝓡∂ 4).boundary FillingPiece = fillingPieceMap ⁻¹' (heightQuotient ⁻¹' {germLevel}))
    {z : singularChain FillingPiece 4} (hz : Manifold.IsFundamentalCycle oW z) :
    Manifold.IsSignature 1 oW 2 := by
  classical
  have : IsManifold (𝓡∂ 4) 1 FillingPiece := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace FillingPiece := isCompact_iff_compactSpace.1 isCompact_germLevel_le
  have : Fintype (⊤ : Subgroup (Multiplicative Deck)) := Fintype.ofFinite _
  have hOV : IsOrientation
      fun (z : singularChain FillingQuotient 4) v => Manifold.IsLocalCycleAt oV z v :=
    Manifold.isOrientation_isLocalCycleAt oV (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hpres' : (-oW).Preserves oV fillingPieceMap := fun w => by
    have h := (hpres w).neg_neg
    rwa [Manifold.Orientation.neg_neg] at h
  -- the copies in the boundary
  have hmem : ∀ (i : Fin 3) (x : Bundle), 0 ≤ heightQuotient (fillingGerm i ((0 : ℝ), x)) -
      germLevel := fun i x =>
    ((Set.ext_iff.1 range_fillingGerm (fillingGerm i ((0 : ℝ), x))).1 ⟨(i, x), rfl⟩).ge
  let g : Fin 3 → C(Bundle, FillingPiece) := fun i =>
    ⟨fun x => ⟨fillingGerm i ((0 : ℝ), x), hmem i x⟩,
      ((contMDiff_fillingGerm i).continuous.comp
        (Continuous.prodMk_right (0 : ℝ))).subtype_mk _⟩
  have hginj : Injective fun x : Fin 3 × Bundle => g x.1 x.2 := fun a b h =>
    injective_fillingGerm (congrArg Subtype.val h)
  have hgr : range (fun x : Fin 3 × Bundle => g x.1 x.2) = (𝓡∂ 4).boundary FillingPiece := by
    rw [hbd]
    ext w
    have h := Set.ext_iff.1 range_fillingGerm (w : FillingQuotient)
    rw [mem_ofPred_eq, sub_eq_zero] at h
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨x, rfl⟩
      exact h.1 ⟨x, rfl⟩
    · obtain ⟨x, hx⟩ := h.2 hw
      exact ⟨x, Subtype.ext hx⟩
  have hint : fillingPieceMap '' ((𝓡∂ 4).boundary FillingPiece)ᶜ =
      {v | germLevel < heightQuotient v} := by
    rw [hbd]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact lt_of_le_of_ne (sub_nonneg.1 w.2) (Ne.symm hw)
    · intro hv'
      exact ⟨⟨v, show 0 ≤ heightQuotient v - germLevel from sub_nonneg.2 (le_of_lt hv')⟩,
        ne_of_gt hv', rfl⟩
  have hopen : IsOpen (fillingPieceMap '' ((𝓡∂ 4).boundary FillingPiece)ᶜ) := by
    rw [hint]
    exact isOpen_lt continuous_const contMDiff_heightQuotient.continuous
  have hloc : ∀ w ∉ (𝓡∂ 4).boundary FillingPiece,
      Manifold.IsLocalCycleAt oV (singularChainPush 4 fillingPieceMap (-z))
        (fillingPieceMap w) := fun w hw => by
    have hi : (𝓡∂ 4).IsInteriorPoint w :=
      ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
    exact Manifold.IsLocalCycleAt.push (by simp) fillingPieceMap hi
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      (hv.mdifferentiableAt (by simp)) (hpres' w) (fun _ h => Subtype.ext h)
      (hz.neg_orientation.2.2 w hi)
  obtain ⟨s, hs, h2⟩ := _root_.CassonGordon.exists_isSignature_of_quotientPiece
    (ι := (⟨Subtype.val, continuous_subtype_val⟩ : C(Filling, Closed)))
    Filling.isOpen.isOpenEmbedding_subtypeVal (fun _ _ => rfl)
    isQuotientCoveringMap_fillingProjection (isOrientation_closedChainOrientation oX) hOV
    (mapsOrientation_filling hV) hginj hgr hz.neg_orientation (κ := fillingPieceMap)
    IsEmbedding.subtypeVal hopen hloc
  rw [hbd] at h2
  change 2 * s = (Oriented.selfPairing _ _).signatureOn (classesIn (Subtype.val '' _) 2) -
    ((Oriented.selfPairing _ _).weighted _ _).signatureOn (classesIn (Subtype.val '' _) 2) at h2
  rw [image_interior_fillingPiece, ← LinearMap.BilinForm.weighted_one (B := Oriented.selfPairing
      (isOrientation_closedChainOrientation oX) (k := 2) rfl)
      (ρ := cohomologyRep (Multiplicative Deck) Closed 2),
    signatureOn_weighted_offZeroTubes hX hgX isUnit_one (by simp [MonoidAlgebra.one_def]),
    LinearMap.BilinForm.weighted_one (B := Oriented.selfPairing
      (isOrientation_closedChainOrientation oX) (k := 2) rfl)
      (ρ := cohomologyRep (Multiplicative Deck) Closed 2),
    signatureOn_weighted_offZeroTubes hX hgX (isUnit_subgroupReflection ⊤)
      (mapDomain_inv_subgroupReflection ⊤),
    LinearMap.BilinForm.weighted_one, signatureOn_torus, signatureOn_torus_reflection] at h2
  have hs' := hs.neg_orientation
  rw [show -s = (2 : ℤ) by omega, Manifold.Orientation.neg_neg] at hs'
  exact hs'

end Knot.CassonGordon.Hex

end
