/-
Every move of a surface comes from a model of a small piece.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.FourHoledModel
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryAnnulus
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.LocalSystem
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Pull
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# Edges of the graph of moves

## Main results

-/

open scoped Manifold ContDiff Topology
open Set Function Metric Surface SimpleGraph BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {N N' : Marking X}

/-- The markings are carried, up to isotopy, from markings of a model of a place of moves which
differ by a move of the given kind. -/
def ComesFromModel (k : MoveKind) (N N' : Marking X) : Prop :=
  ∃ (V : Set S) (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
    (_ : IsManifold (𝓡∂ 2) ∞ Y) (_ : T2Space Y) (Z : ESurface (𝓡∂ 2) Y) (π : Y → S) (M : Marking X)
    (hπ : IsInnerModel Z M V π) (R R' : Marking Z), Marking.IsMovePiece V ∧ M.IsStandard ∧
      R.IsStandard ∧ R'.IsStandard ∧ (hπ.push R).toClass = N.toClass ∧
      (hπ.push R').toClass = N'.toClass ∧ k.Rel R R'

/-- Twists about curves of the marking. -/
theorem comesFromModel_twist (hS : IsOfType S g n 0) (hN : N.IsStandard) {c : Set S}
    (hc : c ∈ N.curves) {t : homeoGroup X.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t))
    (hi : Marking.IsImage (t : S ≃ₜ S) N N') : ComesFromModel .twist N N' := by
  obtain ⟨V, hVa, hcV, -, hV⟩ := exists_isMovePiece_of_curve hc
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hVa
  have := Z.t2Space
  obtain ⟨R, hR, hRN⟩ := hπ.exists_push_eq (agreeOutside_refl hVa) hN
  obtain ⟨t', ht', h⟩ := exists_twist_lift hπ hcV ht
  refine ⟨V, Y, _, _, ‹_›, ‹_›, Z, π, _, hπ, R, imageMarking t' R, hV, hN, hR,
    isStandard_imageMarking t' hR, congrArg _ hRN, ?_, _, t', .inl ?_, ht',
    isImage_imageMarking t' R⟩
  · rw [h, hRN, eq_imageMarking t hi]
  · rw [← preimage_curves hπ R, hRN]
    exact ⟨c, ⟨hc, hcV⟩, rfl⟩

/-- Twists about curves parallel to a boundary circle. -/
theorem comesFromModel_boundaryTwist (hS : IsOfType S g n 0) (hN : N.IsStandard) {c d : Set S}
    (hd : IsBoundaryCircle I d) (hcd : CoboundAnnulus c d)
    {t : homeoGroup X.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t))
    (hi : Marking.IsImage (t : S ≃ₜ S) N N') : ComesFromModel .twist N N' := by
  obtain ⟨d', Γ, hΓ, -⟩ := exists_isParallelChart_toBoundary X.finrank_eq_two ht hcd
    isOpen_univ (subset_univ d)
  have hcb : Disjoint c (I.boundary S) := disjoint_left.2 fun x hx => by
    obtain ⟨p, -, rfl⟩ := hΓ.image_zero.symm.subset hx
    exact hΓ.range_subset (mem_range_self p)
  obtain ⟨P, G, hP, hG, hGP, hG1, hcG⟩ := exists_annulus_pants N hd hcd hcb
  -- the curve of the twist is moved into the pair of pants
  have hGP' : G '' {p | p.2 = 0} ⊆ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact hGP p fun h => zero_ne_one ((show p.2 = 0 from hp).symm.trans h)
  obtain ⟨Γ', hΓ'⟩ := isParallelIn_of_coboundAnnulus X hcG hcb
    (disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hP.isAdapted (hGP' hx))
  obtain ⟨q, hq, hqc⟩ := exists_isIsotopy_carry X hΓ' disjoint_compl_left
  have ht₁ : IsLeftDehnTwist X.orientation (G '' {p | p.2 = 0}) (HomeoMod.mk (q * t * q⁻¹)) :=
    hqc ▸ isLeftDehnTwist_conj q ht
  have hmk : HomeoMod.mk (q * t * q⁻¹) = HomeoMod.mk t := by
    simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq ⊢
    rw [hq, one_mul, inv_one, mul_one]
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hP.isAdapted
  have := Z.t2Space
  obtain ⟨R, hR, hRN⟩ := hπ.exists_push_eq (agreeOutside_refl hP.isAdapted) hN
  obtain ⟨t', ht', h⟩ := exists_twist_lift hπ hGP' ht₁
  refine ⟨P, Y, _, _, ‹_›, ‹_›, Z, π, _, hπ, R, imageMarking t' R, .inl hP.isOfType, hN, hR,
    isStandard_imageMarking t' hR, congrArg _ hRN, ?_, _, t', .inr ?_, ht',
    isImage_imageMarking t' R⟩
  · rw [h, hRN, toClass_imageMarking_of_mk_eq hmk, eq_imageMarking t hi]
  · exact exists_annulus_lift hπ hG hGP hG1

omit [T2Space S] in
/-- Braiding moves. -/
theorem comesFromModel_braiding (hS : IsOfType S g n 0) (hN' : N'.IsStandard)
    (h : N.IsBraidingMove N') : ComesFromModel .braiding N N' := by
  obtain ⟨φ, hφ, hc, hp, hs⟩ := h
  have hP : IsPants N' (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) := hφ.1.2.2.1
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hP.isAdapted
  have := Z.t2Space
  obtain ⟨R, hR, hRN⟩ := hπ.exists_push_eq (agreeOutside_refl hP.isAdapted) hN'
  obtain ⟨R', hb, hRN', hst⟩ := exists_braiding_lift hπ (R := R) (N := N) (φ := φ) (by rwa [hRN])
    Subset.rfl (by rwa [hRN]) (by rwa [hRN]) (by rwa [hRN])
  exact ⟨_, Y, _, _, ‹_›, ‹_›, Z, π, N', hπ, R', R, .inl hP.isOfType, hN', hst hR, hR,
    congrArg _ hRN', congrArg _ hRN, hb⟩

/-- **Lifts of S-moves.**  An S-move about a curve inside a piece comes, up to isotopy, from an
S-move of every model of the piece. -/
theorem exists_sMove_lift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T2Space Y]
    {Z : ESurface I' Y} {V : Set S} {π : Y → S} (hπ : IsInnerModel Z N V π) (hN : N.IsStandard)
    {c : Set S} (hc : c ∈ N.curves) (hcV : c ⊆ V) {φ : ℂ → S} (hφ : N.IsStandardChart φ)
    (hhole : ∀ a ∈ Planar.pantsHoles, φ '' Planar.holeCircle a = c)
    {tc tb t : homeoGroup X.orientation (∅ : Set S)}
    (htc : IsLeftDehnTwist X.orientation c (HomeoMod.mk tc))
    (htb : IsLeftDehnTwist X.orientation (φ '' Planar.longitude) (HomeoMod.mk tb))
    (ht : HomeoMod.mk t = HomeoMod.mk (tc * tb * tc)) (hi : Marking.IsImage (t : S ≃ₜ S) N' N) :
    ∃ R R' : Marking Z, R.IsStandard ∧ R'.IsStandard ∧ (hπ.push R).toClass = N.toClass ∧
      (hπ.push R').toClass = N'.toClass ∧ R.IsSMove R' := by
  have hVa := hπ.isAdapted
  obtain ⟨R, hR, hRN⟩ := hπ.exists_push_eq (agreeOutside_refl hVa) hN
  -- the pair of pants on both sides of the curve
  have hsub := subsingleton_points_inter hc
  have hP : IsPants N (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) := hφ.1.2.2.1
  have hPV : φ '' Planar.openHoledDisc 2 Planar.pantsHoles ⊆ V := by
    refine (hP.subset_or_disjoint hVa).resolve_right fun hd => ?_
    have hl := (map_leftPoint_eq_rightPoint hφ.1 hhole hsub).2
    exact disjoint_left.1 (hd.closure_left (isOpen_of_isAdapted hVa)) (vertex_mem_closure_of_chart
      hφ.1 rfl Planar.isPantsSeams_standardSeams (by simp [PantsModel.vertices_eq])) (hcV hl)
  have hlV : φ '' Planar.longitude ⊆ V :=
    (image_longitude_subset hφ.1 hhole hsub).trans (union_subset hPV hcV)
  obtain ⟨ψ, hψ, he⟩ := exists_standardChart_lift hπ (R := R) (φ := φ) (by rwa [hRN]) hPV
  have himg : ∀ A ⊆ Planar.holedDisc 2 Planar.pantsHoles, φ '' A ⊆ V → ψ '' A = π ⁻¹' (φ '' A) :=
    fun A hA hAV => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (he (hA hz)).symm⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, (hπ.eq_of_apply_eq (hπ.preimage_eq.subset (show π y ∈ V from
        e ▸ hAV (mem_image_of_mem φ hz))) (e.symm.trans (he (hA hz)).symm)).symm⟩
  -- the twists
  obtain ⟨tc', htc', hc'⟩ := exists_twist_lift hπ hcV htc
  obtain ⟨tb', htb', hb'⟩ := exists_twist_lift hπ hlV htb
  set τ := tc' * tb' * tc' with hτ
  have hτR : imageMarking τ (imageMarking τ⁻¹ R) = R := by
    rw [← imageMarking_mul, mul_inv_cancel, imageMarking_one]
  refine ⟨R, imageMarking τ⁻¹ R, hR, isStandard_imageMarking _ hR, congrArg _ hRN, ?_, π ⁻¹' c, ?_,
    ψ, hψ, fun a ha => ?_, tc', tb', τ, htc', ?_, rfl, ?_⟩
  · have e₁ : ∀ Q : Marking Z, markingClassImage (tc * tb * tc) (hπ.push Q).toClass =
        (hπ.push (imageMarking τ Q)).toClass := fun Q => by
      rw [markingClassImage_toClass, imageMarking_mul, imageMarking_mul, hτ, imageMarking_mul,
        imageMarking_mul, hc', ← markingClassImage_toClass,
        ← markingClassImage_toClass tc (hπ.push _), hb', ← markingClassImage_toClass,
        ← markingClassImage_toClass tb (hπ.push _), hc']
    have e₂ : markingClassImage (tc * tb * tc) N'.toClass = N.toClass := by
      rw [eq_imageMarking t hi, markingClassImage_toClass]
      exact toClass_imageMarking_of_mk_eq ht.symm N'
    have e₃ := congrArg (markingClassImage (tc * tb * tc)⁻¹) ((e₁ (imageMarking τ⁻¹ R)).trans
      ((congrArg (fun Q => (hπ.push Q).toClass) hτR).trans ((congrArg _ hRN).trans e₂.symm)))
    simpa only [markingClassImage_toClass, ← imageMarking_mul, inv_mul_cancel, imageMarking_one]
      using e₃
  · rw [← preimage_curves hπ R, hRN]
    exact ⟨c, ⟨hc, hcV⟩, rfl⟩
  · have hC : Planar.holeCircle a ∈ Planar.circles 2 Planar.pantsHoles :=
      mem_insert_of_mem _ (mem_image_of_mem _ ha)
    obtain ⟨k, hk⟩ := PantsModel.circles_eq ▸ hC
    rw [himg _ (hk ▸ PantsModel.carrier_eq ▸ PantsModel.pants.sphere_subset_carrier k)
      (by rw [hhole a ha]; exact hcV), hhole a ha]
  · rwa [himg _ (PantsModel.carrier_eq ▸ (PantsModel.seams_subset Planar.isPantsSeams_standardSeams
      (mem_insert _ _)).1) hlV]
  · conv_rhs => rw [← hτR]
    exact isImage_imageMarking τ _

/-- S-moves. -/
theorem comesFromModel_sMove (hS : IsOfType S g n 0) (hN : N.IsStandard)
    (h : N.IsSMove N') : ComesFromModel .sMove N N' := by
  obtain ⟨c, hc, φ, hφ, hhole, tc, tb, t, htc, htb, ht, hi⟩ := h
  obtain ⟨V, hVa, hcV, -, hV⟩ := exists_isMovePiece_of_curve hc
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hVa
  have := Z.t2Space
  obtain ⟨R, R', hR, hR', e, e', h⟩ := exists_sMove_lift hπ hN hc hcV hφ hhole htc htb ht hi
  exact ⟨V, Y, _, _, ‹_›, ‹_›, Z, π, N, hπ, R, R', hV, hN, hR, hR', e, e', h⟩

/-- The seams of the standard marking of the four-holed sphere lie in it. -/
theorem subset_carrier_of_mem_fusionSeams {s : Set ℂ} (hs : s ∈ Planar.fusionSeams) :
    s ⊆ FusionWitness.sphere4.carrier := by
  have key : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' c : Set ℂ} {p : ℂ} {T : Set (Set ℂ)} {s : Set ℂ},
      FusionWitness.IsCut c p W W' → FusionWitness.IsPiece ψ W c p → Planar.IsPantsSeams T → s ∈ T →
      ψ '' s ⊆ FusionWitness.sphere4.carrier := by
    rintro ψ W W' c p T s hc hψ hT hs _ ⟨z, hz, rfl⟩
    rcases FusionWitness.mapsTo_carrier hψ ((PantsModel.seams_subset hT hs).1 hz) with (h | h) | h
    exacts [FusionWitness.subset_carrier hc h,
      FusionWitness.sphere4.inner_subset_carrier (hc.1 h), h.1]
  rw [FusionWitness.fusionSeams_eq] at hs
  rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact key FusionWitness.isCut_fusion FusionWitness.isPiece_inner
      Planar.isPantsSeams_standardSeams hs
  · exact key (FusionWitness.isCut_symm FusionWitness.isCut_fusion) FusionWitness.isPiece_outer
      FusionWitness.isPantsSeams_outerSeams hs

/-- The mirror keeps the standard four-holed sphere. -/
theorem mirror_mem_carrier {z : ℂ} (hz : z ∈ FusionWitness.sphere4.carrier) :
    Planar.mirror z ∈ FusionWitness.sphere4.carrier := by
  have h0 := FusionWitness.norm_mirror_sub z 0
  have h1 := FusionWitness.norm_mirror_sub z (-2)
  have h2 := FusionWitness.norm_mirror_sub z 2
  simp [Planar.mirror, map_ofNat] at h0 h1 h2
  rw [FusionWitness.carrier_eq] at hz ⊢
  simp [Planar.holedDisc, Planar.fourHoles, Planar.mirror, dist_eq_norm, h1, h2] at hz ⊢
  tauto

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The four-holed piece of a fusion. -/
theorem outer_of_isPieceChart {c V : Set S}
    (hV : IsCutComponent I (N.curves \ {c}) V) (hcV : c ⊆ V) : outer N V = N.curves \ {c} := by
  ext d
  refine ⟨fun hd => ⟨hd.1, fun e => hd.2 (e ▸ hcV)⟩, fun hd => ⟨hd.1, fun hdV => ?_⟩⟩
  obtain ⟨x, hx⟩ := curve_nonempty N hd.1
  exact (mem_region.1 (subset_region hV (hdV hx))).2 d hd hx

omit [T2Space S] in
/-- The chart of a fusion is a model of its four-holed piece, and the markings are those of the
standard fusion there. -/
theorem exists_push_fusion {c : Set S} (hc : c ∈ N.curves) {φ : ℂ → S}
    (hφ : IsPieceChart X (N.curves \ {c}) (N.points ∪ X.markedPoints) 4 Planar.fourHoles φ)
    (hφc : φ '' Planar.fusionCurve = c) (hpt : φ Planar.fusionPoint ∈ N.points)
    (hs : seamsIn N.seams (φ '' Planar.openHoledDisc 4 Planar.fourHoles) =
      (fun s => φ '' s) '' Planar.fusionSeams) :
    ∃ hπ : IsInnerModel FusionWitness.eSurface N (φ '' Planar.openHoledDisc 4 Planar.fourHoles)
        fun p : FusionWitness.Sphere4 => φ p,
      hπ.push FusionWitness.fusionMarking = N ∧
      (hπ.push FusionWitness.mirrorMarking).curves =
        insert (φ '' (Planar.mirror '' Planar.fusionCurve)) (N.curves \ {c}) ∧
      (hπ.push FusionWitness.mirrorMarking).points =
        insert (φ (Planar.mirror Planar.fusionPoint)) (N.points \ c) ∧
      (hπ.push FusionWitness.mirrorMarking).seams =
        (N.seams \ seamsIn N.seams (φ '' Planar.openHoledDisc 4 Planar.fourHoles)) ∪
          (fun s => φ '' (Planar.mirror '' s)) '' Planar.fusionSeams := by
  set V := φ '' Planar.openHoledDisc 4 Planar.fourHoles with hVdef
  have hcut : IsCutComponent I (N.curves \ {c}) V := hφ.2.2.1
  have hin : FusionWitness.sphere4.inner ⊆ FusionWitness.sphere4.carrier :=
    FusionWitness.sphere4.inner_subset_carrier
  have hcV : c ⊆ V := by
    rw [← hφc, hVdef, ← FusionWitness.inner_eq]
    exact image_mono FusionWitness.fusionCurve_subset_inner
  have hout := outer_of_isPieceChart hcut hcV
  have himg : ∀ A ⊆ FusionWitness.sphere4.carrier,
      (fun p : FusionWitness.Sphere4 => φ p) '' (FusionWitness.lift '' A) = φ '' A := fun A hA => by
    rw [image_image]
    exact image_congr fun z hz => congrArg φ (FusionWitness.val_lift (hA hz))
  have hF := FusionWitness.fusionCurve_subset_inner.trans hin
  have hm : Planar.mirror '' Planar.fusionCurve ⊆ FusionWitness.sphere4.carrier :=
    FusionWitness.isCut_mirror.1.trans hin
  -- the points of the marking in the piece are those on the curve
  have hpV : N.points \ V = N.points \ c := by
    ext p
    refine and_congr_right fun hp => not_congr ⟨fun hpV => ?_, fun hpc => hcV hpc⟩
    obtain ⟨d, hd, hpd⟩ := N.points_subset hp
    by_contra hpc
    exact (mem_region.1 (subset_region hcut hpV)).2 d ⟨hd, fun e => hpc (e ▸ hpd)⟩ hpd
  have hpc : N.points ∩ c = {φ Planar.fusionPoint} := by
    have hmem : φ Planar.fusionPoint ∈ c :=
      hφc ▸ mem_image_of_mem φ FusionWitness.fusionPoint_mem
    ext p
    refine ⟨fun hp => (N.existsUnique_point c hc).unique hp ⟨hpt, hmem⟩, ?_⟩
    rintro rfl
    exact ⟨hpt, hmem⟩
  refine ⟨isInnerModel_of_pieceChart (hout ▸ hφ) rfl, Marking.ext ?_ ?_ ?_, ?_, ?_, ?_⟩
  · show outer N V ∪ (fun d => _ '' d) '' {FusionWitness.lift '' Planar.fusionCurve} = N.curves
    rw [image_singleton, himg _ hF, hφc, hout, sdiff_union_of_subset (singleton_subset_iff.2 hc)]
  · show N.points \ V ∪ _ '' {FusionWitness.lift Planar.fusionPoint} = N.points
    rw [hpV, image_singleton, FusionWitness.val_lift (hF FusionWitness.fusionPoint_mem), ← hpc,
      sdiff_union_inter]
  · show (N.seams \ seamsIn N.seams V) ∪ (fun d => _ '' d) '' FusionWitness.fusionMarking.seams =
      N.seams
    rw [FusionWitness.fusionMarking_seams, image_image,
      image_congr fun s hs => himg s (subset_carrier_of_mem_fusionSeams hs), ← hs,
      sdiff_union_of_subset fun A hA => hA.1]
  · show outer N V ∪ (fun d => _ '' d) ''
      {FusionWitness.lift '' (Planar.mirror '' Planar.fusionCurve)} = _
    rw [image_singleton, himg _ hm, hout, union_singleton]
  · show N.points \ V ∪ _ '' {FusionWitness.lift (Planar.mirror Planar.fusionPoint)} = _
    rw [hpV, image_singleton, FusionWitness.val_lift (hm (mem_image_of_mem _
      FusionWitness.fusionPoint_mem)), union_singleton]
  · show (N.seams \ seamsIn N.seams V) ∪ (fun d => _ '' d) '' FusionWitness.mirrorMarking.seams = _
    rw [FusionWitness.mirrorMarking_seams, image_image]
    refine congrArg _ (image_congr fun s hs => himg _ ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact mirror_mem_carrier (subset_carrier_of_mem_fusionSeams hs hz)

omit [T2Space S] in
/-- Fusion moves. -/
theorem comesFromModel_fusion (hN : N.IsStandard) (hN' : N'.IsStandard)
    (h : N.IsFusionMove N') : ComesFromModel .fusion N N' := by
  obtain ⟨c, hc, φ, hφ, hφc, hpt, hs, hc', hp', hs'⟩ := h
  obtain ⟨hπ, e₁, h₁, h₂, h₃⟩ := exists_push_fusion hc hφ hφc hpt hs
  have e₂ : hπ.push FusionWitness.mirrorMarking = N' :=
    Marking.ext (h₁.trans hc'.symm) (h₂.trans hp'.symm) (h₃.trans hs'.symm)
  have hcV : c ⊆ φ '' Planar.openHoledDisc 4 Planar.fourHoles := by
    rw [← hφc, ← FusionWitness.inner_eq]
    exact image_mono FusionWitness.fusionCurve_subset_inner
  have hout := outer_of_isPieceChart hφ.2.2.1 hcV
  have hinner : inner N (φ '' Planar.openHoledDisc 4 Planar.fourHoles) = {c} := by
    ext d
    refine ⟨fun hd => by_contra fun hdc => ?_, fun hd => hd ▸ ⟨hc, hcV⟩⟩
    exact (hout.symm.subset ⟨hd.1, hdc⟩).2 hd.2
  have hV := isMovePiece_of_ncard_eq_one hπ.isAdapted (by rw [hinner, ncard_singleton])
  have hstd : ∀ {Q : Marking FusionWitness.eSurface}, (hπ.push Q).IsStandard → Q.IsStandard :=
    fun {Q} hQ => by
    obtain ⟨Q', hQ', e⟩ := hπ.exists_push_eq (agreeOutside_self_push hπ Q) hQ
    exact push_injective hπ e ▸ hQ'
  exact ⟨_, FusionWitness.Sphere4, _, _, inferInstance, inferInstance, FusionWitness.eSurface, _, N,
    hπ, FusionWitness.fusionMarking, FusionWitness.mirrorMarking, hV, hN, hstd (by rwa [e₁]),
    hstd (by rwa [e₂]), congrArg _ e₁, congrArg _ e₂, FusionWitness.isFusionMove⟩

/-- **Every move comes from a model of a small piece.** -/
theorem comesFromModel (hS : IsOfType S g n 0) (hN : N.IsStandard) (hN' : N'.IsStandard)
    {k : MoveKind} (h : k.Rel N N') : ComesFromModel k N N' := by
  cases k with
  | twist =>
    obtain ⟨c, t, hc | ⟨d, hd, hcd⟩, ht, hi⟩ := h
    exacts [comesFromModel_twist hS hN hc ht hi, comesFromModel_boundaryTwist hS hN hd hcd ht hi]
  | braiding => exact comesFromModel_braiding hS hN' h
  | fusion => exact comesFromModel_fusion hN hN' h
  | sMove => exact comesFromModel_sMove hS hN h

omit [T2Space S] in
/-- Every marking of a standard class is standard. -/
theorem isStandard_of_toClass_eq {a : StandardMarkingClass X} (h : N.toClass = a.1) :
    N.IsStandard := by
  obtain ⟨M, hM, hstd⟩ := a.2
  obtain ⟨t, -, rfl⟩ := exists_imageMarking_eq (hM.trans h.symm)
  exact isStandard_imageMarking t hstd

/-- **Edges are inside places of moves.** -/
theorem exists_insideWalk_of_adj (hS : IsOfType S g n 0) {x y : StandardMarkingClass X}
    (h : (Surface.legoGraph X).Adj x y) :
    ∃ (A B : StandardMarking X) (hA : cls A = x) (hB : cls B = y) (V : Set S)
      (p : (Surface.legoGraph X).Walk (cls A) (cls B)), Marking.IsMovePiece V ∧
        Marking.AgreeOutside V A.1 B.1 ∧ InsideWalk V A B p ∧ p.copy hA hB = .cons h .nil := by
  -- a model of a place of moves with a step over the edge
  obtain ⟨V, Y, _, _, _, _, Z, π, M, hπ, R, R', hM, hV, hR, hR', l, hl⟩ :
      ∃ (V : Set S) (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
        (_ : IsManifold (𝓡∂ 2) ∞ Y) (_ : T2Space Y) (Z : ESurface (𝓡∂ 2) Y) (π : Y → S)
        (M : Marking X) (hπ : IsInnerModel Z M V π) (R R' : StandardMarking Z) (hM : M.IsStandard),
        Marking.IsMovePiece V ∧ cls (pushStd hπ hM R) = x ∧ cls (pushStd hπ hM R') = y ∧
          ∃ l : Letter, l.Leads (cls R) (cls R') := by
    obtain ⟨l, N, N', hN, hN', hl⟩ := exists_leads_of_adj h
    have hs := isStandard_of_toClass_eq hN
    have hs' := isStandard_of_toClass_eq hN'
    cases l with
    | fwd k =>
      obtain ⟨V, Y, _, _, _, _, Z, π, M, hπ, R, R', hV, hM, hR, hR', e, e', hk⟩ :=
        comesFromModel hS hs hs' hl
      exact ⟨V, Y, _, _, _, ‹_›, Z, π, M, hπ, ⟨R, hR⟩, ⟨R', hR'⟩, hM, hV, Subtype.ext (e.trans hN),
        Subtype.ext (e'.trans hN'), .fwd k, R, R', rfl, rfl, hk⟩
    | bwd k =>
      obtain ⟨V, Y, _, _, _, _, Z, π, M, hπ, R, R', hV, hM, hR, hR', e, e', hk⟩ :=
        comesFromModel hS hs' hs hl
      exact ⟨V, Y, _, _, _, ‹_›, Z, π, M, hπ, ⟨R', hR'⟩, ⟨R, hR⟩, hM, hV, Subtype.ext (e'.trans hN),
        Subtype.ext (e.trans hN'), .bwd k, R', R, rfl, rfl, hk⟩
  refine ⟨_, _, hR, hR', V, (Walk.cons h .nil).copy hR.symm hR'.symm, hV,
    agreeOutside_trans (agreeOutside_symm (agreeOutside_self_push hπ R.1))
      (agreeOutside_self_push hπ R'.1), ?_, by simp⟩
  subst hR hR'
  have hadj : (Surface.legoGraph Z).Adj (cls R) (cls R') := (near_of_leads hl).resolve_left fun e =>
    h.ne (congrArg (pushClass hπ hM) e)
  refine .of_runsThrough Subset.rfl hV hπ hM (Walk.cons hadj .nil) rfl rfl ?_
  exact .cons (p := Walk.cons h .nil) (by simp) (.nil _)

/-- **The reduction to small surfaces.**  If the complexes of moves of the surfaces of types
`(0, 3)`, `(0, 4)`, `(0, 5)`, `(1, 1)` and `(1, 2)` are simply connected, then so are those of all
surfaces. -/
theorem isSimplyConnectedWith_of_small
    (hsmall : ∀ {h b}, IsSmallType h b → IsSimplyConnectedType h b) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) : (Surface.legoGraph X).IsSimplyConnectedWith (relatorCells X) := by
  obtain ⟨M, hM⟩ := exists_isStandard X hS hgn
  have : Nonempty (StandardMarkingClass X) := ⟨cls ⟨M, hM⟩⟩
  refine (isLocalSystem_insideWalk hsmall hS).isSimplyConnectedWith hS
    (fun ⟨_, A, hA, hA'⟩ => ⟨⟨A, hA'⟩, Subtype.ext hA⟩) (fun A B h => exists_chain_insideWalk hS h)
    fun x y h => ?_
  obtain ⟨A, B, hA, hB, V, p, hV, hag, hp, e⟩ := exists_insideWalk_of_adj hS h
  exact ⟨A, B, hA, hB, V, p, hV, hag, hp, .of_eq e⟩

end AdditionalLemmas.Lego
