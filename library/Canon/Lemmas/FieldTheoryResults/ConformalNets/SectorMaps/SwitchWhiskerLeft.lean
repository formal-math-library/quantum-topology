/-
The switch and whiskers on the left.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerRight

/-!
# The switch whiskered on the left

When the presentations of fused vacuum sectors are associative, a switch whiskered on the left
and dewhiskered is, up to the associators, the switch with a whiskered first sector. Here the
associators of whiskers enter through their inverses.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchFirst_whiskerLeft`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_whiskerLeft`: the two halves.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_whiskerLeft`: the switch.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {op : Operations} {A B C N : FiniteNet}

/-- A square of two isomorphisms of sectors read backwards. -/
theorem comp_inv_of_comp_hom {X Y X₀ Y₀ : SectorObj} (e : X ≅ Y) (e₀ : X₀ ≅ Y₀)
    {M : Y.sector.sector.space →L[ℂ] Y₀.sector.sector.space}
    {M₁ : X.sector.sector.space →L[ℂ] X₀.sector.sector.space}
    (h : M ∘L SectorHom.toCLM e.hom = SectorHom.toCLM e₀.hom ∘L M₁) :
    M₁ ∘L SectorHom.toCLM e.inv = SectorHom.toCLM e₀.inv ∘L M :=
  ContinuousLinearMap.ext fun v => by
    show M₁ (SectorHom.toCLM e.inv v) = SectorHom.toCLM e₀.inv (M v)
    refine (DFunLike.congr_fun (congrArg SectorHom.toCLM e₀.hom_inv_id) _).symm.trans ?_
    refine congrArg (SectorHom.toCLM e₀.inv) ((DFunLike.congr_fun h _).symm.trans ?_)
    exact congrArg M (DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v)

section

variable {G : Defect A B} {D D' : Defect B C} {E E' : Defect C N} {H : DefectSector D D'}
  {K : DefectSector E E'} {Y : DefectSector (op.comp D E) (op.comp D' E')}
  {Y' : DefectSector (op.comp (op.comp G D) E) (op.comp (op.comp G D') E')}
  {c : HorizontalFusion (op.middle C) (op.fusion D E) (op.fusion D' E') H.sector K.sector
    Y.sector}
  {c' : HorizontalFusion (op.middle C) (op.fusion (op.comp G D) E) (op.fusion (op.comp G D') E')
    (op.whiskerLeft G H).sector K.sector Y'.sector}
  {W : Y'.sector.space →L[ℂ] (op.whiskerLeft G Y).sector.space}

/-- **The first half of a switch, whiskered on the left.** -/
theorem switchFirst_whiskerLeft
    (hW : IsTripleAssociator (op.leftFusion G H) c' c (op.leftFusion G Y) W)
    {cGD : op.VacuumPresentation G D'} {cDE : op.VacuumPresentation D' E}
    {c₁ : op.VacuumPresentation (op.comp G D') E} {c₂ : op.VacuumPresentation G (op.comp D' E)}
    (hc : IsAssociativeTriple cGD cDE c₁ c₂)
    {k : (op.whiskerLeft G Y).sector.space →L[ℂ]
      (op.whiskerLeft G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K))).sector.space}
    (hk : IsPairMap (op.leftFusion G Y)
      (op.leftFusion G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)))
      (ContinuousLinearMap.id ℂ _) (SectorHom.toCLM (switchFirst c cDE).hom) k)
    {l : (op.vertical (op.whiskerLeft G (op.whiskerRight H E))
        (op.whiskerLeft G (op.whiskerLeft D' K))).sector.space →L[ℂ]
      (op.vertical (op.whiskerRight (op.whiskerLeft G H) E)
        (op.whiskerLeft (op.comp G D') K)).sector.space}
    (hl : op.IsVerticalValue (op.whiskerAssociator G H E).inv (whiskerCompositeLeft cGD K).inv
      l) (v) :
    l (SectorHom.toCLM
        (dewhiskerLeft (op.whiskerRight H E) (op.whiskerLeft D' K) c₂).hom (k (W v))) =
      SectorHom.toCLM (switchFirst c' c₁).hom v := by
  obtain ⟨p₁, q₁, hAH⟩ := (op.exists_whiskerAssociator G H E).choose_spec
  obtain ⟨p₁', q₁', hAK⟩ := (exists_whiskerCompositeLeft cGD K).choose_spec
  have q₁i : SectorObj.lowerFunctor.map (op.whiskerAssociator G H E).inv =
      (op.compAssociator G D' E).inv :=
    congrArg Iso.inv (Iso.ext q₁ : SectorObj.lowerFunctor.mapIso (op.whiskerAssociator G H E) =
      op.compAssociator G D' E)
  have p₁i : SectorObj.upperFunctor.map (whiskerCompositeLeft cGD K).inv =
      (op.compAssociator G D' E).inv :=
    congrArg Iso.inv (Iso.ext p₁' : SectorObj.upperFunctor.mapIso (whiskerCompositeLeft cGD K) =
      op.compAssociator G D' E)
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K.sector (op.isVacuum_vacuum E)
    C.isConformal E.isDefect isUpper_toWhiteEnd_standard
  obtain ⟨M₁, hM₁, hM₁res⟩ := exists_isPairMap_resolution (op.leftFusion (op.comp G D') K) c₁
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun i => IsWhiteEndMap.commutesSecond (hTu i)
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerRight (op.whiskerLeft G H) E) (op.whiskerLeft (op.comp G D') K))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM₁ p).comp_upper (commutesFirst_id _)
      (fun _ => rfl) (IsWhiteEndMap.comp_rightPart (hTu p.2))
  refine (hQres (hM₁res isResolution_one hT)).ext fun p => ?_
  have hb : IsWhiteEndMap K.sector (op.vacuum E).sector (T p.2) := hTu p.2
  obtain ⟨MD, hMD⟩ := exists_isPairMap (op.leftFusion D' K) cDE
    (a := ContinuousLinearMap.id ℂ (op.vacuum D').sector.space) (fun _ => rfl) hb.commutesSecond
  have hMDw : IsWhiteEndMap (op.whiskerLeft D' K).sector (op.vacuum (op.comp D' E)).sector MD :=
    hMD.comp_toWhiteEnd B.isConformal (op.comp D' E).isDefect (commutesFirst_id _)
      (fun _ => rfl) hb.comp_rightPart fun _ => rfl
  obtain ⟨M, hM⟩ := exists_isPairMap (op.leftFusion G (op.whiskerLeft D' K)) c₂
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl) hMDw.commutesSecond
  obtain ⟨PD, hPD⟩ := exists_isPairMap c (op.rightFusion H E)
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) hb.commutesSecond
  obtain ⟨PP, hPP⟩ := exists_isPairMap (op.leftFusion G Y)
    (op.leftFusion G (op.whiskerRight H E))
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl)
    (hPD.commutesSecond B.isConformal (op.comp D E).isDefect (commutesFirst_id _) (fun _ => rfl)
      hb.comp_rightPart fun _ => rfl)
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.rightFusion (op.whiskerLeft G H) E)
    (a := ContinuousLinearMap.id ℂ (op.whiskerLeft G H).sector.space) (fun _ => rfl)
    hb.commutesSecond
  obtain ⟨VD, hVD⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
    (op.isBimoduleUnitary_vacuumIso _) hMDw.comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.leftFusion G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)))
    (op.leftFusion G (op.whiskerRight H E))
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl) fun n =>
    hVD.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toWhiteEnd_standard hMDw (B.net.map toGluingWhite n)
  obtain ⟨Q', hQ'⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft G (op.whiskerRight H E)) (op.whiskerLeft G (op.whiskerLeft D' K)))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM.comp_upper (commutesFirst_id _) (fun _ => rfl) hMDw.comp_rightPart)
  -- the squares
  have eM : M₁ p ∘L SectorHom.toCLM (whiskerCompositeLeft cGD K).inv =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator G D' E).inv) ∘L M :=
    comp_inv_of_comp_hom (whiskerCompositeLeft cGD K)
      (op.vacuumFunctor.mapIso (op.compAssociator G D' E))
      (hAK.natural_pairMap hc (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
        (isPairMap_id cGD) hMD (hM₁ p) hM).symm
  have eP : SectorHom.toCLM (op.whiskerAssociator G H E).hom ∘L P' = PP ∘L W :=
    hW.natural_pairMap hAH (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id (op.leftFusion G H)) hPD hP' hPP
  have eQ : Q p ∘L l = SectorHom.toCLM (op.whiskerAssociator G H E).inv ∘L Q' :=
    hl.comp_slice p₁i eM hQ' (hQ p)
  have ek : P₂ ∘L k = PP := by
    have h := hP₂.comp (commutesFirst_id _) hk
    rw [switchFirst_slice hb hMD hPD hVD] at h
    exact h.unique (commutesFirst_id _) hPP
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _ ((DFunLike.congr_fun
    (dewhiskerLeft_slice hMDw hVD hM hP₂ hQ') _).trans ((DFunLike.congr_fun ek (W v)).trans
      (DFunLike.congr_fun eP v).symm))).trans ?_)
  refine (DFunLike.congr_fun (congrArg SectorHom.toCLM
    (op.whiskerAssociator G H E).hom_inv_id) _).trans ?_
  exact (DFunLike.congr_fun (switchFirst_slice hb (hM₁ p) hP' (hQ p)) v).symm

/-- **The second half of a switch, whiskered on the left.** -/
theorem switchSecond_whiskerLeft
    (hW : IsTripleAssociator (op.leftFusion G H) c' c (op.leftFusion G Y) W)
    {cGD : op.VacuumPresentation G D} {cDE : op.VacuumPresentation D E'}
    {c₁ : op.VacuumPresentation (op.comp G D) E'} {c₂ : op.VacuumPresentation G (op.comp D E')}
    (hc : IsAssociativeTriple cGD cDE c₁ c₂)
    {k : (op.whiskerLeft G Y).sector.space →L[ℂ]
      (op.whiskerLeft G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E'))).sector.space}
    (hk : IsPairMap (op.leftFusion G Y)
      (op.leftFusion G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')))
      (ContinuousLinearMap.id ℂ _) (SectorHom.toCLM (switchSecond c cDE).hom) k)
    {l : (op.vertical (op.whiskerLeft G (op.whiskerLeft D K))
        (op.whiskerLeft G (op.whiskerRight H E'))).sector.space →L[ℂ]
      (op.vertical (op.whiskerLeft (op.comp G D) K)
        (op.whiskerRight (op.whiskerLeft G H) E')).sector.space}
    (hl : op.IsVerticalValue (whiskerCompositeLeft cGD K).inv (op.whiskerAssociator G H E').inv
      l) (v) :
    l (SectorHom.toCLM
        (dewhiskerLeft (op.whiskerLeft D K) (op.whiskerRight H E') c₂).hom (k (W v))) =
      SectorHom.toCLM (switchSecond c' c₁).hom v := by
  obtain ⟨p₁, q₁, hAK⟩ := (exists_whiskerCompositeLeft cGD K).choose_spec
  obtain ⟨p₁', q₁', hAH⟩ := (op.exists_whiskerAssociator G H E').choose_spec
  have q₁i : SectorObj.lowerFunctor.map (whiskerCompositeLeft cGD K).inv =
      (op.compAssociator G D E').inv :=
    congrArg Iso.inv (Iso.ext q₁ : SectorObj.lowerFunctor.mapIso (whiskerCompositeLeft cGD K) =
      op.compAssociator G D E')
  have p₁i : SectorObj.upperFunctor.map (op.whiskerAssociator G H E').inv =
      (op.compAssociator G D E').inv :=
    congrArg Iso.inv (Iso.ext p₁' : SectorObj.upperFunctor.mapIso (op.whiskerAssociator G H E') =
      op.compAssociator G D E')
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_bothEnds H.sector (op.isVacuum_vacuum D)
    B.isConformal C.isConformal D.isDefect
  have haw : ∀ i z, T i ∘L H.sector.white _ isWhite_gluingWhite z =
      (op.vacuum D).sector.white _ isWhite_gluingWhite z ∘L T i := fun i z =>
    comp_white_of_upper _ (hTu i).2 isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) z
  obtain ⟨MG, hMG, hMGres⟩ := exists_isPairMap_resolution (op.leftFusion G H) cGD
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun i => (hTu i).2.commutesSecond
  have hMGb : ∀ p, IsBlackEndMap (op.whiskerLeft G H).sector (op.vacuum (op.comp G D)).sector
      (MG p) := fun p => (hMG p).comp_toBlackEnd C.isConformal (op.comp G D).isDefect
    (commutesFirst_id _) (fun _ => rfl) (hTu p.2).2.comp_rightPart fun z =>
      comp_black_of_upper _ (hTu p.2).1 isBlack_gluingBlack le_rfl z
  obtain ⟨M₁, hM₁, hM₁res⟩ := exists_isPairMap_resolution
    (op.rightFusion (op.whiskerLeft G H) E') c₁
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun p => (hMGb p).commutesFirst)
    fun _ _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft (op.comp G D) K) (op.whiskerRight (op.whiskerLeft G H) E'))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM₁ p).comp_upper (hMGb p.1).commutesFirst
      (hMGb p.1).comp_leftPart fun _ => rfl
  refine (hQres (hM₁res (hMGres isResolution_one hT) isResolution_one)).ext fun p => ?_
  obtain ⟨hb, hw⟩ := hTu p.1.2
  obtain ⟨MD, hMD⟩ := exists_isPairMap (op.rightFusion H E') cDE hb.commutesFirst
    (b := ContinuousLinearMap.id ℂ (op.vacuum E').sector.space) fun _ => rfl
  have hMDw : IsWhiteEndMap (op.whiskerRight H E').sector (op.vacuum (op.comp D E')).sector MD :=
    hMD.comp_toWhiteEnd B.isConformal (op.comp D E').isDefect hb.commutesFirst hb.comp_leftPart
      (fun _ => rfl) (haw p.1.2)
  obtain ⟨M, hM⟩ := exists_isPairMap (op.leftFusion G (op.whiskerRight H E')) c₂
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl) hMDw.commutesSecond
  obtain ⟨PD, hPD⟩ := exists_isPairMap c (op.leftFusion D K) hb.commutesFirst
    (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  obtain ⟨PP, hPP⟩ := exists_isPairMap (op.leftFusion G Y)
    (op.leftFusion G (op.whiskerLeft D K))
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl)
    (hPD.commutesSecond B.isConformal (op.comp D E).isDefect hb.commutesFirst hb.comp_leftPart
      (fun _ => rfl) (haw p.1.2))
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.leftFusion (op.comp G D) K)
    (hMGb p.1).commutesFirst (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  obtain ⟨VD, hVD⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
    (op.isBimoduleUnitary_vacuumIso _) hMDw.comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.leftFusion G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')))
    (op.leftFusion G (op.whiskerLeft D K))
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl) fun n =>
    hVD.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toWhiteEnd_standard hMDw (B.net.map toGluingWhite n)
  obtain ⟨Q', hQ'⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft G (op.whiskerLeft D K)) (op.whiskerLeft G (op.whiskerRight H E')))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM.comp_upper (commutesFirst_id _) (fun _ => rfl) hMDw.comp_rightPart)
  -- the squares
  have eM : M₁ p ∘L SectorHom.toCLM (op.whiskerAssociator G H E').inv =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator G D E').inv) ∘L M :=
    comp_inv_of_comp_hom (op.whiskerAssociator G H E')
      (op.vacuumFunctor.mapIso (op.compAssociator G D E'))
      (hAH.natural_pairMap hc (commutesFirst_id _) hb.commutesFirst (hMGb p.1).commutesFirst
        (hMG p.1) hMD (hM₁ p) hM).symm
  have eP : SectorHom.toCLM (whiskerCompositeLeft cGD K).hom ∘L P' = PP ∘L W :=
    hW.natural_pairMap hAK (commutesFirst_id _) hb.commutesFirst (hMGb p.1).commutesFirst
      (hMG p.1) hPD hP' hPP
  have eQ : Q p ∘L l = SectorHom.toCLM (whiskerCompositeLeft cGD K).inv ∘L Q' :=
    hl.comp_slice p₁i eM hQ' (hQ p)
  have ek : P₂ ∘L k = PP := by
    have h := hP₂.comp (commutesFirst_id _) hk
    rw [switchSecond_slice hb hMD hPD hVD] at h
    exact h.unique (commutesFirst_id _) hPP
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _ ((DFunLike.congr_fun
    (dewhiskerLeft_slice hMDw hVD hM hP₂ hQ') _).trans ((DFunLike.congr_fun ek (W v)).trans
      (DFunLike.congr_fun eP v).symm))).trans ?_)
  refine (DFunLike.congr_fun (congrArg SectorHom.toCLM
    (whiskerCompositeLeft cGD K).hom_inv_id) _).trans ?_
  exact (DFunLike.congr_fun (switchSecond_slice (hMGb p.1) (hM₁ p) hP' (hQ p)) v).symm

end

/-- **The switch commutes with whiskers on the left.** -/
theorem switchIso_whiskerLeft {G : Defect A B} {D D' : Defect B C} {E E' : Defect C N}
    {H : DefectSector D D'} {K : DefectSector E E'} {cGD : op.VacuumPresentation G D'}
    {cDE : op.VacuumPresentation D' E} {c₁ : op.VacuumPresentation (op.comp G D') E}
    {c₂ : op.VacuumPresentation G (op.comp D' E)} (hc : IsAssociativeTriple cGD cDE c₁ c₂)
    {cGD' : op.VacuumPresentation G D} {cDE' : op.VacuumPresentation D E'}
    {c₁' : op.VacuumPresentation (op.comp G D) E'} {c₂' : op.VacuumPresentation G (op.comp D E')}
    (hc' : IsAssociativeTriple cGD' cDE' c₁' c₂')
    {k : (⟨A, N, _, _, op.whiskerLeft G (op.vertical (op.whiskerRight H E)
        (op.whiskerLeft D' K))⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.whiskerLeft G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E'))⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp G (op.comp D E)⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp G (op.comp D' E')⟩ : DefectObj))
    (hk : IsHorizontalValue
      (op.leftFusion G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)))
      (op.leftFusion G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')))
      (SectorHom.id ⟨A, B, G, G, op.vacuum G⟩) (switchIso H K cDE cDE').hom (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, op.vertical (op.whiskerLeft G (op.whiskerRight H E))
        (op.whiskerLeft G (op.whiskerLeft D' K))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerLeft G H) E)
        (op.whiskerLeft (op.comp G D') K)⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator G D E).inv)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator G D' E').inv)
    (hl : op.IsVerticalValue (op.whiskerAssociator G H E).inv (whiskerCompositeLeft cGD K).inv
      (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, op.vertical (op.whiskerLeft G (op.whiskerLeft D K))
        (op.whiskerLeft G (op.whiskerRight H E'))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerLeft (op.comp G D) K)
        (op.whiskerRight (op.whiskerLeft G H) E')⟩}
    (hlu' : SectorObj.upperFunctor.map l' = (op.compAssociator G D E).inv)
    (hll' : SectorObj.lowerFunctor.map l' = (op.compAssociator G D' E').inv)
    (hl' : op.IsVerticalValue (whiskerCompositeLeft cGD' K).inv
      (op.whiskerAssociator G H E').inv (SectorHom.toCLM l')) :
    k ≫ (dewhiskerLeft (op.whiskerLeft D K) (op.whiskerRight H E') c₂').hom ≫ l' =
      (dewhiskerLeft (op.whiskerRight H E) (op.whiskerLeft D' K) c₂).hom ≫ l ≫
        (switchIso (op.whiskerLeft G H) K c₁ c₁').hom := by
  obtain ⟨e₁, e₂⟩ := dewhiskerLeft_boundary (op.whiskerLeft D K) (op.whiskerRight H E') c₂'
  obtain ⟨f₁, f₂⟩ := dewhiskerLeft_boundary (op.whiskerRight H E) (op.whiskerLeft D' K) c₂
  obtain ⟨s₁, s₂⟩ := switchIso_boundary (op.whiskerLeft G H) K c₁ c₁'
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hku, e₁, hlu',
      f₁, hlu, s₁]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, e₂, hll',
      f₂, hll, s₂]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  -- the fusions that both orders compute
  let hY := exists_horizontalFusion_over (op.middle C) (op.fusion D E) (op.fusion D' E') H K
  let c := hY.choose_spec.some
  let hY' := exists_horizontalFusion_over (op.middle C) (op.fusion (op.comp G D) E)
    (op.fusion (op.comp G D') E') (op.whiskerLeft G H) K
  let c' := hY'.choose_spec.some
  obtain ⟨w, -, -, hw⟩ := exists_tripleAssociatorIso (op.leftFusion G H) c' c
    (op.leftFusion G hY.choose) (op.exists_compAssociator G D E).choose_spec
    (op.exists_compAssociator G D' E').choose_spec
  let s := switchFirst c cDE
  obtain ⟨u₁, u₂⟩ := switchFirst_boundary c cDE
  obtain ⟨k₁, hk₁⟩ := exists_isPairMap (op.leftFusion G hY.choose)
    (op.leftFusion G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)))
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl)
    (b := SectorHom.toCLM s.hom) fun n => by
      rw [SectorHom.comm_second s.hom n, show SectorHom.src s.hom = NetIso.id B.net from
        congrArg DefectHom.src u₁]
      rfl
  obtain ⟨j₁, hj₁⟩ := exists_isPairMap
    (op.leftFusion G (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)))
    (op.leftFusion G hY.choose)
    (a := ContinuousLinearMap.id ℂ (op.vacuum G).sector.space) (fun _ => rfl)
    (b := SectorHom.toCLM s.inv) fun n => by
      rw [SectorHom.comm_second s.inv n, show SectorHom.src s.inv = NetIso.id B.net from
        congrArg DefectHom.src (map_inv_boundary _ u₁ u₂).1]
      rfl
  have hkj : k₁ ∘L j₁ = ContinuousLinearMap.id ℂ _ := by
    have h := hk₁.comp (commutesFirst_id _) hj₁
    rw [show SectorHom.toCLM s.hom ∘L SectorHom.toCLM s.inv = ContinuousLinearMap.id ℂ _ from
      congrArg SectorHom.toCLM s.inv_hom_id] at h
    exact h.unique (commutesFirst_id _) (isPairMap_id _)
  have hk₂ : IsPairMap (op.leftFusion G hY.choose)
      (op.leftFusion G (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')))
      (ContinuousLinearMap.id ℂ _) (SectorHom.toCLM (switchSecond c cDE').hom)
      (SectorHom.toCLM k ∘L k₁) := by
    have h := (hk.isPairMap (congrArg DefectHom.src
      (switchIso_boundary H K cDE cDE').1 :)).comp (commutesFirst_id _) hk₁
    rw [show SectorHom.toCLM (switchIso H K cDE cDE').hom ∘L SectorHom.toCLM s.hom =
      SectorHom.toCLM (switchSecond c cDE').hom from
        ContinuousLinearMap.ext (switchIso_comp H K cDE cDE')] at h
    exact h
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, k₁ (SectorHom.toCLM w.hom u) = v := ⟨SectorHom.toCLM w.inv (j₁ v),
    (congrArg k₁ (DFunLike.congr_fun (congrArg SectorHom.toCLM w.inv_hom_id) (j₁ v))).trans
      (DFunLike.congr_fun hkj v)⟩
  refine (switchSecond_whiskerLeft hw hc' hk₂ hl' u).trans ?_
  refine (switchIso_comp (op.whiskerLeft G H) K c₁ c₁' u).symm.trans ?_
  exact congrArg (SectorHom.toCLM (switchIso (op.whiskerLeft G H) K c₁ c₁').hom)
    (switchFirst_whiskerLeft hw hc hk₁ hl u).symm

end Operations

end FieldTheoryResults.ConformalNets

end
