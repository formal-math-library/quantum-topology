/-
The switch and whiskers on the right.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerDewhisker

/-!
# The switch whiskered on the right

When the presentations of fused vacuum sectors are associative, a switch whiskered on the right
and dewhiskered is, up to the associators, the switch with a whiskered second sector. Each half of
a switch is compared by itself, on the horizontal fusion that both orders of whiskers compute.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchFirst_whiskerRight`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_whiskerRight`: the two halves.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_whiskerRight`: the switch.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C N : FiniteNet}

section

variable {D D' : Defect A B} {E E' : Defect B C}

/-- The switch lies over the identities. -/
theorem switchIso_boundary (H : DefectSector D D') (K : DefectSector E E')
    (c₀ : op.VacuumPresentation D' E) (c₁ : op.VacuumPresentation D E') :
    SectorObj.upperFunctor.map (switchIso H K c₀ c₁).hom = 𝟙 _ ∧
      SectorObj.lowerFunctor.map (switchIso H K c₀ c₁).hom = 𝟙 _ := by
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
    H K).choose_spec.some
  obtain ⟨u, l⟩ := map_inv_boundary _ (switchFirst_boundary c c₀).1 (switchFirst_boundary c c₀).2
  obtain ⟨u', l'⟩ := switchSecond_boundary c c₁
  rw [switchIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.map_comp, u, l, u', l']
  exact ⟨Category.id_comp _, Category.id_comp _⟩

/-- The first half of the switch followed by the switch is the second half. -/
theorem switchIso_comp (H : DefectSector D D') (K : DefectSector E E')
    (c₀ : op.VacuumPresentation D' E) (c₁ : op.VacuumPresentation D E') (v) :
    let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
      H K).choose_spec.some
    SectorHom.toCLM (switchIso H K c₀ c₁).hom (SectorHom.toCLM (switchFirst c c₀).hom v) =
      SectorHom.toCLM (switchSecond c c₁).hom v := by
  intro c
  exact DFunLike.congr_fun
    (congrArg SectorHom.toCLM (Iso.hom_inv_id_assoc (switchFirst c c₀) (switchSecond c c₁).hom)) v

end

section

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}
  {F : Defect C N} {Y : DefectSector (op.comp D E) (op.comp D' E')}
  {Y' : DefectSector (op.comp D (op.comp E F)) (op.comp D' (op.comp E' F))}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
    Y.sector}
  {c' : HorizontalFusion (op.middle B) (op.fusion D (op.comp E F)) (op.fusion D' (op.comp E' F))
    H.sector (op.whiskerRight K F).sector Y'.sector}
  {W : (op.whiskerRight Y F).sector.space →L[ℂ] Y'.sector.space}

/-- **The first half of a switch, whiskered on the right.** -/
theorem switchFirst_whiskerRight
    (hW : IsTripleAssociator c (op.rightFusion Y F) (op.rightFusion K F) c' W)
    {cDE : op.VacuumPresentation D' E} {cEF : op.VacuumPresentation E F}
    {c₁ : op.VacuumPresentation (op.comp D' E) F} {c₂ : op.VacuumPresentation D' (op.comp E F)}
    (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (op.whiskerRight Y F).sector.space →L[ℂ]
      (op.whiskerRight (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F).sector.space}
    (hk : IsPairMap (op.rightFusion Y F)
      (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F)
      (SectorHom.toCLM (switchFirst c cDE).hom) (ContinuousLinearMap.id ℂ _) k)
    {l : (op.vertical (op.whiskerRight (op.whiskerRight H E) F)
        (op.whiskerRight (op.whiskerLeft D' K) F)).sector.space →L[ℂ]
      (op.vertical (op.whiskerRight H (op.comp E F))
        (op.whiskerLeft D' (op.whiskerRight K F))).sector.space}
    (hl : op.IsVerticalValue (whiskerCompositeRight H cEF).hom (op.whiskerAssociator D' K F).hom
      l) (v) :
    l (SectorHom.toCLM
        (dewhiskerRight (op.whiskerRight H E) (op.whiskerLeft D' K) c₁).hom (k v)) =
      SectorHom.toCLM (switchFirst c' c₂).hom (W v) := by
  obtain ⟨p₁, q₁, hAH⟩ := (exists_whiskerCompositeRight H cEF).choose_spec
  obtain ⟨p₁', q₁', hAK⟩ := (op.exists_whiskerAssociator D' K F).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_bothEnds K.sector (op.isVacuum_vacuum E)
    B.isConformal C.isConformal E.isDefect
  have ha : ∀ i, CommutesFirst K.sector (op.vacuum E).sector (T i) := fun i =>
    (hTu i).1.commutesFirst
  obtain ⟨MF, hMF, hMFres⟩ := exists_isPairMap_resolution (op.rightFusion K F) cEF
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) ha fun _ _ => rfl
  have hMFw : ∀ p, IsWhiteEndMap (op.whiskerRight K F).sector (op.vacuum (op.comp E F)).sector
      (MF p) := fun p => (hMF p).comp_toWhiteEnd B.isConformal (op.comp E F).isDefect (ha p.1)
    (hTu p.1).1.comp_leftPart (fun _ => rfl) fun z =>
      comp_white_of_upper _ (hTu p.1).2 isWhite_gluingWhite
        (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) z
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.leftFusion D' (op.whiskerRight K F)) c₂
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun p => (hMFw p).commutesSecond
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerRight H (op.comp E F)) (op.whiskerLeft D' (op.whiskerRight K F)))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM p).comp_upper (commutesFirst_id _)
      (fun _ => rfl) (hMFw p.2).comp_rightPart
  refine (hQres (hMres isResolution_one (hMFres hT isResolution_one))).ext fun p => ?_
  obtain ⟨hb, hw⟩ := hTu p.2.1
  obtain ⟨MD, hMD⟩ := exists_isPairMap (op.leftFusion D' K) cDE
    (a := ContinuousLinearMap.id ℂ (op.vacuum D').sector.space) (fun _ => rfl) hw.commutesSecond
  have hbb : ∀ z, T p.2.1 ∘L K.sector.black _ isBlack_gluingBlack z =
      (op.vacuum E).sector.black _ isBlack_gluingBlack z ∘L T p.2.1 := fun z =>
    comp_black_of_upper _ hb isBlack_gluingBlack le_rfl z
  have hMDb : IsBlackEndMap (op.whiskerLeft D' K).sector (op.vacuum (op.comp D' E)).sector MD :=
    hMD.comp_toBlackEnd C.isConformal (op.comp D' E).isDefect (commutesFirst_id _)
      (fun _ => rfl) hw.comp_rightPart hbb
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.rightFusion (op.whiskerLeft D' K) F) c₁
    hMDb.commutesFirst (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨PD, hPD⟩ := exists_isPairMap c (op.rightFusion H E)
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) hw.commutesSecond
  have hPDf := hPD.commutesFirst C.isConformal (op.comp D E).isDefect (commutesFirst_id _)
    (fun _ => rfl) hw.comp_rightPart hbb
  obtain ⟨Pa, hPa⟩ := exists_isPairMap (op.rightFusion Y F)
    (op.rightFusion (op.whiskerRight H E) F) hPDf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.rightFusion H (op.comp E F))
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) (hMFw p.2).commutesSecond
  obtain ⟨VD, hVD⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
    (op.isBimoduleUnitary_vacuumIso _) hMDb.comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F)
    (op.rightFusion (op.whiskerRight H E) F) (a := VD) (fun y =>
      hVD.comp_blackEnd C.isConformal (op.isBimoduleUnitary_vacuumIso _)
        isUpper_toBlackEnd_standard hMDb (C.net.map toGluingBlack y))
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨Q₂, hQ₂⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerRight H E) F) (op.whiskerRight (op.whiskerLeft D' K) F))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper hMDb.commutesFirst hMDb.comp_leftPart fun _ => rfl)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (op.whiskerAssociator D' K F).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D' E F).hom) ∘L M₁ :=
    (hAK.natural_pairMap hc (commutesFirst_id _) (ha p.2.1) hMDb.commutesFirst hMD (hMF p.2)
      hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (whiskerCompositeRight H cEF).hom ∘L Pa = P' ∘L W :=
    hW.natural_pairMap hAH (commutesFirst_id _) (ha p.2.1) hPDf hPD (hMF p.2) hPa hP'
  have eQ : Q p ∘L l = SectorHom.toCLM (whiskerCompositeRight H cEF).hom ∘L Q₂ :=
    hl.comp_slice p₁' eM hQ₂ (hQ p)
  have ek : P₂ ∘L k = Pa := by
    have h := hP₂.comp (SectorHom.commutesFirst (switchFirst c cDE).hom
      (congrArg DefectHom.tgt (switchFirst_boundary c cDE).1 :)) hk
    rw [switchFirst_slice hw hMD hPD hVD] at h
    exact h.unique hPDf hPa
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _ ((DFunLike.congr_fun
    (dewhiskerRight_slice hMDb hVD hM₁ hP₂ hQ₂) _).trans (DFunLike.congr_fun ek v))).trans ?_)
  exact (DFunLike.congr_fun eP v).trans
    (DFunLike.congr_fun (switchFirst_slice (hMFw p.2) (hM p) hP' (hQ p)) (W v)).symm

/-- **The second half of a switch, whiskered on the right.** -/
theorem switchSecond_whiskerRight
    (hW : IsTripleAssociator c (op.rightFusion Y F) (op.rightFusion K F) c' W)
    {cDE : op.VacuumPresentation D E'} {cEF : op.VacuumPresentation E' F}
    {c₁ : op.VacuumPresentation (op.comp D E') F} {c₂ : op.VacuumPresentation D (op.comp E' F)}
    (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (op.whiskerRight Y F).sector.space →L[ℂ]
      (op.whiskerRight (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F).sector.space}
    (hk : IsPairMap (op.rightFusion Y F)
      (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F)
      (SectorHom.toCLM (switchSecond c cDE).hom) (ContinuousLinearMap.id ℂ _) k)
    {l : (op.vertical (op.whiskerRight (op.whiskerLeft D K) F)
        (op.whiskerRight (op.whiskerRight H E') F)).sector.space →L[ℂ]
      (op.vertical (op.whiskerLeft D (op.whiskerRight K F))
        (op.whiskerRight H (op.comp E' F))).sector.space}
    (hl : op.IsVerticalValue (op.whiskerAssociator D K F).hom (whiskerCompositeRight H cEF).hom
      l) (v) :
    l (SectorHom.toCLM
        (dewhiskerRight (op.whiskerLeft D K) (op.whiskerRight H E') c₁).hom (k v)) =
      SectorHom.toCLM (switchSecond c' c₂).hom (W v) := by
  obtain ⟨p₁, q₁, hAK⟩ := (op.exists_whiskerAssociator D K F).choose_spec
  obtain ⟨p₁', q₁', hAH⟩ := (exists_whiskerCompositeRight H cEF).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H.sector (op.isVacuum_vacuum D)
    B.isConformal D.isDefect isUpper_toBlackEnd_standard
  have ha : ∀ i, CommutesFirst H.sector (op.vacuum D).sector (T i) := fun i =>
    IsBlackEndMap.commutesFirst (hTu i)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.rightFusion H (op.comp E' F)) c₂
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) ha fun _ _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft D (op.whiskerRight K F)) (op.whiskerRight H (op.comp E' F)))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM p).comp_upper (ha p.1)
      (IsBlackEndMap.comp_leftPart (hTu p.1)) fun _ => rfl
  refine (hQres (hMres hT isResolution_one)).ext fun p => ?_
  have hl' := IsBlackEndMap.comp_leftPart (hTu p.1)
  obtain ⟨MD, hMD⟩ := exists_isPairMap (op.rightFusion H E') cDE (ha p.1)
    (b := ContinuousLinearMap.id ℂ (op.vacuum E').sector.space) fun _ => rfl
  have hMDb : IsBlackEndMap (op.whiskerRight H E').sector (op.vacuum (op.comp D E')).sector MD :=
    hMD.comp_toBlackEnd C.isConformal (op.comp D E').isDefect (ha p.1) hl' (fun _ => rfl)
      fun _ => rfl
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight H E') F) c₁
    hMDb.commutesFirst (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨PD, hPD⟩ := exists_isPairMap c (op.leftFusion D K) (ha p.1)
    (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  have hPDf := hPD.commutesFirst C.isConformal (op.comp D E).isDefect (ha p.1) hl'
    (fun _ => rfl) fun _ => rfl
  obtain ⟨Pa, hPa⟩ := exists_isPairMap (op.rightFusion Y F)
    (op.rightFusion (op.whiskerLeft D K) F) hPDf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.leftFusion D (op.whiskerRight K F)) (ha p.1)
    (b := ContinuousLinearMap.id ℂ (op.whiskerRight K F).sector.space) fun _ => rfl
  obtain ⟨VD, hVD⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
    (op.isBimoduleUnitary_vacuumIso _) hMDb.comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F)
    (op.rightFusion (op.whiskerLeft D K) F) (a := VD) (fun y =>
      hVD.comp_blackEnd C.isConformal (op.isBimoduleUnitary_vacuumIso _)
        isUpper_toBlackEnd_standard hMDb (C.net.map toGluingBlack y))
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨Q₂, hQ₂⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerLeft D K) F) (op.whiskerRight (op.whiskerRight H E') F))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper hMDb.commutesFirst hMDb.comp_leftPart fun _ => rfl)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (whiskerCompositeRight H cEF).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D E' F).hom) ∘L M₁ :=
    (hAH.natural_pairMap hc (ha p.1) (commutesFirst_id _) hMDb.commutesFirst hMD
      (isPairMap_id cEF) hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (op.whiskerAssociator D K F).hom ∘L Pa = P' ∘L W :=
    hW.natural_pairMap hAK (ha p.1) (commutesFirst_id _) hPDf hPD
      (isPairMap_id (op.rightFusion K F)) hPa hP'
  have eQ : Q p ∘L l = SectorHom.toCLM (op.whiskerAssociator D K F).hom ∘L Q₂ :=
    hl.comp_slice p₁' eM hQ₂ (hQ p)
  have ek : P₂ ∘L k = Pa := by
    have h := hP₂.comp (SectorHom.commutesFirst (switchSecond c cDE).hom
      (congrArg DefectHom.tgt (switchSecond_boundary c cDE).1 :)) hk
    rw [switchSecond_slice (hTu p.1) hMD hPD hVD] at h
    exact h.unique hPDf hPa
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _ ((DFunLike.congr_fun
    (dewhiskerRight_slice hMDb hVD hM₁ hP₂ hQ₂) _).trans (DFunLike.congr_fun ek v))).trans ?_)
  exact (DFunLike.congr_fun eP v).trans
    (DFunLike.congr_fun (switchSecond_slice (hTu p.1) (hM p) hP' (hQ p)) (W v)).symm

end

/-- **The switch commutes with whiskers on the right.** -/
theorem switchIso_whiskerRight {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'}
    {K : DefectSector E E'} {F : Defect C N} {cDE : op.VacuumPresentation D' E}
    {cEF : op.VacuumPresentation E F} {c₁ : op.VacuumPresentation (op.comp D' E) F}
    {c₂ : op.VacuumPresentation D' (op.comp E F)} (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {cDE' : op.VacuumPresentation D E'} {cEF' : op.VacuumPresentation E' F}
    {c₁' : op.VacuumPresentation (op.comp D E') F} {c₂' : op.VacuumPresentation D (op.comp E' F)}
    (hc' : IsAssociativeTriple cDE' cEF' c₁' c₂')
    {k : (⟨A, N, _, _, op.whiskerRight (op.vertical (op.whiskerRight H E)
        (op.whiskerLeft D' K)) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.whiskerRight (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D' E') F⟩ : DefectObj))
    (hk : IsHorizontalValue
      (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F)
      (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F)
      (switchIso H K cDE cDE').hom (SectorHom.id ⟨C, N, F, F, op.vacuum F⟩) (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerRight H E) F)
        (op.whiskerRight (op.whiskerLeft D' K) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerRight H (op.comp E F))
        (op.whiskerLeft D' (op.whiskerRight K F))⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator D E F).hom)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator D' E' F).hom)
    (hl : op.IsVerticalValue (whiskerCompositeRight H cEF).hom (op.whiskerAssociator D' K F).hom
      (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerLeft D K) F)
        (op.whiskerRight (op.whiskerRight H E') F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerLeft D (op.whiskerRight K F))
        (op.whiskerRight H (op.comp E' F))⟩}
    (hlu' : SectorObj.upperFunctor.map l' = (op.compAssociator D E F).hom)
    (hll' : SectorObj.lowerFunctor.map l' = (op.compAssociator D' E' F).hom)
    (hl' : op.IsVerticalValue (op.whiskerAssociator D K F).hom (whiskerCompositeRight H cEF').hom
      (SectorHom.toCLM l')) :
    k ≫ (dewhiskerRight (op.whiskerLeft D K) (op.whiskerRight H E') c₁').hom ≫ l' =
      (dewhiskerRight (op.whiskerRight H E) (op.whiskerLeft D' K) c₁).hom ≫ l ≫
        (switchIso H (op.whiskerRight K F) c₂ c₂').hom := by
  obtain ⟨e₁, e₂⟩ := dewhiskerRight_boundary (op.whiskerLeft D K) (op.whiskerRight H E') c₁'
  obtain ⟨f₁, f₂⟩ := dewhiskerRight_boundary (op.whiskerRight H E) (op.whiskerLeft D' K) c₁
  obtain ⟨s₁, s₂⟩ := switchIso_boundary H (op.whiskerRight K F) c₂ c₂'
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hku, e₁, hlu',
      f₁, hlu, s₁]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, e₂, hll',
      f₂, hll, s₂]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  -- the fusion that both orders compute
  let hY := exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E') H K
  let c := hY.choose_spec.some
  let hY' := exists_horizontalFusion_over (op.middle B) (op.fusion D (op.comp E F))
    (op.fusion D' (op.comp E' F)) H (op.whiskerRight K F)
  let c' := hY'.choose_spec.some
  obtain ⟨w, -, -, hw⟩ := exists_tripleAssociatorIso c (op.rightFusion hY.choose F)
    (op.rightFusion K F) c' (op.exists_compAssociator D E F).choose_spec
    (op.exists_compAssociator D' E' F).choose_spec
  let s := (switchFirst c cDE).hom
  obtain ⟨u₁, u₂⟩ := switchFirst_boundary c cDE
  obtain ⟨i₁, i₂⟩ := map_inv_boundary _ u₁ u₂
  have hs : (SectorHom.tgt s) = NetIso.id C.net := congrArg DefectHom.tgt u₁
  have hs' : (SectorHom.tgt (switchFirst c cDE).inv) = NetIso.id C.net := congrArg DefectHom.tgt i₁
  obtain ⟨k₁, hk₁⟩ := exists_isPairMap (op.rightFusion hY.choose F)
    (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F)
    (SectorHom.commutesFirst s hs)
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨j₁, hj₁⟩ := exists_isPairMap
    (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)) F)
    (op.rightFusion hY.choose F) (SectorHom.commutesFirst (switchFirst c cDE).inv hs')
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  have hkj : k₁ ∘L j₁ = ContinuousLinearMap.id ℂ _ := by
    have h := hk₁.comp (SectorHom.commutesFirst (switchFirst c cDE).inv hs') hj₁
    rw [show SectorHom.toCLM s ∘L SectorHom.toCLM (switchFirst c cDE).inv =
      ContinuousLinearMap.id ℂ _ from congrArg SectorHom.toCLM (switchFirst c cDE).inv_hom_id] at h
    exact h.unique (commutesFirst_id _) (isPairMap_id _)
  have hk₂ : IsPairMap (op.rightFusion hY.choose F)
      (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')) F)
      (SectorHom.toCLM (switchSecond c cDE').hom) (ContinuousLinearMap.id ℂ _)
      (SectorHom.toCLM k ∘L k₁) := by
    have h := (hk.isPairMap rfl).comp (SectorHom.commutesFirst s hs) hk₁
    rw [show SectorHom.toCLM (switchIso H K cDE cDE').hom ∘L SectorHom.toCLM s =
      SectorHom.toCLM (switchSecond c cDE').hom from
        ContinuousLinearMap.ext (switchIso_comp H K cDE cDE')] at h
    exact h
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, k₁ u = v := ⟨j₁ v, DFunLike.congr_fun hkj v⟩
  refine (switchSecond_whiskerRight hw hc' hk₂ hl' u).trans ?_
  refine (switchIso_comp H (op.whiskerRight K F) c₂ c₂' (SectorHom.toCLM w.hom u)).symm.trans ?_
  exact congrArg (SectorHom.toCLM (switchIso H (op.whiskerRight K F) c₂ c₂').hom)
    (switchFirst_whiskerRight hw hc hk₁ hl u).symm

end Operations

end FieldTheoryResults.ConformalNets

end
