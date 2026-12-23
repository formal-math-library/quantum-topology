/-
The switch and whiskers in the middle.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchWhiskerRight

/-!
# The switch and a whisker in the middle

When the presentations of fused vacuum sectors are associative, a switch of a sector whiskered on
the right with a second sector is, up to the associators, the switch of the first sector with the
second whiskered on the left.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchFirst_whiskerMiddle`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_whiskerMiddle`: the two halves.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_whiskerMiddle`: the switch.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C N : FiniteNet}

section

variable {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C} {G G' : Defect C N}
  {K : DefectSector G G'} {Y : DefectSector (op.comp (op.comp D E) G) (op.comp (op.comp D' E) G')}
  {Y' : DefectSector (op.comp D (op.comp E G)) (op.comp D' (op.comp E G'))}
  {c : HorizontalFusion (op.middle C) (op.fusion (op.comp D E) G) (op.fusion (op.comp D' E) G')
    (op.whiskerRight H E).sector K.sector Y.sector}
  {c' : HorizontalFusion (op.middle B) (op.fusion D (op.comp E G)) (op.fusion D' (op.comp E G'))
    H.sector (op.whiskerLeft E K).sector Y'.sector}
  {W : Y.sector.space →L[ℂ] Y'.sector.space}

/-- **The first half of a switch, with a whisker in the middle.** -/
theorem switchFirst_whiskerMiddle
    (hW : IsTripleAssociator (op.rightFusion H E) c (op.leftFusion E K) c' W)
    {cDE : op.VacuumPresentation D' E} {cEG : op.VacuumPresentation E G}
    {c₁ : op.VacuumPresentation (op.comp D' E) G} {c₂ : op.VacuumPresentation D' (op.comp E G)}
    (hc : IsAssociativeTriple cDE cEG c₁ c₂)
    {l : (op.vertical (op.whiskerRight (op.whiskerRight H E) G)
        (op.whiskerLeft (op.comp D' E) K)).sector.space →L[ℂ]
      (op.vertical (op.whiskerRight H (op.comp E G))
        (op.whiskerLeft D' (op.whiskerLeft E K))).sector.space}
    (hl : op.IsVerticalValue (whiskerCompositeRight H cEG).hom (whiskerCompositeLeft cDE K).hom
      l) (v) :
    l (SectorHom.toCLM (switchFirst c c₁).hom v) =
      SectorHom.toCLM (switchFirst c' c₂).hom (W v) := by
  obtain ⟨p₁, q₁, hAH⟩ := (exists_whiskerCompositeRight H cEG).choose_spec
  obtain ⟨p₁', q₁', hAK⟩ := (exists_whiskerCompositeLeft cDE K).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K.sector (op.isVacuum_vacuum G)
    C.isConformal G.isDefect isUpper_toWhiteEnd_standard
  obtain ⟨ME, hME, hMEres⟩ := exists_isPairMap_resolution (op.leftFusion E K) cEG
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun i => IsWhiteEndMap.commutesSecond (hTu i)
  have hMEw : ∀ p, IsWhiteEndMap (op.whiskerLeft E K).sector (op.vacuum (op.comp E G)).sector
      (ME p) := fun p => (hME p).comp_toWhiteEnd B.isConformal (op.comp E G).isDefect
    (commutesFirst_id _) (fun _ => rfl) (IsWhiteEndMap.comp_rightPart (hTu p.2)) fun _ => rfl
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.leftFusion D' (op.whiskerLeft E K)) c₂
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun p => (hMEw p).commutesSecond
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerRight H (op.comp E G)) (op.whiskerLeft D' (op.whiskerLeft E K)))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM p).comp_upper (commutesFirst_id _)
      (fun _ => rfl) (hMEw p.2).comp_rightPart
  refine (hQres (hMres isResolution_one (hMEres isResolution_one hT))).ext fun p => ?_
  have hb : IsWhiteEndMap K.sector (op.vacuum G).sector (T p.2.2) := hTu p.2.2
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.leftFusion (op.comp D' E) K) c₁
    (a := ContinuousLinearMap.id ℂ (op.vacuum (op.comp D' E)).sector.space) (fun _ => rfl)
    hb.commutesSecond
  obtain ⟨P, hP⟩ := exists_isPairMap c (op.rightFusion (op.whiskerRight H E) G)
    (a := ContinuousLinearMap.id ℂ (op.whiskerRight H E).sector.space) (fun _ => rfl)
    hb.commutesSecond
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.rightFusion H (op.comp E G))
    (a := ContinuousLinearMap.id ℂ H.sector.space) (fun _ => rfl) (hMEw p.2).commutesSecond
  obtain ⟨Q₁, hQ₁⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerRight H E) G) (op.whiskerLeft (op.comp D' E) K))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper (commutesFirst_id _) (fun _ => rfl) hb.comp_rightPart)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (whiskerCompositeLeft cDE K).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D' E G).hom) ∘L M₁ :=
    (hAK.natural_pairMap hc (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id cDE) (hME p.2) hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (whiskerCompositeRight H cEG).hom ∘L P = P' ∘L W :=
    hW.natural_pairMap hAH (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id (op.rightFusion H E)) (hME p.2) hP hP'
  have eQ : Q p ∘L l = SectorHom.toCLM (whiskerCompositeRight H cEG).hom ∘L Q₁ :=
    hl.comp_slice p₁' eM hQ₁ (hQ p)
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _
    (DFunLike.congr_fun (switchFirst_slice hb hM₁ hP hQ₁) v)).trans ?_)
  exact (DFunLike.congr_fun eP v).trans
    (DFunLike.congr_fun (switchFirst_slice (hMEw p.2) (hM p) hP' (hQ p)) (W v)).symm

/-- **The second half of a switch, with a whisker in the middle.** -/
theorem switchSecond_whiskerMiddle
    (hW : IsTripleAssociator (op.rightFusion H E) c (op.leftFusion E K) c' W)
    {cDE : op.VacuumPresentation D E} {cEG : op.VacuumPresentation E G'}
    {c₁ : op.VacuumPresentation (op.comp D E) G'} {c₂ : op.VacuumPresentation D (op.comp E G')}
    (hc : IsAssociativeTriple cDE cEG c₁ c₂)
    {l : (op.vertical (op.whiskerLeft (op.comp D E) K)
        (op.whiskerRight (op.whiskerRight H E) G')).sector.space →L[ℂ]
      (op.vertical (op.whiskerLeft D (op.whiskerLeft E K))
        (op.whiskerRight H (op.comp E G'))).sector.space}
    (hl : op.IsVerticalValue (whiskerCompositeLeft cDE K).hom (whiskerCompositeRight H cEG).hom
      l) (v) :
    l (SectorHom.toCLM (switchSecond c c₁).hom v) =
      SectorHom.toCLM (switchSecond c' c₂).hom (W v) := by
  obtain ⟨p₁, q₁, hAK⟩ := (exists_whiskerCompositeLeft cDE K).choose_spec
  obtain ⟨p₁', q₁', hAH⟩ := (exists_whiskerCompositeRight H cEG).choose_spec
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H.sector (op.isVacuum_vacuum D)
    B.isConformal D.isDefect isUpper_toBlackEnd_standard
  have ha : ∀ i, CommutesFirst H.sector (op.vacuum D).sector (T i) := fun i =>
    IsBlackEndMap.commutesFirst (hTu i)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.rightFusion H (op.comp E G')) c₂
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) ha fun _ _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft D (op.whiskerLeft E K)) (op.whiskerRight H (op.comp E G')))
    (op.isBimoduleUnitary_vacuumIso _) fun p => (hM p).comp_upper (ha p.1)
      (IsBlackEndMap.comp_leftPart (hTu p.1)) fun _ => rfl
  refine (hQres (hMres hT isResolution_one)).ext fun p => ?_
  have hl' := IsBlackEndMap.comp_leftPart (hTu p.1)
  obtain ⟨ME, hME⟩ := exists_isPairMap (op.rightFusion H E) cDE (ha p.1)
    (b := ContinuousLinearMap.id ℂ (op.vacuum E).sector.space) fun _ => rfl
  have hMEb : IsBlackEndMap (op.whiskerRight H E).sector (op.vacuum (op.comp D E)).sector ME :=
    hME.comp_toBlackEnd C.isConformal (op.comp D E).isDefect (ha p.1) hl' (fun _ => rfl)
      fun _ => rfl
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight H E) G') c₁
    hMEb.commutesFirst (b := ContinuousLinearMap.id ℂ (op.vacuum G').sector.space) fun _ => rfl
  obtain ⟨P, hP⟩ := exists_isPairMap c (op.leftFusion (op.comp D E) K) hMEb.commutesFirst
    (b := ContinuousLinearMap.id ℂ K.sector.space) fun _ => rfl
  obtain ⟨P', hP'⟩ := exists_isPairMap c' (op.leftFusion D (op.whiskerLeft E K)) (ha p.1)
    (b := ContinuousLinearMap.id ℂ (op.whiskerLeft E K).sector.space) fun _ => rfl
  obtain ⟨Q₁, hQ₁⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerLeft (op.comp D E) K) (op.whiskerRight (op.whiskerRight H E) G'))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper hMEb.commutesFirst hMEb.comp_leftPart fun _ => rfl)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (whiskerCompositeRight H cEG).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D E G').hom) ∘L M₁ :=
    (hAH.natural_pairMap hc (ha p.1) (commutesFirst_id _) hMEb.commutesFirst hME
      (isPairMap_id cEG) hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (whiskerCompositeLeft cDE K).hom ∘L P = P' ∘L W :=
    hW.natural_pairMap hAK (ha p.1) (commutesFirst_id _) hMEb.commutesFirst hME
      (isPairMap_id (op.leftFusion E K)) hP hP'
  have eQ : Q p ∘L l = SectorHom.toCLM (whiskerCompositeLeft cDE K).hom ∘L Q₁ :=
    hl.comp_slice p₁' eM hQ₁ (hQ p)
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _
    (DFunLike.congr_fun (switchSecond_slice hMEb hM₁ hP hQ₁) v)).trans ?_)
  exact (DFunLike.congr_fun eP v).trans
    (DFunLike.congr_fun (switchSecond_slice (hTu p.1) (hM p) hP' (hQ p)) (W v)).symm

end

/-- **The switch commutes with whiskers in the middle.** -/
theorem switchIso_whiskerMiddle {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C}
    {G G' : Defect C N} {K : DefectSector G G'} {cDE : op.VacuumPresentation D' E}
    {cEG : op.VacuumPresentation E G} {c₁ : op.VacuumPresentation (op.comp D' E) G}
    {c₂ : op.VacuumPresentation D' (op.comp E G)} (hc : IsAssociativeTriple cDE cEG c₁ c₂)
    {cDE' : op.VacuumPresentation D E} {cEG' : op.VacuumPresentation E G'}
    {c₁' : op.VacuumPresentation (op.comp D E) G'} {c₂' : op.VacuumPresentation D (op.comp E G')}
    (hc' : IsAssociativeTriple cDE' cEG' c₁' c₂')
    {l : (⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerRight H E) G)
        (op.whiskerLeft (op.comp D' E) K)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerRight H (op.comp E G))
        (op.whiskerLeft D' (op.whiskerLeft E K))⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator D E G).hom)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator D' E G').hom)
    (hl : op.IsVerticalValue (whiskerCompositeRight H cEG).hom (whiskerCompositeLeft cDE K).hom
      (SectorHom.toCLM l))
    {l' : (⟨A, N, _, _, op.vertical (op.whiskerLeft (op.comp D E) K)
        (op.whiskerRight (op.whiskerRight H E) G')⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerLeft D (op.whiskerLeft E K))
        (op.whiskerRight H (op.comp E G'))⟩}
    (hlu' : SectorObj.upperFunctor.map l' = (op.compAssociator D E G).hom)
    (hll' : SectorObj.lowerFunctor.map l' = (op.compAssociator D' E G').hom)
    (hl' : op.IsVerticalValue (whiskerCompositeLeft cDE' K).hom
      (whiskerCompositeRight H cEG').hom (SectorHom.toCLM l')) :
    (switchIso (op.whiskerRight H E) K c₁ c₁').hom ≫ l' =
      l ≫ (switchIso H (op.whiskerLeft E K) c₂ c₂').hom := by
  obtain ⟨s₁, s₂⟩ := switchIso_boundary (op.whiskerRight H E) K c₁ c₁'
  obtain ⟨t₁, t₂⟩ := switchIso_boundary H (op.whiskerLeft E K) c₂ c₂'
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, s₁, hlu', hlu, t₁]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [Functor.map_comp, Functor.map_comp, s₂, hll', hll, t₂]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  -- the fusions that both orders compute
  let hY := exists_horizontalFusion_over (op.middle C) (op.fusion (op.comp D E) G)
    (op.fusion (op.comp D' E) G') (op.whiskerRight H E) K
  let c := hY.choose_spec.some
  let hY' := exists_horizontalFusion_over (op.middle B) (op.fusion D (op.comp E G))
    (op.fusion D' (op.comp E G')) H (op.whiskerLeft E K)
  let c' := hY'.choose_spec.some
  obtain ⟨w, -, -, hw⟩ := exists_tripleAssociatorIso (op.rightFusion H E) c (op.leftFusion E K) c'
    (op.exists_compAssociator D E G).choose_spec (op.exists_compAssociator D' E G').choose_spec
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, SectorHom.toCLM (switchFirst c c₁).hom u = v :=
    ⟨SectorHom.toCLM (switchFirst c c₁).inv v,
      DFunLike.congr_fun (congrArg SectorHom.toCLM (switchFirst c c₁).inv_hom_id) v⟩
  refine (congrArg (SectorHom.toCLM l') (switchIso_comp (op.whiskerRight H E) K c₁ c₁' u)).trans ?_
  refine (switchSecond_whiskerMiddle hw hc' hl' u).trans ?_
  refine (switchIso_comp H (op.whiskerLeft E K) c₂ c₂' (SectorHom.toCLM w.hom u)).symm.trans ?_
  exact congrArg (SectorHom.toCLM (switchIso H (op.whiskerLeft E K) c₂ c₂').hom)
    (switchFirst_whiskerMiddle hw hc hl u).symm

end Operations

end FieldTheoryResults.ConformalNets

end
