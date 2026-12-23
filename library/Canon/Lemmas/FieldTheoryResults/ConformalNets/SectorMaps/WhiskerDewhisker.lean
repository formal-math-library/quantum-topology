/-
Dewhiskers and associators of whiskers.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.PairEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices

/-!
# Dewhiskers commute with the associators of whiskers

When the presentations of fused vacuum sectors are associative, whiskering a vertical composite
twice and dewhiskering it step by step is, up to the associators, dewhiskering it once. Both
sides have the same slices: a slice by a fused map is pulled through the associators to the fused
map of a slice.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsVerticalValue.comp_slice`: slices and values of vertical
  composition.
* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_whiskerComposite`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_whiskerComposite`: two whiskers on one side.
* `FieldTheoryResults.ConformalNets.Operations.dewhisker_whiskerAssociator`: whiskers on both sides.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C N A' B' : FiniteNet}

/-- **A value of vertical composition carries slices to slices**, when its lower morphism carries
one map into the vacuum sector to the other. -/
theorem IsVerticalValue.comp_slice {D E G : Defect A B} {D' E' G' : Defect A' B'}
    {H : DefectSector D E} {K : DefectSector E G} {H' : DefectSector D' E'}
    {K' : DefectSector E' G'} {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩}
    {g : SectorHom ⟨A, B, E, G, K⟩ ⟨A', B', E', G', K'⟩}
    {ε : DefectHom ⟨A, B, E⟩ ⟨A', B', E'⟩} (hg : SectorObj.upperFunctor.map g = ε)
    {T : (op.vertical H K).sector.space →L[ℂ] (op.vertical H' K').sector.space}
    (hT : op.IsVerticalValue f g T)
    {M : K.sector.space →L[ℂ] (op.vacuum E).sector.space}
    {M' : K'.sector.space →L[ℂ] (op.vacuum E').sector.space}
    (hM : M' ∘L g.toCLM =
      SectorHom.toCLM (op.vacuumFunctor.map (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) ε) ∘L M)
    {Q : (op.vertical H K).sector.space →L[ℂ] H.sector.space}
    {Q' : (op.vertical H' K').sector.space →L[ℂ] H'.sector.space}
    (hQ : IsSlice (op.verticalFusion H K) (op.vacuumIso E) M Q)
    (hQ' : IsSlice (op.verticalFusion H' K') (op.vacuumIso E') M' Q') :
    Q' ∘L T = f.toCLM ∘L Q := by
  obtain ⟨W, hT⟩ := hT
  obtain ⟨W₀, hW₀, he⟩ :=
    (op.isVacuumMap_vacuumFunctor (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) ε).exists_isCanonicalUnitary
  rw [show g.upper.hom BiInterval.standard = ε.iso.hom BiInterval.standard from
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) hg] at hT
  obtain rfl := hW₀.unique (ε.iso.bijective _) hT.isCanonicalUnitary
  exact hQ.natural hQ' he (fun η => DFunLike.congr_fun hM η) hT

/-- **The right dewhiskers commute with the associators of right whiskers.** -/
theorem dewhiskerRight_whiskerComposite {D D₂ D₃ : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {E : Defect B C} {F : Defect C N}
    {cDE : op.VacuumPresentation D₂ E} {cEF : op.VacuumPresentation E F}
    {c₁ : op.VacuumPresentation (op.comp D₂ E) F} {c₂ : op.VacuumPresentation D₂ (op.comp E F)}
    (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerRight (op.vertical H H') E) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.whiskerRight (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)) F⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D₃ E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (op.rightFusion (op.whiskerRight (op.vertical H H') E) F)
      (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)) F)
      (dewhiskerRight H H' cDE).hom (SectorHom.id ⟨C, N, F, F, op.vacuum F⟩) (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerRight H E) F)
        (op.whiskerRight (op.whiskerRight H' E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.vertical (op.whiskerRight H (op.comp E F)) (op.whiskerRight H' (op.comp E F))⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator D E F).hom)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator D₃ E F).hom)
    (hl : op.IsVerticalValue (whiskerCompositeRight H cEF).hom (whiskerCompositeRight H' cEF).hom
      (SectorHom.toCLM l)) :
    k ≫ (dewhiskerRight (op.whiskerRight H E) (op.whiskerRight H' E) c₁).hom ≫ l =
      (whiskerCompositeRight (op.vertical H H') cEF).hom ≫ (dewhiskerRight H H' c₂).hom := by
  obtain ⟨p₁, q₁, hAH⟩ := (exists_whiskerCompositeRight H cEF).choose_spec
  obtain ⟨p₁', q₁', hAH'⟩ := (exists_whiskerCompositeRight H' cEF).choose_spec
  obtain ⟨p₂, q₂, hAV⟩ := (exists_whiskerCompositeRight (op.vertical H H') cEF).choose_spec
  obtain ⟨d₁, d₂⟩ := dewhiskerRight_boundary H H' cDE
  obtain ⟨e₁, e₂⟩ := dewhiskerRight_boundary (op.whiskerRight H E) (op.whiskerRight H' E) c₁
  obtain ⟨f₁, f₂⟩ := dewhiskerRight_boundary H H' c₂
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hku, e₁, hlu, f₁]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      (((congrArg (· ≫ 𝟙 _) p₂).trans (Category.comp_id _)).symm)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, e₂, hll, f₂]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      (((congrArg (· ≫ 𝟙 _) q₂).trans (Category.comp_id _)).symm)
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H'.sector (op.isVacuum_vacuum D₂)
    B.isConformal D₂.isDefect isUpper_toBlackEnd_standard
  have hu : IsBimoduleUnitary (op.standard D₂).toBimodule (op.vacuum D₂).sector.toBimodule
      (op.vacuumIso D₂) := op.isBimoduleUnitary_vacuumIso D₂
  have ha : ∀ i, CommutesFirst H'.sector (op.vacuum D₂).sector (T i) := fun i =>
    IsBlackEndMap.commutesFirst (hTu i)
  -- the maps of the step for `E F`
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.rightFusion H' (op.comp E F)) c₂
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) ha fun _ _ => rfl
  have hone : IsResolution fun _ : Unit =>
      ContinuousLinearMap.id ℂ (op.vacuum (op.comp E F)).sector.space := isResolution_one
  have hMu : ∀ p x, M p ∘L (op.whiskerRight H' (op.comp E F)).sector.upper _
        BiInterval.isUpper_standard x =
      (op.vacuum (op.comp D₂ (op.comp E F))).sector.upper _ BiInterval.isUpper_standard x ∘L
        M p := fun p x => (hM p).comp_upper (ha p.1) (IsBlackEndMap.comp_leftPart (hTu p.1))
      (fun _ => rfl) x
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution
    (c := op.verticalFusion (op.whiskerRight H (op.comp E F)) (op.whiskerRight H' (op.comp E F)))
    (op.isBimoduleUnitary_vacuumIso _) hMu
  refine ContinuousLinearMap.ext fun v => (hQres (hMres hT hone)).ext fun p => ?_
  let a := T p.1
  obtain ⟨Va, hVa⟩ := exists_isSlice (c := op.verticalFusion H H') hu
    (IsBlackEndMap.comp_upper (hTu p.1))
  have hVaf : CommutesFirst (op.vertical H H').sector H.sector Va := fun y =>
    hVa.comp_blackEnd B.isConformal hu isUpper_toBlackEnd_standard (hTu p.1)
      (B.net.map toGluingBlack y)
  -- the maps of the step for `E`, and of the step for `F` on top of it
  obtain ⟨ME, hME⟩ := exists_isPairMap (op.rightFusion H' E) cDE (ha p.1)
    (b := ContinuousLinearMap.id ℂ (op.vacuum E).sector.space) fun _ => rfl
  have hMEb : IsBlackEndMap (op.whiskerRight H' E).sector (op.vacuum (op.comp D₂ E)).sector ME :=
    hME.comp_toBlackEnd C.isConformal (op.comp D₂ E).isDefect (ha p.1)
      (IsBlackEndMap.comp_leftPart (hTu p.1)) (fun _ => rfl) fun _ => rfl
  have hMEf := hMEb.commutesFirst
  obtain ⟨PE, hPE⟩ := exists_isPairMap (op.rightFusion (op.vertical H H') E) (op.rightFusion H E)
    hVaf (b := ContinuousLinearMap.id ℂ (op.vacuum E).sector.space) fun _ => rfl
  have hPEf := hPE.commutesFirst C.isConformal (op.comp D E).isDefect hVaf hVa.comp_leftPart
    (fun _ => rfl) fun _ => rfl
  obtain ⟨M₂, hM₂⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight H' E) F) c₁ hMEf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨Pa, hPa⟩ := exists_isPairMap (op.rightFusion (op.whiskerRight (op.vertical H H') E) F)
    (op.rightFusion (op.whiskerRight H E) F) hPEf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨PF, hPF⟩ := exists_isPairMap (op.rightFusion (op.vertical H H') (op.comp E F))
    (op.rightFusion H (op.comp E F)) hVaf
    (b := ContinuousLinearMap.id ℂ (op.vacuum (op.comp E F)).sector.space) fun _ => rfl
  obtain ⟨Vb, hVb⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight H E) (op.whiskerRight H' E))
    (op.isBimoduleUnitary_vacuumIso _) hMEb.comp_upper
  have hVbf : CommutesFirst (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)).sector
      (op.whiskerRight H E).sector Vb := fun y =>
    hVb.comp_blackEnd C.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toBlackEnd_standard hMEb (C.net.map toGluingBlack y)
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.rightFusion (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)) F)
    (op.rightFusion (op.whiskerRight H E) F) hVbf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨Q₂, hQ₂⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerRight H E) F) (op.whiskerRight (op.whiskerRight H' E) F))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₂.comp_upper hMEf (IsBlackEndMap.comp_leftPart hMEb) fun _ => rfl)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (whiskerCompositeRight H' cEF).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D₂ E F).hom) ∘L M₂ :=
    (hAH'.natural_pairMap hc (ha p.1) (commutesFirst_id _) hMEf hME (isPairMap_id cEF) hM₂
      (hM p)).symm
  have eP : SectorHom.toCLM (whiskerCompositeRight H cEF).hom ∘L Pa =
      PF ∘L SectorHom.toCLM (whiskerCompositeRight (op.vertical H H') cEF).hom :=
    hAV.natural_pairMap hAH hVaf (commutesFirst_id _) hPEf hPE (isPairMap_id cEF) hPa hPF
  have eQ : Q p ∘L SectorHom.toCLM l =
      SectorHom.toCLM (whiskerCompositeRight H cEF).hom ∘L Q₂ :=
    hl.comp_slice p₁' eM hQ₂ (hQ p)
  have e₁ : Q₂ ∘L SectorHom.toCLM
      (dewhiskerRight (op.whiskerRight H E) (op.whiskerRight H' E) c₁).hom = P₂ :=
    dewhiskerRight_slice hMEb hVb hM₂ hP₂ hQ₂
  have eD : Vb ∘L SectorHom.toCLM (dewhiskerRight H H' cDE).hom = PE :=
    dewhiskerRight_slice (hTu p.1) hVa hME hPE hVb
  have ek : P₂ ∘L SectorHom.toCLM k = Pa := by
    have h := hP₂.comp (SectorHom.commutesFirst (dewhiskerRight H H' cDE).hom
      (congrArg DefectHom.tgt d₁ :)) (hk.isPairMap rfl)
    rw [eD] at h
    exact h.unique hPEf hPa
  show Q p (SectorHom.toCLM l (SectorHom.toCLM _ (SectorHom.toCLM k v))) =
    Q p (SectorHom.toCLM (dewhiskerRight H H' c₂).hom (SectorHom.toCLM _ v))
  refine (DFunLike.congr_fun eQ _).trans ?_
  refine (congrArg (SectorHom.toCLM (whiskerCompositeRight H cEF).hom)
    ((DFunLike.congr_fun e₁ _).trans (DFunLike.congr_fun ek v))).trans ?_
  exact (DFunLike.congr_fun eP v).trans (DFunLike.congr_fun
    (dewhiskerRight_slice (hTu p.1) hVa (hM p) hPF (hQ p)) _).symm

/-- **The left dewhiskers commute with the associators of left whiskers.** -/
theorem dewhiskerLeft_whiskerComposite {D : Defect A B} {E : Defect B C} {F F₂ F₃ : Defect C N}
    {K : DefectSector F F₂} {K' : DefectSector F₂ F₃} {cDE : op.VacuumPresentation D E}
    {cEF : op.VacuumPresentation E F₂} {c₁ : op.VacuumPresentation (op.comp D E) F₂}
    {c₂ : op.VacuumPresentation D (op.comp E F₂)} (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E (op.vertical K K'))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.whiskerLeft D (op.vertical (op.whiskerLeft E K) (op.whiskerLeft E K'))⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp D (op.comp E F₃)⟩ : DefectObj))
    (hk : IsHorizontalValue (op.leftFusion D (op.whiskerLeft E (op.vertical K K')))
      (op.leftFusion D (op.vertical (op.whiskerLeft E K) (op.whiskerLeft E K')))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) (dewhiskerLeft K K' cEF).hom (SectorHom.toCLM k))
    {l : (⟨A, N, _, _, op.vertical (op.whiskerLeft (op.comp D E) K)
        (op.whiskerLeft (op.comp D E) K')⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerLeft D (op.whiskerLeft E K))
        (op.whiskerLeft D (op.whiskerLeft E K'))⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator D E F).hom)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator D E F₃).hom)
    (hl : op.IsVerticalValue (whiskerCompositeLeft cDE K).hom (whiskerCompositeLeft cDE K').hom
      (SectorHom.toCLM l)) :
    (whiskerCompositeLeft cDE (op.vertical K K')).hom ≫ k ≫
        (dewhiskerLeft (op.whiskerLeft E K) (op.whiskerLeft E K') c₂).hom =
      (dewhiskerLeft K K' c₁).hom ≫ l := by
  obtain ⟨p₁, q₁, hAK⟩ := (exists_whiskerCompositeLeft cDE K).choose_spec
  obtain ⟨p₁', q₁', hAK'⟩ := (exists_whiskerCompositeLeft cDE K').choose_spec
  obtain ⟨p₂, q₂, hAV⟩ := (exists_whiskerCompositeLeft cDE (op.vertical K K')).choose_spec
  obtain ⟨d₁, d₂⟩ := dewhiskerLeft_boundary K K' cEF
  obtain ⟨e₁, e₂⟩ := dewhiskerLeft_boundary (op.whiskerLeft E K) (op.whiskerLeft E K') c₂
  obtain ⟨f₁, f₂⟩ := dewhiskerLeft_boundary K K' c₁
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hku, e₁, hlu, f₁]
    exact ((congrArg₂ (· ≫ ·) p₂ (Category.id_comp _)).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, e₂, hll, f₂]
    exact ((congrArg₂ (· ≫ ·) q₂ (Category.id_comp _)).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K'.sector (op.isVacuum_vacuum F₂)
    C.isConformal F₂.isDefect isUpper_toWhiteEnd_standard
  have hu : IsBimoduleUnitary (op.standard F₂).toBimodule (op.vacuum F₂).sector.toBimodule
      (op.vacuumIso F₂) := op.isBimoduleUnitary_vacuumIso F₂
  -- the maps of the step for `E`, and of the step for `D` on top of it
  obtain ⟨ME, hME, hMEres⟩ := exists_isPairMap_resolution (op.leftFusion E K') cEF
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun i => IsWhiteEndMap.commutesSecond (hTu i)
  have hMEw : ∀ p, IsWhiteEndMap (op.whiskerLeft E K').sector (op.vacuum (op.comp E F₂)).sector
      (ME p) := fun p => (hME p).comp_toWhiteEnd B.isConformal (op.comp E F₂).isDefect
    (commutesFirst_id _) (fun _ => rfl) (IsWhiteEndMap.comp_rightPart (hTu p.2)) fun _ => rfl
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.leftFusion D (op.whiskerLeft E K')) c₂
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun p => (hMEw p).commutesSecond
  have hMu : ∀ p x, M p ∘L (op.whiskerLeft D (op.whiskerLeft E K')).sector.upper _
        BiInterval.isUpper_standard x =
      (op.vacuum (op.comp D (op.comp E F₂))).sector.upper _ BiInterval.isUpper_standard x ∘L
        M p := fun p x => (hM p).comp_upper (commutesFirst_id _) (fun _ => rfl)
      (hMEw p.2).comp_rightPart x
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft D (op.whiskerLeft E K)) (op.whiskerLeft D (op.whiskerLeft E K')))
    (op.isBimoduleUnitary_vacuumIso _) hMu
  refine ContinuousLinearMap.ext fun v =>
    (hQres (hMres isResolution_one (hMEres isResolution_one hT))).ext fun p => ?_
  obtain ⟨Vb, hVb⟩ := exists_isSlice (c := op.verticalFusion K K') hu
    (IsWhiteEndMap.comp_upper (hTu p.2.2))
  have hVbs : CommutesSecond (op.vertical K K').sector K.sector Vb := fun n =>
    hVb.comp_whiteEnd C.isConformal hu isUpper_toWhiteEnd_standard (hTu p.2.2)
      (C.net.map toGluingWhite n)
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.leftFusion (op.comp D E) K') c₁
    (a := ContinuousLinearMap.id ℂ (op.vacuum (op.comp D E)).sector.space) (fun _ => rfl)
    (IsWhiteEndMap.commutesSecond (hTu p.2.2))
  obtain ⟨P₁, hP₁⟩ := exists_isPairMap (op.leftFusion (op.comp D E) (op.vertical K K'))
    (op.leftFusion (op.comp D E) K)
    (a := ContinuousLinearMap.id ℂ (op.vacuum (op.comp D E)).sector.space) (fun _ => rfl) hVbs
  obtain ⟨PE, hPE⟩ := exists_isPairMap (op.leftFusion E (op.vertical K K')) (op.leftFusion E K)
    (a := ContinuousLinearMap.id ℂ (op.vacuum E).sector.space) (fun _ => rfl) hVbs
  obtain ⟨PP, hPP⟩ := exists_isPairMap (op.leftFusion D (op.whiskerLeft E (op.vertical K K')))
    (op.leftFusion D (op.whiskerLeft E K))
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl)
    (hPE.commutesSecond B.isConformal (op.comp E F).isDefect (commutesFirst_id _) (fun _ => rfl)
      hVb.comp_rightPart fun _ => rfl)
  obtain ⟨Vc, hVc⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft E K) (op.whiskerLeft E K'))
    (op.isBimoduleUnitary_vacuumIso _) (hMEw p.2).comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.leftFusion D (op.vertical (op.whiskerLeft E K) (op.whiskerLeft E K')))
    (op.leftFusion D (op.whiskerLeft E K))
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) fun n =>
    hVc.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toWhiteEnd_standard (hMEw p.2) (B.net.map toGluingWhite n)
  obtain ⟨Q₁, hQ₁⟩ := exists_isSlice (c := op.verticalFusion (op.whiskerLeft (op.comp D E) K)
    (op.whiskerLeft (op.comp D E) K')) (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper (commutesFirst_id _) (fun _ => rfl)
      (IsWhiteEndMap.comp_rightPart (hTu p.2.2)))
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (whiskerCompositeLeft cDE K').hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D E F₂).hom) ∘L M₁ :=
    (hAK'.natural_pairMap hc (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id cDE) (hME p.2) hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (whiskerCompositeLeft cDE K).hom ∘L P₁ =
      PP ∘L SectorHom.toCLM (whiskerCompositeLeft cDE (op.vertical K K')).hom :=
    hAV.natural_pairMap hAK (commutesFirst_id _) (commutesFirst_id _) (commutesFirst_id _)
      (isPairMap_id cDE) hPE hP₁ hPP
  have eQ : Q p ∘L SectorHom.toCLM l =
      SectorHom.toCLM (whiskerCompositeLeft cDE K).hom ∘L Q₁ :=
    hl.comp_slice p₁' eM hQ₁ (hQ p)
  have eD : Vc ∘L SectorHom.toCLM (dewhiskerLeft K K' cEF).hom = PE :=
    dewhiskerLeft_slice (hTu p.2.2) hVb (hME p.2) hPE hVc
  have ek : P₂ ∘L SectorHom.toCLM k = PP := by
    have h := hP₂.comp (commutesFirst_id _)
      (hk.isPairMap (congrArg DefectHom.src d₁ :))
    rw [eD] at h
    exact h.unique (commutesFirst_id _) hPP
  show Q p (SectorHom.toCLM (dewhiskerLeft (op.whiskerLeft E K) (op.whiskerLeft E K') c₂).hom
      (SectorHom.toCLM k
        (SectorHom.toCLM (whiskerCompositeLeft cDE (op.vertical K K')).hom v))) =
    Q p (SectorHom.toCLM l (SectorHom.toCLM (dewhiskerLeft K K' c₁).hom v))
  refine (DFunLike.congr_fun (dewhiskerLeft_slice (hMEw p.2) hVc (hM p) hP₂ (hQ p)) _).trans ?_
  refine (DFunLike.congr_fun ek _).trans ((DFunLike.congr_fun eP v).symm.trans ?_)
  refine Eq.trans ?_ (DFunLike.congr_fun eQ _).symm
  exact congrArg _ (DFunLike.congr_fun
    (dewhiskerLeft_slice (hTu p.2.2) hVb hM₁ hP₁ hQ₁) v).symm

/-- **The dewhiskers commute with the associators of a left and a right whisker.** -/
theorem dewhisker_whiskerAssociator {D : Defect A B} {E E₂ E₃ : Defect B C} {K : DefectSector E E₂}
    {K' : DefectSector E₂ E₃} {F : Defect C N} {cDE : op.VacuumPresentation D E₂}
    {cEF : op.VacuumPresentation E₂ F} {c₁ : op.VacuumPresentation (op.comp D E₂) F}
    {c₂ : op.VacuumPresentation D (op.comp E₂ F)} (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerLeft D (op.vertical K K')) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.whiskerRight (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')) F⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E) F⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, op.comp (op.comp D E₃) F⟩ : DefectObj))
    (hk : IsHorizontalValue (op.rightFusion (op.whiskerLeft D (op.vertical K K')) F)
      (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')) F)
      (dewhiskerLeft K K' cDE).hom (SectorHom.id ⟨C, N, F, F, op.vacuum F⟩) (SectorHom.toCLM k))
    {n : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerRight (op.vertical K K') F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _,
        op.whiskerLeft D (op.vertical (op.whiskerRight K F) (op.whiskerRight K' F))⟩}
    (hnu : SectorObj.upperFunctor.map n = 𝟙 (⟨A, N, op.comp D (op.comp E F)⟩ : DefectObj))
    (hnl : SectorObj.lowerFunctor.map n = 𝟙 (⟨A, N, op.comp D (op.comp E₃ F)⟩ : DefectObj))
    (hn : IsHorizontalValue (op.leftFusion D (op.whiskerRight (op.vertical K K') F))
      (op.leftFusion D (op.vertical (op.whiskerRight K F) (op.whiskerRight K' F)))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) (dewhiskerRight K K' cEF).hom (SectorHom.toCLM n))
    {l : (⟨A, N, _, _, op.vertical (op.whiskerRight (op.whiskerLeft D K) F)
        (op.whiskerRight (op.whiskerLeft D K') F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, op.vertical (op.whiskerLeft D (op.whiskerRight K F))
        (op.whiskerLeft D (op.whiskerRight K' F))⟩}
    (hlu : SectorObj.upperFunctor.map l = (op.compAssociator D E F).hom)
    (hll : SectorObj.lowerFunctor.map l = (op.compAssociator D E₃ F).hom)
    (hl : op.IsVerticalValue (op.whiskerAssociator D K F).hom (op.whiskerAssociator D K' F).hom
      (SectorHom.toCLM l)) :
    k ≫ (dewhiskerRight (op.whiskerLeft D K) (op.whiskerLeft D K') c₁).hom ≫ l =
      (op.whiskerAssociator D (op.vertical K K') F).hom ≫ n ≫
        (dewhiskerLeft (op.whiskerRight K F) (op.whiskerRight K' F) c₂).hom := by
  obtain ⟨p₁, q₁, hAK⟩ := (op.exists_whiskerAssociator D K F).choose_spec
  obtain ⟨p₁', q₁', hAK'⟩ := (op.exists_whiskerAssociator D K' F).choose_spec
  obtain ⟨p₂, q₂, hAV⟩ := (op.exists_whiskerAssociator D (op.vertical K K') F).choose_spec
  obtain ⟨d₁, d₂⟩ := dewhiskerLeft_boundary K K' cDE
  obtain ⟨d₁', d₂'⟩ := dewhiskerRight_boundary K K' cEF
  obtain ⟨e₁, e₂⟩ := dewhiskerRight_boundary (op.whiskerLeft D K) (op.whiskerLeft D K') c₁
  obtain ⟨f₁, f₂⟩ := dewhiskerLeft_boundary (op.whiskerRight K F) (op.whiskerRight K' F) c₂
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hku, e₁, hlu,
      hnu, f₁]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans
        (congrArg₂ (· ≫ ·) p₂.symm (Category.id_comp _).symm))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, e₂, hll,
      hnl, f₂]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans
        (congrArg₂ (· ≫ ·) q₂.symm (Category.id_comp _).symm))
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_bothEnds K'.sector (op.isVacuum_vacuum E₂)
    B.isConformal C.isConformal E₂.isDefect
  have hu : IsBimoduleUnitary (op.standard E₂).toBimodule (op.vacuum E₂).sector.toBimodule
      (op.vacuumIso E₂) := op.isBimoduleUnitary_vacuumIso E₂
  have ha : ∀ i, CommutesFirst K'.sector (op.vacuum E₂).sector (T i) := fun i =>
    (hTu i).1.commutesFirst
  obtain ⟨MF, hMF, hMFres⟩ := exists_isPairMap_resolution (op.rightFusion K' F) cEF
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) ha fun _ _ => rfl
  have hMFw : ∀ p, IsWhiteEndMap (op.whiskerRight K' F).sector (op.vacuum (op.comp E₂ F)).sector
      (MF p) := fun p => (hMF p).comp_toWhiteEnd B.isConformal (op.comp E₂ F).isDefect (ha p.1)
    (hTu p.1).1.comp_leftPart (fun _ => rfl) fun z =>
      comp_white_of_upper _ (hTu p.1).2 isWhite_gluingWhite
        (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) z
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution (op.leftFusion D (op.whiskerRight K' F)) c₂
    (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ _ => rfl)
    fun p => (hMFw p).commutesSecond
  have hMu : ∀ p x, M p ∘L (op.whiskerLeft D (op.whiskerRight K' F)).sector.upper _
        BiInterval.isUpper_standard x =
      (op.vacuum (op.comp D (op.comp E₂ F))).sector.upper _ BiInterval.isUpper_standard x ∘L
        M p := fun p x => (hM p).comp_upper (commutesFirst_id _) (fun _ => rfl)
      (hMFw p.2).comp_rightPart x
  obtain ⟨Q, hQ, hQres⟩ := exists_isSlice_resolution (c := op.verticalFusion
    (op.whiskerLeft D (op.whiskerRight K F)) (op.whiskerLeft D (op.whiskerRight K' F)))
    (op.isBimoduleUnitary_vacuumIso _) hMu
  refine ContinuousLinearMap.ext fun v =>
    (hQres (hMres isResolution_one (hMFres hT isResolution_one))).ext fun p => ?_
  obtain ⟨hb, hw⟩ := hTu p.2.1
  obtain ⟨Wb, hWb⟩ := exists_isSlice (c := op.verticalFusion K K') hu hb.comp_upper
  have hWbf : CommutesFirst (op.vertical K K').sector K.sector Wb := fun y =>
    hWb.comp_blackEnd C.isConformal hu isUpper_toBlackEnd_standard hb
      (C.net.map toGluingBlack y)
  have hWbs : CommutesSecond (op.vertical K K').sector K.sector Wb := fun y =>
    hWb.comp_whiteEnd B.isConformal hu isUpper_toWhiteEnd_standard hw
      (B.net.map toGluingWhite y)
  obtain ⟨MD, hMD⟩ := exists_isPairMap (op.leftFusion D K') cDE
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) hw.commutesSecond
  have hMDb : IsBlackEndMap (op.whiskerLeft D K').sector (op.vacuum (op.comp D E₂)).sector MD :=
    hMD.comp_toBlackEnd C.isConformal (op.comp D E₂).isDefect (commutesFirst_id _)
      (fun _ => rfl) hw.comp_rightPart fun z =>
        comp_black_of_upper _ hb isBlack_gluingBlack le_rfl z
  obtain ⟨M₁, hM₁⟩ := exists_isPairMap (op.rightFusion (op.whiskerLeft D K') F) c₁
    hMDb.commutesFirst (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨PD, hPD⟩ := exists_isPairMap (op.leftFusion D (op.vertical K K')) (op.leftFusion D K)
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) hWbs
  have hPDf := hPD.commutesFirst C.isConformal (op.comp D E).isDefect (commutesFirst_id _)
    (fun _ => rfl) hWb.comp_rightPart fun z =>
      hWb.comp_blackEnd C.isConformal hu isUpper_toBlackEnd_standard hb z
  obtain ⟨PF, hPF⟩ := exists_isPairMap (op.rightFusion (op.vertical K K') F) (op.rightFusion K F)
    hWbf (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨Pa, hPa⟩ := exists_isPairMap (op.rightFusion (op.whiskerLeft D (op.vertical K K')) F)
    (op.rightFusion (op.whiskerLeft D K) F) hPDf
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨PP, hPP⟩ := exists_isPairMap (op.leftFusion D (op.whiskerRight (op.vertical K K') F))
    (op.leftFusion D (op.whiskerRight K F))
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl)
    (hPF.commutesSecond B.isConformal (op.comp E F).isDefect hWbf hWb.comp_leftPart
      (fun _ => rfl) fun z => hWb.comp_whiteEnd B.isConformal hu isUpper_toWhiteEnd_standard hw z)
  obtain ⟨VD, hVD⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft D K) (op.whiskerLeft D K'))
    (op.isBimoduleUnitary_vacuumIso _) hMDb.comp_upper
  obtain ⟨P₂, hP₂⟩ := exists_isPairMap
    (op.rightFusion (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')) F)
    (op.rightFusion (op.whiskerLeft D K) F) (a := VD) (fun y =>
      hVD.comp_blackEnd C.isConformal (op.isBimoduleUnitary_vacuumIso _)
        isUpper_toBlackEnd_standard hMDb (C.net.map toGluingBlack y))
    (b := ContinuousLinearMap.id ℂ (op.vacuum F).sector.space) fun _ => rfl
  obtain ⟨VF, hVF⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight K F) (op.whiskerRight K' F))
    (op.isBimoduleUnitary_vacuumIso _) (hMFw p.2).comp_upper
  obtain ⟨P₃, hP₃⟩ := exists_isPairMap
    (op.leftFusion D (op.vertical (op.whiskerRight K F) (op.whiskerRight K' F)))
    (op.leftFusion D (op.whiskerRight K F))
    (a := ContinuousLinearMap.id ℂ (op.vacuum D).sector.space) (fun _ => rfl) fun y =>
    hVF.comp_whiteEnd B.isConformal (op.isBimoduleUnitary_vacuumIso _)
      isUpper_toWhiteEnd_standard (hMFw p.2) (B.net.map toGluingWhite y)
  obtain ⟨Q₂, hQ₂⟩ := exists_isSlice (c := op.verticalFusion
    (op.whiskerRight (op.whiskerLeft D K) F) (op.whiskerRight (op.whiskerLeft D K') F))
    (op.isBimoduleUnitary_vacuumIso _)
    (hM₁.comp_upper hMDb.commutesFirst hMDb.comp_leftPart fun _ => rfl)
  -- the squares
  have eM : M p ∘L SectorHom.toCLM (op.whiskerAssociator D K' F).hom =
      SectorHom.toCLM (op.vacuumFunctor.map (op.compAssociator D E₂ F).hom) ∘L M₁ :=
    (hAK'.natural_pairMap hc (commutesFirst_id _) (ha p.2.1) hMDb.commutesFirst hMD (hMF p.2)
      hM₁ (hM p)).symm
  have eP : SectorHom.toCLM (op.whiskerAssociator D K F).hom ∘L Pa =
      PP ∘L SectorHom.toCLM (op.whiskerAssociator D (op.vertical K K') F).hom :=
    hAV.natural_pairMap hAK (commutesFirst_id _) hWbf hPDf hPD hPF hPa hPP
  have eQ : Q p ∘L SectorHom.toCLM l =
      SectorHom.toCLM (op.whiskerAssociator D K F).hom ∘L Q₂ :=
    hl.comp_slice p₁' eM hQ₂ (hQ p)
  have ek : P₂ ∘L SectorHom.toCLM k = Pa := by
    have h := hP₂.comp (SectorHom.commutesFirst (dewhiskerLeft K K' cDE).hom
      (congrArg DefectHom.tgt d₁ :)) (hk.isPairMap rfl)
    rw [dewhiskerLeft_slice hw hWb hMD hPD hVD] at h
    exact h.unique hPDf hPa
  have en : P₃ ∘L SectorHom.toCLM n = PP := by
    have h := hP₃.comp (commutesFirst_id _) (hn.isPairMap (congrArg DefectHom.src d₁' :))
    rw [dewhiskerRight_slice hb hWb (hMF p.2) hPF hVF] at h
    exact h.unique (commutesFirst_id _) hPP
  show Q p (SectorHom.toCLM l (SectorHom.toCLM _ (SectorHom.toCLM k v))) =
    Q p (SectorHom.toCLM (dewhiskerLeft (op.whiskerRight K F) (op.whiskerRight K' F) c₂).hom
      (SectorHom.toCLM n
        (SectorHom.toCLM (op.whiskerAssociator D (op.vertical K K') F).hom v)))
  refine (DFunLike.congr_fun eQ _).trans ((congrArg _ ((DFunLike.congr_fun
    (dewhiskerRight_slice hMDb hVD hM₁ hP₂ hQ₂) _).trans (DFunLike.congr_fun ek v))).trans ?_)
  exact (DFunLike.congr_fun eP v).trans ((DFunLike.congr_fun
    (dewhiskerLeft_slice (hMFw p.2) hVF (hM p) hP₃ (hQ p)) _).trans
      (DFunLike.congr_fun en _)).symm

end Operations

end FieldTheoryResults.ConformalNets

end
