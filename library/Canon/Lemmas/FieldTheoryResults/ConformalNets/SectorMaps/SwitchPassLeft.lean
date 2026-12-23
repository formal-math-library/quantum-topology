/-
The switch of a left identity sector with a sector.
-/
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.LeftPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchPass

/-!
# The switch and the left pass

The switch of a left identity sector with a sector, followed by the associator, the expansion and
the left identity pass of the whiskered sector, is the left identity expansion. Both sides are the
whiskered sector seen through a first unit: with the twist of the left identity taken away, the
switch in one order is that first unit, and in the other order the second unit of the twist
expanded through the fused vacuum sectors, behind the quasi-identity.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchIso_comp_idExpansionLeft`: the compatibility (the
  variant of [D3-21]).
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard)

/-- **A left twist behind the first unit of the gap** commutes with the upper half continued
over the gluing interval on the black side. -/
theorem exists_blackEndMap_leftTwist {O : Operations} {A B : FiniteNet} {D : Defect A B}
    {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
    (hU₀ : IsGapUnit c d (O.middle A) U₀) (p : O.VacuumPresentation (Defect.identity A) D)
    {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hb : IsLeftTwist O hc b) :
    ∃ (R : (O.vacuum D).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp (Defect.identity A) D)).sector.space)
      (a : (O.leftUnit D).sector.space →L[ℂ]
        (O.vacuum (O.comp (Defect.identity A) D)).sector.space),
      IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
          (Y := (O.vacuum D).sector.secondBimodule) U₀ p.product p.iso R ∧
        (∀ x, a (b x) = R x) ∧
        IsBlackEndMap (O.leftUnit D).sector (O.vacuum (O.comp (Defect.identity A) D)).sector a :=
    by
  have hbr := hb.comp_right
  obtain ⟨α, hα, hu, -⟩ := hb
  obtain ⟨β, hβ⟩ := exists_isCollapseHom A.isConformal D.isDefect (exists_isVacuum D)
    (O.fusion (Defect.identity A) D) hd
  obtain ⟨R, hR⟩ : ∃ R : (O.vacuum D).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (Defect.identity A) D)).sector.space,
      IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
        (Y := (O.vacuum D).sector.secondBimodule) U₀ p.product p.iso R :=
    exists_isFirstUnit (Y := (O.vacuum D).sector.secondBimodule) hU₀.1 p.product p.iso
  obtain ⟨q, -⟩ := quasiIdentity_intertwines hc hd hid hid' hU₀
    (H := (O.vacuum D).sector) (C := p) hR hα hβ
  refine ⟨R, (R : (O.vacuum D).sector.space →L[ℂ]
    (O.vacuum (O.comp (Defect.identity A) D)).sector.space) ∘L
      (b.symm : (O.leftUnit D).sector.space →L[ℂ] (O.vacuum D).sector.space), hR,
    fun x => congrArg R (b.symm_apply_apply x),
    fun z => comp_toBlackEnd (O.comp (Defect.identity A) D).isDefect (fun x => ?_) (fun z => ?_) z⟩
  · refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨y, rfl⟩ := b.surjective r
    show R (b.symm ((O.leftUnit D).sector.upper _ isUpper_standard x (b y))) =
      (O.vacuum (O.comp (Defect.identity A) D)).sector.upper _ isUpper_standard x
        (R (b.symm (b y)))
    rw [← hu x y, b.symm_apply_apply, b.symm_apply_apply]
    exact q x y
  · obtain ⟨n, rfl⟩ := B.net.map_surjective_of_inverse toGluingBlack
      (Interval.Emb.reflect 1 (by norm_num [gluingInterval, gluingBlack])
        (by norm_num [gluingInterval, gluingBlack]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show 1 - (1 - (t : ℝ)) = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨y, rfl⟩ := b.surjective r
    show R (b.symm (((O.leftUnit D).sector.firstBimodule.right n).unop (b y))) =
      (O.vacuum (O.comp (Defect.identity A) D)).sector.black _ isBlack_gluingBlack
        (B.net.map toGluingBlack n) (R (b.symm (b y)))
    refine (congrArg R ((congrArg b.symm (hbr n y).symm).trans (b.symm_apply_apply _))).trans ?_
    rw [b.symm_apply_apply]
    have hrz : IsRealisedBy (O.fusion (Defect.identity A) D) (O.fusion (Defect.identity A) D)
        (⟨O.middle A, p.product⟩ : Sector.Gluing (O.vacuum (Defect.identity A)).sector
          (O.vacuum D).sector)
        (O.vacuum (O.comp (Defect.identity A) D)).sector p.iso := p.isHorizontalFusionUnitary.halves
    exact (hR.apply_second hU₀.1 (b := (O.vacuum D).sector.black _ isBlack_gluingBlack
      (B.net.map toGluingBlack n)) (fun ξ η => hrz.black B.isConformal gluingBlack
        isBlack_gluingBlack (B.net.map toGluingBlack n) ξ η) y).symm

namespace Operations

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E E₂ : Defect B C}
  {K : DefectSector E E₂}
  {Y : DefectSector (O.comp (O.comp (Defect.identity A) D) E) (O.comp D E₂)}
  {c : HorizontalFusion (O.middle B) (O.fusion (O.comp (Defect.identity A) D) E) (O.fusion D E₂)
    (O.leftUnit D).sector K.sector Y.sector}
  {b : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {Φ : Y.sector.space →L[ℂ] (O.whiskerLeft D K).sector.space}

/-- The first order of the switch, followed by the expansion, is a first unit. -/
theorem switchFirst_comp_idExpansion
    (hb : ∀ n v, b (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.leftUnit D).sector.firstBimodule.right n).unop (b v))
    (hΦ : ∀ η ξ x, (∀ v, ξ.1 v = b (η.1 v)) → Φ (c.iso (c.product.tmul ξ x)) =
      (O.leftFusion D K).iso ((O.leftFusion D K).product.tmul η x))
    {p₁ : O.VacuumPresentation D E}
    {u₁ : (O.standard (O.comp D E)).space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    (hu₁ : ∀ y w, u₁ (((O.standard (O.comp D E)).right y).unop w) =
      ((O.leftUnit (O.comp D E)).sector.toBimodule.right y).unop (u₁ w))
    {e₁ : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩}
    (he₁ : SectorObj.lowerFunctor.map e₁.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW₁ : IsLeftIdentityExpansion p₁ b ((O.vacuumIso (O.comp D E)).symm.trans u₁)
      (SectorHom.toCLM e₁.hom))
    {k : (⟨A, C, _, _, O.vertical (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K)⟩ :
        SectorObj) ⟶ ⟨A, C, _, _, O.vertical (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)⟩}
    (hk : O.IsVerticalValue e₁.hom (SectorHom.id ⟨A, C, _, _, O.whiskerLeft D K⟩)
      (SectorHom.toCLM k))
    {Υ : (O.whiskerLeft D K).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)).sector.space}
    (hΥ : IsFirstUnit (X := (O.leftUnit (O.comp D E)).sector.toBimodule)
      (Y := (O.whiskerLeft D K).sector.toBimodule) u₁
      (O.verticalFusion (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)).product
      (O.verticalFusion (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)).iso Υ)
    (v : Y.sector.space) :
    SectorHom.toCLM k (SectorHom.toCLM (switchFirst c p₁).hom v) = Υ (Φ v) := by
  obtain ⟨-, -, U, hU, hv⟩ := (exists_isInterchangeIso (O.rightFusion (O.leftUnit D) E)
    (O.leftFusion D K) (exists_switchFusionFirst c).choose p₁).choose_spec
  refine (congrArg (SectorHom.toCLM k) (hv v)).trans ?_
  obtain ⟨-, hcc'⟩ := (exists_switchFusionFirst c).choose_spec
  have hbu := (O.exists_isBottomUnit (O.leftUnit D)).choose_spec
  have ht := (O.exists_isTopUnit K).choose_spec
  let bH := (O.exists_isBottomUnit (O.leftUnit D)).choose
  let tK := (O.exists_isTopUnit K).choose
  have hp : IsPairMap c (exists_switchFusionFirst c).choose (SectorHom.toCLM bH.inv)
      (SectorHom.toCLM tK.inv) (ContinuousLinearMap.id ℂ _) :=
    hcc'.isPairMap (congrArg DefectHom.src (map_inv_boundary _ ht.1 ht.2.1).1 :)
  have hbH : CommutesFirst (O.leftUnit D).sector
      (O.vertical (O.leftUnit D) (O.vacuum D)).sector (SectorHom.toCLM bH.inv) :=
    SectorHom.commutesFirst bH.inv (congrArg DefectHom.tgt (map_inv_boundary _ hbu.1 hbu.2.1).1 :)
  -- the unit vector of the twist, seen before the expansion
  have hel : SectorObj.lowerFunctor.map e₁.inv = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
    congrArg Iso.inv (Iso.ext he₁ : SectorObj.lowerFunctor.mapIso e₁ = Iso.refl _)
  let e' : (O.leftUnit (O.comp D E)).sector.space →L[ℂ]
      (O.whiskerRight (O.leftUnit D) E).sector.space := SectorHom.toCLM e₁.inv
  let ξ₁ := (O.standard (O.comp D E)).boundedVectorsComp
    (X := (O.leftUnit (O.comp D E)).sector.toBimodule)
    (X' := (O.whiskerRight (O.leftUnit D) E).sector.toBimodule) e'
    (fun n => (SectorHom.comm_right e₁.inv n).trans (congrArg
      (fun z => ((O.whiskerRight (O.leftUnit D) E).sector.toBimodule.right z).unop ∘L e')
      (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard n) hel :)))
    (unitVector u₁ hu₁)
  let F := O.verticalFusion (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K)
  let G := O.verticalFusion (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)
  let w : (O.whiskerLeft D K).sector.space →L[ℂ]
      (O.vertical (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K)).sector.space :=
    (F.iso : F.product.toBimodule.space →L[ℂ]
      (O.vertical (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K)).sector.space) ∘L
      F.product.creation ξ₁
  suffices hUw : U v = w (Φ v) by
    obtain ⟨W, hT⟩ := hk
    obtain rfl : W = LinearIsometryEquiv.refl ℂ _ :=
      hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
    rw [hUw]
    refine (G.iso.symm_apply_eq.1 (hT.map_tmul ξ₁ (unitVector u₁ hu₁) (Φ v) fun z => ?_)).trans
      (hΥ.apply hu₁ _).symm
    exact (DFunLike.congr_fun (congrArg SectorHom.toCLM e₁.inv_hom_id) (u₁ z)).symm
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_whiteEnd K.sector (O.isVacuum_vacuum E)
    B.isConformal E.isDefect isUpper_toWhiteEnd_standard
  obtain ⟨t, ht', hres⟩ := exists_test_resolution
    (cV := O.verticalFusion (O.leftUnit D) (O.vacuum D))
    (cW := O.verticalFusion (O.vacuum E) K)
    (cL := O.rightFusion (O.leftUnit D) E) (cL' := O.leftFusion D K)
    (cX := O.verticalFusion (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K))
    (cY := (exists_switchFusionFirst c).choose) (c₀ := p₁) B.isConformal
    (O.isBimoduleUnitary_vacuumIso D) (O.isBimoduleUnitary_vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso _)
    (T := fun _ : PUnit.{1} => ContinuousLinearMap.id ℂ (O.vacuum D).sector.space) (T' := T)
    (fun _ => isBlackEndMap_id _) hTu
  refine (hres isResolution_one hT).2.ext fun i => ?_
  refine (hU (t i) v).trans (DFunLike.congr_fun (f := (t i).P)
    (g := (t i).Q ∘L w ∘L Φ) (c.ext_tmul fun ξ r => ?_) v)
  obtain ⟨η, hη⟩ : ∃ η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule,
      ∀ z, η.1 z = b.symm (ξ.1 z) :=
    exists_boundedVector_transfer (a := b.symm) (fun n z => b.injective <|
      (b.apply_symm_apply _).trans ((hb n _).trans (congrArg _ (b.apply_symm_apply z))).symm) ξ
  have hξ : ∀ z, ξ.1 z = b (η.1 z) := fun z =>
    (b.apply_symm_apply _).symm.trans (congrArg b (hη z).symm)
  let ξ' := (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
    (X' := (O.vertical (O.leftUnit D) (O.vacuum D)).sector.firstBimodule)
    (SectorHom.toCLM bH.inv) hbH ξ
  have hVa : IsSlice (O.verticalFusion (O.leftUnit D) (O.vacuum D)) (O.vacuumIso D)
      (ContinuousLinearMap.id ℂ _) (t i).Va := (ht' i).1 ▸ (t i).isSlice_first
  have hP : (t i).P (c.iso (c.product.tmul ξ r)) = (O.rightFusion (O.leftUnit D) E).iso
      ((O.rightFusion (O.leftUnit D) E).product.tmul ξ ((t i).b r)) :=
    (congrArg (t i).P (hp.apply ξ ξ' r rfl)).trans
      (((t i).isPairMap_slices.apply ξ' ξ _ (ContinuousLinearMap.ext fun z =>
        (hbu.slice_inv hVa (ξ.1 z)).symm)).trans
          (congrArg (fun z => (O.rightFusion (O.leftUnit D) E).iso
            ((O.rightFusion (O.leftUnit D) E).product.tmul ξ z))
            (ht.slice_inv (t i).isSlice_second r)))
  have hM : (t i).M ((O.leftFusion D K).iso ((O.leftFusion D K).product.tmul η r)) =
      p₁.iso (p₁.product.tmul η ((t i).b r)) :=
    (t i).isPairMap.apply η η r (by rw [(ht' i).1]; rfl)
  refine hP.trans (Eq.symm ?_)
  show (t i).Q (w (Φ (c.iso (c.product.tmul ξ r)))) = _
  rw [hΦ η ξ r hξ]
  refine ((t i).isSlice ξ₁ _).trans ?_
  show e' (u₁ ((O.vacuumIso (O.comp D E)).symm ((t i).M _))) = _
  rw [hM]
  exact (congrArg e' (hW₁ η ξ _ hξ).symm).trans
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e₁.hom_inv_id) _)

/-- The second order of the switch, followed by the associator and the expansion, is the second
unit of the expanded twist behind the quasi-identity. -/
theorem switchSecond_comp_associator
    (hb : ∀ n v, b (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      ((O.leftUnit D).sector.firstBimodule.right n).unop (b v))
    (hΦ : ∀ η ξ x, (∀ v, ξ.1 v = b (η.1 v)) → Φ (c.iso (c.product.tmul ξ x)) =
      (O.leftFusion D K).iso ((O.leftFusion D K).product.tmul η x))
    {p₂ : O.VacuumPresentation D E₂}
    {p₃ : O.VacuumPresentation (Defect.identity A) (O.comp D E₂)}
    {p₄ : O.VacuumPresentation (O.comp (Defect.identity A) D) E₂}
    {p₅ : O.VacuumPresentation (Defect.identity A) D}
    (hp : IsAssociativeTriple p₅ p₂ p₄ p₃)
    {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    {R : (O.vacuum D).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (Defect.identity A) D)).sector.space}
    (hR : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum D).sector.secondBimodule) U₀ p₅.product p₅.iso R)
    {a : (O.leftUnit D).sector.space →L[ℂ]
      (O.vacuum (O.comp (Defect.identity A) D)).sector.space}
    (hab : ∀ x, a (b x) = R x)
    (ha : IsBlackEndMap (O.leftUnit D).sector (O.vacuum (O.comp (Defect.identity A) D)).sector a)
    {u₂ : (O.standard (O.comp D E₂)).space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E₂)).sector.space}
    {v₃ : (O.standard (O.comp (Defect.identity A) (O.comp D E₂))).space ≃ₗᵢ[ℂ]
      (O.leftUnit (O.comp D E₂)).sector.space}
    (hv₃ : IsExpandedTwist O U₀ p₃ u₂ v₃)
    {e₂ : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E₂⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D E₂)⟩}
    (he₂ : SectorObj.upperFunctor.map e₂.hom = (O.compAssociator (Defect.identity A) D E₂).hom)
    (hW₂ : IsLeftIdentityExpansion p₂ b ((O.vacuumIso (O.comp D E₂)).symm.trans u₂)
      (SectorHom.toCLM e₂.hom))
    {k : (⟨A, C, _, _, O.vertical (O.whiskerLeft (O.comp (Defect.identity A) D) K)
        (O.whiskerRight (O.leftUnit D) E₂)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K))
        (O.leftUnit (O.comp D E₂))⟩}
    (hk : O.IsVerticalValue (whiskerCompositeLeft p₅ K).hom e₂.hom (SectorHom.toCLM k))
    {R₀ : (O.whiskerLeft D K).sector.space ≃ₗᵢ[ℂ]
      (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K)).sector.space}
    (hR₀ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.whiskerLeft D K).sector.secondBimodule) U₀
      (O.leftFusion (Defect.identity A) (O.whiskerLeft D K)).product
      (O.leftFusion (Defect.identity A) (O.whiskerLeft D K)).iso R₀)
    {Υ : (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K))
        (O.leftUnit (O.comp D E₂))).sector.space}
    (hΥ : IsSecondUnit
      (X := (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K)).sector.toBimodule)
      (Y := (O.leftUnit (O.comp D E₂)).sector.toBimodule) v₃
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K))
        (O.leftUnit (O.comp D E₂))).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K))
        (O.leftUnit (O.comp D E₂))).iso Υ)
    (v : Y.sector.space) :
    SectorHom.toCLM k (SectorHom.toCLM (switchSecond c p₄).hom v) = Υ (R₀ (Φ v)) := by
  obtain ⟨-, -, U, hU, hv⟩ := (exists_isInterchangeIso
    (O.leftFusion (O.comp (Defect.identity A) D) K) (O.rightFusion (O.leftUnit D) E₂)
    (exists_switchFusionSecond c).choose p₄).choose_spec
  obtain ⟨-, hcc'⟩ := (exists_switchFusionSecond c).choose_spec
  have ht := (O.exists_isTopUnit (O.leftUnit D)).choose_spec
  have hbu := (O.exists_isBottomUnit K).choose_spec
  let tH := (O.exists_isTopUnit (O.leftUnit D)).choose
  let bK := (O.exists_isBottomUnit K).choose
  have hpm : IsPairMap c (exists_switchFusionSecond c).choose (SectorHom.toCLM tH.inv)
      (SectorHom.toCLM bK.inv) (ContinuousLinearMap.id ℂ _) :=
    hcc'.isPairMap (congrArg DefectHom.src (map_inv_boundary _ hbu.1 hbu.2.1).1 :)
  have htH : CommutesFirst (O.leftUnit D).sector
      (O.vertical (O.vacuum (O.comp (Defect.identity A) D)) (O.leftUnit D)).sector
      (SectorHom.toCLM tH.inv) :=
    SectorHom.commutesFirst tH.inv (congrArg DefectHom.tgt (map_inv_boundary _ ht.1 ht.2.1).1 :)
  obtain ⟨t, ht', -⟩ := exists_test_resolution
    (cV := O.verticalFusion (O.vacuum (O.comp (Defect.identity A) D)) (O.leftUnit D))
    (cW := O.verticalFusion K (O.vacuum E₂))
    (cL := O.leftFusion (O.comp (Defect.identity A) D) K)
    (cL' := O.rightFusion (O.leftUnit D) E₂)
    (cX := O.verticalFusion (O.whiskerLeft (O.comp (Defect.identity A) D) K)
      (O.whiskerRight (O.leftUnit D) E₂))
    (cY := (exists_switchFusionSecond c).choose) (c₀ := p₄) B.isConformal
    (O.isBimoduleUnitary_vacuumIso _) (O.isBimoduleUnitary_vacuumIso E₂)
    (O.isBimoduleUnitary_vacuumIso _) (T := fun _ : PUnit.{1} => a)
    (T' := fun _ : PUnit.{1} => ContinuousLinearMap.id ℂ (O.vacuum E₂).sector.space)
    (fun _ => ha) (fun _ => isWhiteEndMap_id _)
  let s := t (⟨⟩, ⟨⟩)
  obtain ⟨(hsa : s.a = a), (hsb : s.b = _)⟩ := ht' (⟨⟩, ⟨⟩)
  obtain ⟨hw₁, hw₂, hA⟩ := (exists_whiskerCompositeLeft p₅ K).choose_spec
  let W₀ := whiskerCompositeLeft p₅ K
  let κ := O.compAssociator (Defect.identity A) D E₂
  have pre : ∀ ξ : (O.middle B).boundedVectors (O.leftUnit D).sector.firstBimodule,
      ∃ η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule,
        (∀ z, ξ.1 z = b (η.1 z)) ∧ ∀ z, s.a (ξ.1 z) = R (η.1 z) := fun ξ => by
    obtain ⟨η, hη⟩ : ∃ η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule,
        ∀ z, η.1 z = b.symm (ξ.1 z) :=
      exists_boundedVector_transfer (a := b.symm) (fun n z => b.injective <|
        (b.apply_symm_apply _).trans ((hb n _).trans (congrArg _ (b.apply_symm_apply z))).symm) ξ
    have hξ : ∀ z, ξ.1 z = b (η.1 z) := fun z =>
      (b.apply_symm_apply _).symm.trans (congrArg b (hη z).symm)
    exact ⟨η, hξ, fun z => (congrArg s.a (hξ z)).trans ((DFunLike.congr_fun hsa _).trans (hab _))⟩
  -- the test, on the fusion of the left identity with the sector
  have hP : SectorHom.toCLM W₀.hom ∘L s.P = (R₀ : (O.whiskerLeft D K).sector.space →L[ℂ]
      (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K)).sector.space) ∘L Φ := by
    refine c.ext_tmul fun ξ r => ?_
    obtain ⟨η, hξ, hη⟩ := pre ξ
    let ξ' := (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
      (X' := (O.vertical (O.vacuum (O.comp (Defect.identity A) D))
        (O.leftUnit D)).sector.firstBimodule) (SectorHom.toCLM tH.inv) htH ξ
    let θ := (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
      (X' := (O.vacuum (O.comp (Defect.identity A) D)).sector.firstBimodule) s.a s.commutesFirst ξ
    have hWb : IsSlice (O.verticalFusion K (O.vacuum E₂)) (O.vacuumIso E₂)
        (ContinuousLinearMap.id ℂ _) s.Wb := hsb ▸ s.isSlice_second
    have hPc : s.P (c.iso (c.product.tmul ξ r)) =
        (O.leftFusion (O.comp (Defect.identity A) D) K).iso
          ((O.leftFusion (O.comp (Defect.identity A) D) K).product.tmul θ r) :=
      (congrArg s.P (hpm.apply ξ ξ' r rfl)).trans
        ((s.isPairMap_slices.apply ξ' θ _ (ContinuousLinearMap.ext fun z =>
          (ht.slice_inv s.isSlice_first (ξ.1 z)).symm)).trans
            (congrArg (fun z => (O.leftFusion (O.comp (Defect.identity A) D) K).iso
              ((O.leftFusion (O.comp (Defect.identity A) D) K).product.tmul θ z))
              (hbu.slice_inv hWb r)))
    show SectorHom.toCLM W₀.hom (s.P (c.iso (c.product.tmul ξ r))) =
      R₀ (Φ (c.iso (c.product.tmul ξ r)))
    rw [hPc, hΦ η ξ r hξ]
    exact hA.apply_firstUnit hU₀ hR hR₀ η θ hη r
  -- the expansion, through the twist
  obtain ⟨Wc, hT⟩ := hk
  have hWc := hT.isCanonicalUnitary
  obtain ⟨R₃, hR₃, hval⟩ := hv₃
  have key : ∀ η, v₃ (Wc ((O.vacuumIso (O.comp (O.comp (Defect.identity A) D) E₂)).symm
      (s.M η))) = SectorHom.toCLM e₂.hom η := by
    refine DFunLike.congr_fun (f := (v₃ : _ →L[ℂ] (O.leftUnit (O.comp D E₂)).sector.space) ∘L
      (Wc : _ →L[ℂ] (O.standard (O.comp (Defect.identity A) (O.comp D E₂))).space) ∘L
      ((O.vacuumIso (O.comp (O.comp (Defect.identity A) D) E₂)).symm : _ →L[ℂ]
        (O.standard (O.comp (O.comp (Defect.identity A) D) E₂)).space) ∘L s.M)
      (g := SectorHom.toCLM e₂.hom) ((O.rightFusion (O.leftUnit D) E₂).ext_tmul fun ξ y => ?_)
    obtain ⟨η, hξ, hη⟩ := pre ξ
    let z := (O.vacuumIso (O.comp (O.comp (Defect.identity A) D) E₂)).symm
      (s.M ((O.rightFusion (O.leftUnit D) E₂).iso
        ((O.rightFusion (O.leftUnit D) E₂).product.tmul ξ y)))
    show v₃ (Wc z) = SectorHom.toCLM e₂.hom _
    rw [hW₂ η ξ y hξ]
    let θ := (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
      (X' := (O.vacuum (O.comp (Defect.identity A) D)).sector.firstBimodule) s.a s.commutesFirst ξ
    have hM : s.M ((O.rightFusion (O.leftUnit D) E₂).iso
        ((O.rightFusion (O.leftUnit D) E₂).product.tmul ξ y)) =
        p₄.iso (p₄.product.tmul θ y) :=
      (s.isPairMap.apply ξ θ y rfl).trans
        (congrArg (fun z => p₄.iso (p₄.product.tmul θ z)) (DFunLike.congr_fun hsb y))
    obtain ⟨W', hW', hv'⟩ := (O.isVacuumMap_vacuumFunctor
      (X := ⟨A, C, O.comp (O.comp (Defect.identity A) D) E₂⟩)
      (Y := ⟨A, C, O.comp (Defect.identity A) (O.comp D E₂)⟩) κ.hom).exists_isCanonicalUnitary
    rw [show (SectorHom.upper e₂.hom).hom BiInterval.standard =
        κ.hom.iso.hom BiInterval.standard from
      congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) he₂] at hWc
    obtain rfl := hW'.unique (κ.hom.iso.bijective BiInterval.standard) hWc
    refine (hval _ ((O.vacuumIso (O.comp D E₂)).symm (p₂.iso (p₂.product.tmul η y))) ?_).trans rfl
    rw [(O.vacuumIso (O.comp D E₂)).apply_symm_apply]
    refine (hv' z).symm.trans ?_
    refine (congrArg (SectorHom.toCLM (O.vacuumFunctor.map κ.hom))
      (((O.vacuumIso _).apply_symm_apply _).trans hM)).trans ?_
    exact hp.apply_firstUnit hU₀ hR hR₃ η θ hη y
  -- the associator is a first factor
  have hkQ : SectorHom.toCLM k =
      (Υ : (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K)).sector.space →L[ℂ] _) ∘L
        SectorHom.toCLM W₀.hom ∘L s.Q := by
    refine (O.verticalFusion (O.whiskerLeft (O.comp (Defect.identity A) D) K)
      (O.whiskerRight (O.leftUnit D) E₂)).ext_tmul fun θ η => ?_
    obtain ⟨θ', hθ'⟩ := hT.exists_boundedVector θ
    refine ((O.verticalFusion _ _).iso.symm_apply_eq.1 (hT.map_tmul θ θ' η hθ')).trans ?_
    refine Eq.trans ?_ ((congrArg (fun z => Υ (SectorHom.toCLM W₀.hom z)) (s.isSlice θ η)).trans
      (congrArg Υ (hθ' _).symm)).symm
    exact (congrArg (fun z => (O.verticalFusion _ _).iso
      ((O.verticalFusion _ _).product.tmul θ' z)) (key η).symm).trans (hΥ θ' _).symm
  refine (congrArg (SectorHom.toCLM k) (hv v)).trans ((DFunLike.congr_fun hkQ (U v)).trans ?_)
  exact congrArg Υ ((congrArg (SectorHom.toCLM W₀.hom) (hU s v)).trans (DFunLike.congr_fun hP v))

/-- **The switch with a left identity sector undoes the left pass** (the variant of [D3-21]): the
switch followed by the associator, the expansion and the pass of the whiskered sector is the
expansion. -/
theorem switchIso_comp_idExpansionLeft {f g : ℝ → ℝ} {hf : IsGapCollapse f}
    (hg : IsGapCollapse g) (hid : ∀ y, -(2 / 3) ≤ y → f y = y)
    (hid' : ∀ y, -(2 / 3) ≤ y → g y = y)
    {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
    (hU₀ : IsGapUnit f g (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hut : O.IsLeftTwist hf ut) {K : DefectSector E E₂}
    {p₁ : O.VacuumPresentation D E} {p₂ : O.VacuumPresentation D E₂}
    {p₃ : O.VacuumPresentation (Defect.identity A) (O.comp D E₂)}
    {p₄ : O.VacuumPresentation (O.comp (Defect.identity A) D) E₂}
    {p₅ : O.VacuumPresentation (Defect.identity A) D}
    (hp : IsAssociativeTriple p₅ p₂ p₄ p₃)
    {e₁ : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩}
    (he₁ : SectorObj.lowerFunctor.map e₁.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW₁ : IsLeftIdentityExpansion p₁ ((O.vacuumIso D).symm.trans (ut D))
      ((O.vacuumIso (O.comp D E)).symm.trans (ut (O.comp D E))) (SectorHom.toCLM e₁.hom))
    {e₂ : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E₂⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D E₂)⟩}
    (he₂ : SectorObj.upperFunctor.map e₂.hom = (O.compAssociator (Defect.identity A) D E₂).hom)
    (hW₂ : IsLeftIdentityExpansion p₂ ((O.vacuumIso D).symm.trans (ut D))
      ((O.vacuumIso (O.comp D E₂)).symm.trans (ut (O.comp D E₂))) (SectorHom.toCLM e₂.hom))
    {P} (hP : IsLeftPassIso O (O.whiskerLeft D K) U₀ p₃ (ut (O.comp D E)) (ut (O.comp D E₂)) P)
    {k₁ : (⟨A, C, _, _, O.vertical (O.whiskerLeft (O.comp (Defect.identity A) D) K)
        (O.whiskerRight (O.leftUnit D) E₂)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerLeft (Defect.identity A) (O.whiskerLeft D K))
        (O.leftUnit (O.comp D E₂))⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ = (O.compAssociator (Defect.identity A) D E).hom)
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, O.comp D E₂⟩ : DefectObj))
    (hk₁ : O.IsVerticalValue (whiskerCompositeLeft p₅ K).hom e₂.hom (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, O.vertical (O.whiskerRight (O.leftUnit D) E) (O.whiskerLeft D K)⟩ :
        SectorObj) ⟶ ⟨A, C, _, _, O.vertical (O.leftUnit (O.comp D E)) (O.whiskerLeft D K)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = (O.compAssociator (Defect.identity A) D E).hom)
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, O.comp D E₂⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue e₁.hom (SectorHom.id ⟨A, C, _, _, O.whiskerLeft D K⟩)
      (SectorHom.toCLM k₂)) :
    (switchIso (O.leftUnit D) K p₁ p₄).hom ≫ k₁ ≫ P.hom = k₂ := by
  obtain ⟨hP₁, hP₂, v₃, P', hv₃, hP', hPv⟩ := hP
  obtain ⟨R₀, Υ₁, Υ₂, hR₀, hΥ₁, hΥ₂, hP''⟩ := hP'
  obtain ⟨αD, hαD, hD, hD₁⟩ := hut D
  obtain ⟨-, -, -, hu₁⟩ := hut (O.comp D E)
  have hb : FieldTheoryResults.ConformalNets.IsLeftTwist O hf ((O.vacuumIso D).symm.trans (ut D)) :=
    isLeftTwist_of_standard hαD hD hD₁
  obtain ⟨R, a, hR, hab, ha⟩ := exists_blackEndMap_leftTwist hg hid hid' hU₀ p₅ hb
  let c := (exists_horizontalFusion_over (O.middle B)
    (O.fusion (O.comp (Defect.identity A) D) E) (O.fusion D E₂) (O.leftUnit D) K).choose_spec.some
  obtain ⟨T, hT⟩ := exists_fusionTransfer c (O.leftFusion D K)
    (b := LinearIsometryEquiv.refl ℂ K.sector.space) hb.comp_right (fun _ _ => rfl)
  rw [switchIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_comp_eq]
  obtain ⟨s₁, s₂, -⟩ := (exists_isInterchangeIso (O.leftFusion (O.comp (Defect.identity A) D) K)
    (O.rightFusion (O.leftUnit D) E₂) (exists_switchFusionSecond c).choose p₄).choose_spec
  obtain ⟨f₁, f₂, -⟩ := (exists_isInterchangeIso (O.rightFusion (O.leftUnit D) E)
    (O.leftFusion D K) (exists_switchFusionFirst c).choose p₁).choose_spec
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    refine (congrArg₂ (· ≫ ·) s₁ (congrArg₂ (· ≫ ·) hk₁u hP₁)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) f₁ hk₂u).symm)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    refine (congrArg₂ (· ≫ ·) s₂ (congrArg₂ (· ≫ ·) hk₁l hP₂)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) f₂ hk₂l).symm)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · let Φ := T.toContinuousLinearEquiv.toContinuousLinearMap
    show SectorHom.toCLM P.hom (SectorHom.toCLM k₁ (SectorHom.toCLM (switchSecond c p₄).hom v)) =
      SectorHom.toCLM k₂ (SectorHom.toCLM (switchFirst c p₁).hom v)
    rw [switchFirst_comp_idExpansion (Φ := Φ) hb.comp_right hT hu₁ he₁ hW₁ hk₂ hΥ₁,
      switchSecond_comp_associator (Φ := Φ) hb.comp_right hT hp hU₀.1 hR hab ha hv₃ he₂ hW₂ hk₁
        hR₀ hΥ₂, hPv]
    exact hP'' _

end Operations

end FieldTheoryResults.ConformalNets

end
