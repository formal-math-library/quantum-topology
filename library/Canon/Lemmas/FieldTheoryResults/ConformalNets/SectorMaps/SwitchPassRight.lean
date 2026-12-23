/-
The switch of a sector with a right identity sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchPass
import Canon.Lemmas.ConformalNet.MuIndexFinite

/-!
# The switch and the right pass

The switch of a sector with a right identity sector, followed by the right identity expansion, is
the associator and the expansion followed by the right identity pass of the whiskered sector. Both
sides are the whiskered sector seen through a first unit: with the twist of the right identity
taken away, the switch in one order is that first unit, and in the other order the second unit of
the twist expanded through the fused vacuum sectors, behind the quasi-identity.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchIso_comp_idExpansionRight`: the compatibility
  ([D3-21]).
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard)

/-- **A right twist behind the second unit of the gap** commutes with the upper half continued
over the gluing interval on the white side. -/
theorem exists_whiteEndMap_rightTwist {O : Operations} {B C : FiniteNet} {E : Defect B C}
    {c d : ℝ → ℝ} {hc : IsGapCollapse c} (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    {U₀ : (O.middle C).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity C)).sector.space}
    (hU₀ : IsGapUnitRight c d (O.middle C) U₀) (p : O.VacuumPresentation E (Defect.identity C))
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    (hb : IsRightTwist O hc b) :
    ∃ (R : (O.vacuum E).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum (O.comp E (Defect.identity C))).sector.space)
      (a : (O.rightUnit E).sector.space →L[ℂ]
        (O.vacuum (O.comp E (Defect.identity C))).sector.space),
      IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
          (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀ p.product p.iso R ∧
        (∀ x, a (b x) = R x) ∧
        IsWhiteEndMap (O.rightUnit E).sector (O.vacuum (O.comp E (Defect.identity C))).sector a :=
    by
  have hbl := hb.comp_left
  obtain ⟨α, hα, hu, -⟩ := hb
  obtain ⟨β, hβ⟩ := exists_isMirroredCollapseHom C.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion E (Defect.identity C)) hd
  obtain ⟨R, hR⟩ : ∃ R : (O.vacuum E).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp E (Defect.identity C))).sector.space,
      IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
        (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀ p.product p.iso R :=
    exists_isSecondUnit (X := (O.vacuum E).sector.firstBimodule) hU₀.1 p.product p.iso
  obtain ⟨q, -⟩ := rightQuasiIdentity_intertwines hc hd hid hid' hU₀
    (H := (O.vacuum E).sector) (C := p) hR hα hβ
  refine ⟨R, (R : (O.vacuum E).sector.space →L[ℂ]
    (O.vacuum (O.comp E (Defect.identity C))).sector.space) ∘L
      (b.symm : (O.rightUnit E).sector.space →L[ℂ] (O.vacuum E).sector.space), hR,
    fun x => congrArg R (b.symm_apply_apply x),
    fun z => comp_toWhiteEnd (O.comp E (Defect.identity C)).isDefect (fun x => ?_) (fun z => ?_) z⟩
  · refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨y, rfl⟩ := b.surjective r
    show R (b.symm ((O.rightUnit E).sector.upper _ isUpper_standard x (b y))) =
      (O.vacuum (O.comp E (Defect.identity C))).sector.upper _ isUpper_standard x
        (R (b.symm (b y)))
    rw [← hu x y, b.symm_apply_apply, b.symm_apply_apply]
    exact q x y
  · obtain ⟨n, rfl⟩ := B.net.map_surjective_of_inverse toGluingWhite
      (Interval.Emb.shift 1 (by norm_num [gluingInterval, gluingWhite])
        (by norm_num [gluingInterval, gluingWhite]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show ((t : ℝ) + 1) + -1 = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨y, rfl⟩ := b.surjective r
    show R (b.symm ((O.rightUnit E).sector.secondBimodule.left n (b y))) =
      (O.vacuum (O.comp E (Defect.identity C))).sector.white _ isWhite_gluingWhite
        (B.net.map toGluingWhite n) (R (b.symm (b y)))
    refine (congrArg R ((congrArg b.symm (hbl n y).symm).trans (b.symm_apply_apply _))).trans ?_
    rw [b.symm_apply_apply]
    have hrz : IsRealisedBy (O.fusion E (Defect.identity C)) (O.fusion E (Defect.identity C))
        (⟨O.middle C, p.product⟩ : Sector.Gluing (O.vacuum E).sector
          (O.vacuum (Defect.identity C)).sector)
        (O.vacuum (O.comp E (Defect.identity C))).sector p.iso := p.isHorizontalFusionUnitary.halves
    refine (hR.apply_first (a := (O.vacuum E).sector.white _ isWhite_gluingWhite
      (B.net.map toGluingWhite n)) (fun ξ => ?_) (fun ξ ξ' η e => ?_) y).symm
    · exact comp_mem_boundedVectors (⟨O.middle C, p.product⟩ : Sector.Gluing _ _)
        (fun m => (O.vacuum E).sector.white_black_comm isWhite_gluingWhite isBlack_gluingBlack
          _ _) ξ
    · exact hrz.white B.isConformal gluingWhite isWhite_gluingWhite
        (B.net.map toGluingWhite n) ξ ξ' η e

namespace Operations

variable {O : Operations} {A B C : FiniteNet} {D D₂ : Defect A B} {E : Defect B C}
  {H : DefectSector D D₂}
  {Y : DefectSector (O.comp D (O.comp E (Defect.identity C))) (O.comp D₂ E)}
  {c : HorizontalFusion (O.middle B) (O.fusion D (O.comp E (Defect.identity C))) (O.fusion D₂ E)
    H.sector (O.rightUnit E).sector Y.sector}
  {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
  {Φ : Y.sector.space →L[ℂ] (O.whiskerRight H E).sector.space}

/-- The second order of the switch, followed by the expansion, is a first unit. -/
theorem switchSecond_comp_idExpansion
    (hΦ : ∀ ξ x, Φ (c.iso (c.product.tmul ξ (b x))) =
      (O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ x))
    {p₁ : O.VacuumPresentation D E}
    {u₁ : (O.standard (O.comp D E)).space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    (hu₁ : ∀ y w, u₁ (((O.standard (O.comp D E)).right y).unop w) =
      ((O.rightUnit (O.comp D E)).sector.toBimodule.right y).unop (u₁ w))
    {e₁ : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩}
    (he₁ : SectorObj.lowerFunctor.map e₁.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW₁ : IsRightIdentityExpansion p₁ b ((O.vacuumIso (O.comp D E)).symm.trans u₁)
      (SectorHom.toCLM e₁.hom))
    {k : (⟨A, C, _, _, O.vertical (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E)⟩ :
        SectorObj) ⟶ ⟨A, C, _, _, O.vertical (O.rightUnit (O.comp D E)) (O.whiskerRight H E)⟩}
    (hk : O.IsVerticalValue e₁.hom (SectorHom.id ⟨A, C, _, _, O.whiskerRight H E⟩)
      (SectorHom.toCLM k))
    {Υ : (O.whiskerRight H E).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.rightUnit (O.comp D E)) (O.whiskerRight H E)).sector.space}
    (hΥ : IsFirstUnit (X := (O.rightUnit (O.comp D E)).sector.toBimodule)
      (Y := (O.whiskerRight H E).sector.toBimodule) u₁
      (O.verticalFusion (O.rightUnit (O.comp D E)) (O.whiskerRight H E)).product
      (O.verticalFusion (O.rightUnit (O.comp D E)) (O.whiskerRight H E)).iso Υ)
    (v : Y.sector.space) :
    SectorHom.toCLM k (SectorHom.toCLM (switchSecond c p₁).hom v) = Υ (Φ v) := by
  obtain ⟨-, -, U, hU, hv⟩ := (exists_isInterchangeIso (O.leftFusion D (O.rightUnit E))
    (O.rightFusion H E) (exists_switchFusionSecond c).choose p₁).choose_spec
  refine (congrArg (SectorHom.toCLM k) (hv v)).trans ?_
  obtain ⟨-, hcc'⟩ := (exists_switchFusionSecond c).choose_spec
  have ht := (O.exists_isTopUnit H).choose_spec
  have hbu := (O.exists_isBottomUnit (O.rightUnit E)).choose_spec
  let tH := (O.exists_isTopUnit H).choose
  let bK := (O.exists_isBottomUnit (O.rightUnit E)).choose
  have hp : IsPairMap c (exists_switchFusionSecond c).choose (SectorHom.toCLM tH.inv)
      (SectorHom.toCLM bK.inv) (ContinuousLinearMap.id ℂ _) :=
    hcc'.isPairMap (congrArg DefectHom.src (map_inv_boundary _ hbu.1 hbu.2.1).1 :)
  have htH : CommutesFirst H.sector (O.vertical (O.vacuum D) H).sector (SectorHom.toCLM tH.inv) :=
    SectorHom.commutesFirst tH.inv (congrArg DefectHom.tgt (map_inv_boundary _ ht.1 ht.2.1).1 :)
  -- the unit vector of the twist, seen before the expansion
  have hel : SectorObj.lowerFunctor.map e₁.inv = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) :=
    congrArg Iso.inv (Iso.ext he₁ : SectorObj.lowerFunctor.mapIso e₁ = Iso.refl _)
  let e' : (O.rightUnit (O.comp D E)).sector.space →L[ℂ]
      (O.whiskerLeft D (O.rightUnit E)).sector.space := SectorHom.toCLM e₁.inv
  let ξ₁ := (O.standard (O.comp D E)).boundedVectorsComp
    (X := (O.rightUnit (O.comp D E)).sector.toBimodule)
    (X' := (O.whiskerLeft D (O.rightUnit E)).sector.toBimodule) e'
    (fun n => (SectorHom.comm_right e₁.inv n).trans (congrArg
      (fun z => ((O.whiskerLeft D (O.rightUnit E)).sector.toBimodule.right z).unop ∘L e')
      (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard n) hel :)))
    (unitVector u₁ hu₁)
  let F := O.verticalFusion (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E)
  let G := O.verticalFusion (O.rightUnit (O.comp D E)) (O.whiskerRight H E)
  let w : (O.whiskerRight H E).sector.space →L[ℂ]
      (O.vertical (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E)).sector.space :=
    (F.iso : F.product.toBimodule.space →L[ℂ]
      (O.vertical (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E)).sector.space) ∘L
      F.product.creation ξ₁
  suffices hUw : U v = w (Φ v) by
    obtain ⟨W, hT⟩ := hk
    obtain rfl : W = LinearIsometryEquiv.refl ℂ _ :=
      hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
    rw [hUw]
    refine (G.iso.symm_apply_eq.1 (hT.map_tmul ξ₁ (unitVector u₁ hu₁) (Φ v) fun z => ?_)).trans
      (hΥ.apply hu₁ _).symm
    exact (DFunLike.congr_fun (congrArg SectorHom.toCLM e₁.inv_hom_id) (u₁ z)).symm
  obtain ⟨ι, T, hT, hTu⟩ := exists_resolution_blackEnd H.sector (O.isVacuum_vacuum D)
    B.isConformal D.isDefect isUpper_toBlackEnd_standard
  obtain ⟨t, ht', hres⟩ := exists_test_resolution (cV := O.verticalFusion (O.vacuum D) H)
    (cW := O.verticalFusion (O.rightUnit E) (O.vacuum E))
    (cL := O.leftFusion D (O.rightUnit E)) (cL' := O.rightFusion H E)
    (cX := O.verticalFusion (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E))
    (cY := (exists_switchFusionSecond c).choose) (c₀ := p₁) B.isConformal
    (O.isBimoduleUnitary_vacuumIso D) (O.isBimoduleUnitary_vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso _) (T := T)
    (T' := fun _ : PUnit.{1} => ContinuousLinearMap.id ℂ (O.vacuum E).sector.space)
    hTu (fun _ => isWhiteEndMap_id _)
  refine (hres hT isResolution_one).2.ext fun i => ?_
  refine (hU (t i) v).trans (DFunLike.congr_fun (f := (t i).P)
    (g := (t i).Q ∘L w ∘L Φ) (c.ext_tmul fun ξ r => ?_) v)
  obtain ⟨x, rfl⟩ := b.surjective r
  let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
    (X' := (O.vertical (O.vacuum D) H).sector.firstBimodule) (SectorHom.toCLM tH.inv) htH ξ
  let ξa := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
    (X' := (O.vacuum D).sector.firstBimodule) (t i).a (t i).commutesFirst ξ
  have hWb : IsSlice (O.verticalFusion (O.rightUnit E) (O.vacuum E)) (O.vacuumIso E)
      (ContinuousLinearMap.id ℂ _) (t i).Wb := (ht' i).2 ▸ (t i).isSlice_second
  have hP : (t i).P (c.iso (c.product.tmul ξ (b x))) = (O.leftFusion D (O.rightUnit E)).iso
      ((O.leftFusion D (O.rightUnit E)).product.tmul ξa (b x)) :=
    (congrArg (t i).P (hp.apply ξ ξ' (b x) rfl)).trans
      (((t i).isPairMap_slices.apply ξ' ξa _ (ContinuousLinearMap.ext fun z =>
        (ht.slice_inv (t i).isSlice_first (ξ.1 z)).symm)).trans
          (congrArg (fun z => (O.leftFusion D (O.rightUnit E)).iso
            ((O.leftFusion D (O.rightUnit E)).product.tmul ξa z)) (hbu.slice_inv hWb (b x))))
  have hM : (t i).M ((O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ x)) =
      p₁.iso (p₁.product.tmul ξa x) :=
    ((t i).isPairMap.apply ξ ξa x rfl).trans
      (congrArg (fun f => p₁.iso (p₁.product.tmul ξa (f x))) (ht' i).2)
  refine hP.trans (Eq.symm ?_)
  show (t i).Q (w (Φ (c.iso (c.product.tmul ξ (b x))))) = _
  rw [hΦ]
  refine ((t i).isSlice ξ₁ _).trans ?_
  show e' (u₁ ((O.vacuumIso (O.comp D E)).symm ((t i).M _))) = _
  rw [hM]
  exact (congrArg e' (hW₁ ξa x).symm).trans
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e₁.hom_inv_id) _)

/-- The first order of the switch, followed by the associator and the expansion, is the second
unit of the expanded twist behind the quasi-identity. -/
theorem switchFirst_comp_associator
    (hΦ : ∀ ξ x, Φ (c.iso (c.product.tmul ξ (b x))) =
      (O.rightFusion H E).iso ((O.rightFusion H E).product.tmul ξ x))
    {p₂ : O.VacuumPresentation D₂ E}
    {p₃ : O.VacuumPresentation (O.comp D₂ E) (Defect.identity C)}
    {p₄ : O.VacuumPresentation D₂ (O.comp E (Defect.identity C))}
    {p₅ : O.VacuumPresentation E (Defect.identity C)}
    (hp : IsAssociativeTriple p₂ p₅ p₃ p₄)
    {U₀ : (O.middle C).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity C)).sector.space}
    {R : (O.vacuum E).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp E (Defect.identity C))).sector.space}
    (hR : IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀ p₅.product p₅.iso R)
    {a : (O.rightUnit E).sector.space →L[ℂ]
      (O.vacuum (O.comp E (Defect.identity C))).sector.space}
    (hab : ∀ x, a (b x) = R x)
    (ha : IsWhiteEndMap (O.rightUnit E).sector (O.vacuum (O.comp E (Defect.identity C))).sector a)
    {u₂ : (O.standard (O.comp D₂ E)).space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D₂ E)).sector.space}
    {v₃ : (O.standard (O.comp (O.comp D₂ E) (Defect.identity C))).space ≃ₗᵢ[ℂ]
      (O.rightUnit (O.comp D₂ E)).sector.space}
    (hv₃ : IsRightExpandedTwist O U₀ p₃ u₂ v₃)
    {e₂ : (⟨A, C, _, _, O.whiskerLeft D₂ (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp D₂ E)⟩}
    (he₂ : SectorObj.upperFunctor.map e₂.hom = (O.compAssociator D₂ E (Defect.identity C)).inv)
    (hW₂ : IsRightIdentityExpansion p₂ b ((O.vacuumIso (O.comp D₂ E)).symm.trans u₂)
      (SectorHom.toCLM e₂.hom))
    {k : (⟨A, C, _, _, O.vertical (O.whiskerRight H (O.comp E (Defect.identity C)))
        (O.whiskerLeft D₂ (O.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerRight (O.whiskerRight H E) (Defect.identity C))
        (O.rightUnit (O.comp D₂ E))⟩}
    (hk : O.IsVerticalValue (whiskerCompositeRight H p₅).inv e₂.hom (SectorHom.toCLM k))
    {R₀ : (O.whiskerRight H E).sector.space ≃ₗᵢ[ℂ]
      (O.whiskerRight (O.whiskerRight H E) (Defect.identity C)).sector.space}
    (hR₀ : IsSecondUnit (X := (O.whiskerRight H E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀
      (O.rightFusion (O.whiskerRight H E) (Defect.identity C)).product
      (O.rightFusion (O.whiskerRight H E) (Defect.identity C)).iso R₀)
    {Υ : (O.whiskerRight (O.whiskerRight H E) (Defect.identity C)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.whiskerRight (O.whiskerRight H E) (Defect.identity C))
        (O.rightUnit (O.comp D₂ E))).sector.space}
    (hΥ : IsSecondUnit
      (X := (O.whiskerRight (O.whiskerRight H E) (Defect.identity C)).sector.toBimodule)
      (Y := (O.rightUnit (O.comp D₂ E)).sector.toBimodule) v₃
      (O.verticalFusion (O.whiskerRight (O.whiskerRight H E) (Defect.identity C))
        (O.rightUnit (O.comp D₂ E))).product
      (O.verticalFusion (O.whiskerRight (O.whiskerRight H E) (Defect.identity C))
        (O.rightUnit (O.comp D₂ E))).iso Υ)
    (v : Y.sector.space) :
    SectorHom.toCLM k (SectorHom.toCLM (switchFirst c p₄).hom v) = Υ (R₀ (Φ v)) := by
  obtain ⟨-, -, U, hU, hv⟩ := (exists_isInterchangeIso
    (O.rightFusion H (O.comp E (Defect.identity C))) (O.leftFusion D₂ (O.rightUnit E))
    (exists_switchFusionFirst c).choose p₄).choose_spec
  obtain ⟨-, hcc'⟩ := (exists_switchFusionFirst c).choose_spec
  have hbu := (O.exists_isBottomUnit H).choose_spec
  have ht := (O.exists_isTopUnit (O.rightUnit E)).choose_spec
  let bH := (O.exists_isBottomUnit H).choose
  let tK := (O.exists_isTopUnit (O.rightUnit E)).choose
  have hpm : IsPairMap c (exists_switchFusionFirst c).choose (SectorHom.toCLM bH.inv)
      (SectorHom.toCLM tK.inv) (ContinuousLinearMap.id ℂ _) :=
    hcc'.isPairMap (congrArg DefectHom.src (map_inv_boundary _ ht.1 ht.2.1).1 :)
  have hbH : CommutesFirst H.sector (O.vertical H (O.vacuum D₂)).sector
      (SectorHom.toCLM bH.inv) :=
    SectorHom.commutesFirst bH.inv (congrArg DefectHom.tgt (map_inv_boundary _ hbu.1 hbu.2.1).1 :)
  obtain ⟨t, ht', -⟩ := exists_test_resolution (cV := O.verticalFusion H (O.vacuum D₂))
    (cW := O.verticalFusion (O.vacuum (O.comp E (Defect.identity C))) (O.rightUnit E))
    (cL := O.rightFusion H (O.comp E (Defect.identity C)))
    (cL' := O.leftFusion D₂ (O.rightUnit E))
    (cX := O.verticalFusion (O.whiskerRight H (O.comp E (Defect.identity C)))
      (O.whiskerLeft D₂ (O.rightUnit E)))
    (cY := (exists_switchFusionFirst c).choose) (c₀ := p₄) B.isConformal
    (O.isBimoduleUnitary_vacuumIso D₂) (O.isBimoduleUnitary_vacuumIso _)
    (O.isBimoduleUnitary_vacuumIso _)
    (T := fun _ : PUnit.{1} => ContinuousLinearMap.id ℂ (O.vacuum D₂).sector.space)
    (T' := fun _ : PUnit.{1} => a) (fun _ => isBlackEndMap_id _) (fun _ => ha)
  let s := t (⟨⟩, ⟨⟩)
  obtain ⟨(hsa : s.a = _), (hsb : s.b = a)⟩ := ht' (⟨⟩, ⟨⟩)
  obtain ⟨hw₁, hw₂, hA⟩ := (exists_whiskerCompositeRight H p₅).choose_spec
  let W₀ := whiskerCompositeRight H p₅
  have hAA : ∀ z, SectorHom.toCLM W₀.inv (SectorHom.toCLM W₀.hom z) = z := fun z =>
    DFunLike.congr_fun (congrArg SectorHom.toCLM W₀.hom_inv_id) z
  let κ := O.compAssociator D₂ E (Defect.identity C)
  -- the test, on the fusion of the sector with the right identity
  have hP : s.P = SectorHom.toCLM W₀.hom ∘L (R₀ : (O.whiskerRight H E).sector.space →L[ℂ]
      (O.whiskerRight (O.whiskerRight H E) (Defect.identity C)).sector.space) ∘L Φ := by
    refine c.ext_tmul fun ξ r => ?_
    obtain ⟨x, rfl⟩ := b.surjective r
    let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
      (X' := (O.vertical H (O.vacuum D₂)).sector.firstBimodule) (SectorHom.toCLM bH.inv) hbH ξ
    have hVa : IsSlice (O.verticalFusion H (O.vacuum D₂)) (O.vacuumIso D₂)
        (ContinuousLinearMap.id ℂ _) s.Va := hsa ▸ s.isSlice_first
    refine ((congrArg s.P (hpm.apply ξ ξ' (b x) rfl)).trans
      (s.isPairMap_slices.apply ξ' ξ _ (ContinuousLinearMap.ext fun z =>
        (hbu.slice_inv hVa (ξ.1 z)).symm))).trans ?_
    show _ = SectorHom.toCLM W₀.hom (R₀ (Φ (c.iso (c.product.tmul ξ (b x)))))
    rw [hΦ]
    refine Eq.trans ?_ (hA.apply_secondUnit hR₀ hR ξ x).symm
    refine congrArg (fun z => (O.rightFusion H (O.comp E (Defect.identity C))).iso
      ((O.rightFusion H (O.comp E (Defect.identity C))).product.tmul ξ z)) ?_
    exact (ht.slice_inv s.isSlice_second (b x)).trans
      ((DFunLike.congr_fun hsb (b x)).trans (hab x))
  -- the expansion, through the twist
  obtain ⟨Wc, hT⟩ := hk
  have hWc := hT.isCanonicalUnitary
  obtain ⟨R₃, hR₃, hval⟩ := hv₃
  have key : ∀ η, v₃ (Wc ((O.vacuumIso (O.comp D₂ (O.comp E (Defect.identity C)))).symm
      (s.M η))) = SectorHom.toCLM e₂.hom η := by
    refine DFunLike.congr_fun (f := (v₃ : _ →L[ℂ] (O.rightUnit (O.comp D₂ E)).sector.space) ∘L
      (Wc : _ →L[ℂ] (O.standard (O.comp (O.comp D₂ E) (Defect.identity C))).space) ∘L
      ((O.vacuumIso (O.comp D₂ (O.comp E (Defect.identity C)))).symm : _ →L[ℂ]
        (O.standard (O.comp D₂ (O.comp E (Defect.identity C)))).space) ∘L s.M)
      (g := SectorHom.toCLM e₂.hom) ((O.leftFusion D₂ (O.rightUnit E)).ext_tmul fun ξ r => ?_)
    obtain ⟨y, rfl⟩ := b.surjective r
    let z := (O.vacuumIso (O.comp D₂ (O.comp E (Defect.identity C)))).symm
      (s.M ((O.leftFusion D₂ (O.rightUnit E)).iso
        ((O.leftFusion D₂ (O.rightUnit E)).product.tmul ξ (b y))))
    show v₃ (Wc z) = SectorHom.toCLM e₂.hom _
    rw [hW₂ ξ y]
    have hM : s.M ((O.leftFusion D₂ (O.rightUnit E)).iso
        ((O.leftFusion D₂ (O.rightUnit E)).product.tmul ξ (b y))) =
        SectorHom.toCLM (O.vacuumFunctor.map κ.hom) (R₃ (p₂.iso (p₂.product.tmul ξ y))) := by
      refine (s.isPairMap.apply ξ ξ (b y) (by rw [hsa]; rfl)).trans ?_
      refine Eq.trans ?_ (hp.apply_secondUnit hR₃ hR ξ y).symm
      exact congrArg (fun z => p₄.iso (p₄.product.tmul ξ z))
        ((DFunLike.congr_fun hsb (b y)).trans (hab y))
    obtain ⟨W', hW', hv'⟩ := (O.isVacuumMap_vacuumFunctor
      (X := ⟨A, C, O.comp D₂ (O.comp E (Defect.identity C))⟩)
      (Y := ⟨A, C, O.comp (O.comp D₂ E) (Defect.identity C)⟩) κ.inv).exists_isCanonicalUnitary
    rw [show (SectorHom.upper e₂.hom).hom BiInterval.standard =
        κ.inv.iso.hom BiInterval.standard from
      congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) he₂] at hWc
    obtain rfl := hW'.unique (κ.inv.iso.bijective BiInterval.standard) hWc
    refine (hval _ ((O.vacuumIso (O.comp D₂ E)).symm (p₂.iso (p₂.product.tmul ξ y))) ?_).trans rfl
    rw [(O.vacuumIso (O.comp D₂ E)).apply_symm_apply]
    refine (hv' z).symm.trans ?_
    refine (congrArg (SectorHom.toCLM (O.vacuumFunctor.map κ.inv))
      (((O.vacuumIso _).apply_symm_apply _).trans hM)).trans ?_
    refine DFunLike.congr_fun (congrArg SectorHom.toCLM (show
      O.vacuumFunctor.map κ.hom ≫ O.vacuumFunctor.map κ.inv = 𝟙 _ by
        rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id])) _
  -- the associator is a first factor
  have hkQ : SectorHom.toCLM k =
      (Υ : (O.whiskerRight (O.whiskerRight H E) (Defect.identity C)).sector.space →L[ℂ] _) ∘L
        SectorHom.toCLM W₀.inv ∘L s.Q := by
    refine (O.verticalFusion (O.whiskerRight H (O.comp E (Defect.identity C)))
      (O.whiskerLeft D₂ (O.rightUnit E))).ext_tmul fun θ η => ?_
    obtain ⟨θ', hθ'⟩ := hT.exists_boundedVector θ
    refine ((O.verticalFusion _ _).iso.symm_apply_eq.1 (hT.map_tmul θ θ' η hθ')).trans ?_
    refine Eq.trans ?_ ((congrArg (fun z => Υ (SectorHom.toCLM W₀.inv z)) (s.isSlice θ η)).trans
      (congrArg Υ (hθ' _).symm)).symm
    exact (congrArg (fun z => (O.verticalFusion _ _).iso
      ((O.verticalFusion _ _).product.tmul θ' z)) (key η).symm).trans (hΥ θ' _).symm
  refine (congrArg (SectorHom.toCLM k) (hv v)).trans ((DFunLike.congr_fun hkQ (U v)).trans ?_)
  exact congrArg Υ ((congrArg (SectorHom.toCLM W₀.inv)
    ((hU s v).trans (DFunLike.congr_fun hP v))).trans (hAA _))

/-- **The switch with a right identity sector is the right pass** ([D3-21]): the switch followed
by the expansion is the associator and the expansion followed by the pass of the whiskered
sector. -/
theorem switchIso_comp_idExpansionRight {f g : ℝ → ℝ} {hf : IsGapCollapse f}
    (hg : IsGapCollapse g) (hid : ∀ y, -(2 / 3) ≤ y → f y = y)
    (hid' : ∀ y, -(2 / 3) ≤ y → g y = y)
    {U₀ : (O.middle C).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity C)).sector.space}
    (hU₀ : IsGapUnitRight f g (O.middle C) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hut : O.IsRightTwist hf ut) {H : DefectSector D D₂}
    {p₁ : O.VacuumPresentation D E} {p₂ : O.VacuumPresentation D₂ E}
    {p₃ : O.VacuumPresentation (O.comp D₂ E) (Defect.identity C)}
    {p₄ : O.VacuumPresentation D₂ (O.comp E (Defect.identity C))}
    {p₅ : O.VacuumPresentation E (Defect.identity C)}
    (hp : IsAssociativeTriple p₂ p₅ p₃ p₄)
    {e₁ : (⟨A, C, _, _, O.whiskerLeft D (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp D E)⟩}
    (he₁ : SectorObj.lowerFunctor.map e₁.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW₁ : IsRightIdentityExpansion p₁ ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp D E)).symm.trans (ut (O.comp D E))) (SectorHom.toCLM e₁.hom))
    {e₂ : (⟨A, C, _, _, O.whiskerLeft D₂ (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp D₂ E)⟩}
    (he₂ : SectorObj.upperFunctor.map e₂.hom = (O.compAssociator D₂ E (Defect.identity C)).inv)
    (hW₂ : IsRightIdentityExpansion p₂ ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp D₂ E)).symm.trans (ut (O.comp D₂ E))) (SectorHom.toCLM e₂.hom))
    {P} (hP : IsRightPassIso O (O.whiskerRight H E) U₀ p₃ (ut (O.comp D E)) (ut (O.comp D₂ E)) P)
    {k₁ : (⟨A, C, _, _, O.vertical (O.whiskerRight H (O.comp E (Defect.identity C)))
        (O.whiskerLeft D₂ (O.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerRight (O.whiskerRight H E) (Defect.identity C))
        (O.rightUnit (O.comp D₂ E))⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ = (O.compAssociator D E (Defect.identity C)).inv)
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, O.comp D₂ E⟩ : DefectObj))
    (hk₁ : O.IsVerticalValue (whiskerCompositeRight H p₅).inv e₂.hom (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, O.vertical (O.whiskerLeft D (O.rightUnit E)) (O.whiskerRight H E)⟩ :
        SectorObj) ⟶ ⟨A, C, _, _, O.vertical (O.rightUnit (O.comp D E)) (O.whiskerRight H E)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = (O.compAssociator D E (Defect.identity C)).inv)
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, O.comp D₂ E⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue e₁.hom (SectorHom.id ⟨A, C, _, _, O.whiskerRight H E⟩)
      (SectorHom.toCLM k₂)) :
    (switchIso H (O.rightUnit E) p₄ p₁).hom ≫ k₂ = k₁ ≫ P.hom := by
  obtain ⟨hP₁, hP₂, v₃, P', hv₃, hP', hPv⟩ := hP
  obtain ⟨R₀, Υ₁, Υ₂, hR₀, hΥ₁, hΥ₂, hP''⟩ := hP'
  obtain ⟨αE, hαE, hE, hE₁⟩ := hut E
  obtain ⟨-, -, -, hu₁⟩ := hut (O.comp D E)
  have hb : FieldTheoryResults.ConformalNets.IsRightTwist O hf ((O.vacuumIso E).symm.trans (ut E)) :=
    isRightTwist_of_standard hαE hE hE₁
  obtain ⟨R, a, hR, hab, ha⟩ := exists_whiteEndMap_rightTwist hg hid hid' hU₀ p₅ hb
  let c := (exists_horizontalFusion_over (O.middle B)
    (O.fusion D (O.comp E (Defect.identity C))) (O.fusion D₂ E) H (O.rightUnit E)).choose_spec.some
  obtain ⟨T, hT⟩ := exists_fusionTransfer c (O.rightFusion H E)
    (a := LinearIsometryEquiv.refl ℂ H.sector.space) (fun _ _ => rfl) hb.comp_left
  rw [switchIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_comp_eq]
  obtain ⟨s₁, s₂, -⟩ := (exists_isInterchangeIso (O.leftFusion D (O.rightUnit E))
    (O.rightFusion H E) (exists_switchFusionSecond c).choose p₁).choose_spec
  obtain ⟨f₁, f₂, -⟩ := (exists_isInterchangeIso
    (O.rightFusion H (O.comp E (Defect.identity C))) (O.leftFusion D₂ (O.rightUnit E))
    (exists_switchFusionFirst c).choose p₄).choose_spec
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    refine (congrArg₂ (· ≫ ·) s₁ hk₂u).trans
      ((congrArg₂ (· ≫ ·) f₁ (congrArg₂ (· ≫ ·) hk₁u hP₁)).trans ?_).symm
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    refine (congrArg₂ (· ≫ ·) s₂ hk₂l).trans
      ((congrArg₂ (· ≫ ·) f₂ (congrArg₂ (· ≫ ·) hk₁l hP₂)).trans ?_).symm
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · let Φ := T.toContinuousLinearEquiv.toContinuousLinearMap
    have hΦ := fun ξ x => hT ξ ξ x fun _ => rfl
    show SectorHom.toCLM k₂ (SectorHom.toCLM (switchSecond c p₁).hom v) =
      SectorHom.toCLM P.hom (SectorHom.toCLM k₁ (SectorHom.toCLM (switchFirst c p₄).hom v))
    rw [switchSecond_comp_idExpansion (Φ := Φ) hΦ hu₁ he₁ hW₁ hk₂ hΥ₁,
      switchFirst_comp_associator (Φ := Φ) hΦ hp hR hab ha hv₃ he₂ hW₂ hk₁ hR₀ hΥ₂, hPv]
    exact (hP'' _).symm

end Operations

end FieldTheoryResults.ConformalNets

end
