/-
Whiskers of the left identity pass.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.DewhiskerTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion

/-!
# Whiskers of the left identity pass

The left pass whiskered on the right is the left pass of the whisker, through the dewhiskers, the
associator of the whiskers and the expansions of the identity sectors. Both passes are composites
of units, so each side is computed on fused vectors.

## Main results

* `FieldTheoryResults.ConformalNets.IsFirstUnit.comp_gluingBlack`: a first unit and the gluing interval.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.whiskerRight`: the whiskered pass.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A morphism of sectors intertwines the lower halves over its lower boundary. -/
theorem SectorHom.comm_right_of_map {H K : SectorObj} (f : H ⟶ K)
    {g : SectorObj.lowerFunctor.obj H ⟶ SectorObj.lowerFunctor.obj K}
    (hg : SectorObj.lowerFunctor.map f = g) (y : (H.lower.net.alg standard).Elements) :
    SectorHom.toCLM f ∘L (H.sector.sector.toBimodule.right y).unop =
      (K.sector.sector.toBimodule.right (g.iso.hom standard y)).unop ∘L SectorHom.toCLM f := by
  subst hg
  exact SectorHom.comm_right f y

/-- A first unit of a horizontal fusion respects the gluing interval on the black side. -/
theorem IsFirstUnit.comp_gluingBlack {A B C : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
    {F₁ F₂ : Defect A C} {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net}
    {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {S : StandardForm (B.net.alg gluingInterval).alg} {H : DefectSector D₁ E₁}
    {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
    {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {U : S.space ≃ₗᵢ[ℂ] H.sector.space}
    (hU : ∀ y w, U ((S.right y).unop w) = (H.sector.firstBimodule.right y).unop (U w))
    {Q : K.sector.space ≃ₗᵢ[ℂ] L.sector.space}
    (hQ : IsFirstUnit (X := H.sector.firstBimodule) (Y := K.sector.secondBimodule) U c.product
      c.iso Q) (n : (C.net.alg gluingInterval).Elements) (η : K.sector.space) :
    Q ((K.sector.firstBimodule.right n).unop η) =
      (L.sector.firstBimodule.right n).unop (Q η) := by
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L.sector c.iso := c.isHorizontalFusionUnitary.halves
  exact (hQ.apply_second (b := (K.sector.firstBimodule.right n).unop)
    (T := (L.sector.firstBimodule.right n).unop) hU
    (fun ξ η => hr.black C.isConformal gluingBlack isBlack_gluingBlack
      (C.net.map toGluingBlack n) ξ η) η).symm

variable {O : Operations} {A B C : FiniteNet} {c d : ℝ → ℝ} {hc : IsGapCollapse c}
  {D E : Defect A B} {F : Defect B C}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}

/-- The upper identity, fused with a sector below it, respects the gluing interval on the black
side. -/
theorem IsFirstUnit.comp_gluingBlack_leftUnit {α : NormalStarAlgHom
      ((O.comp (Defect.identity A) D).net.alg standard).alg (D.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.leftUnit D).sector.toBimodule.left x (u w))
    (hu₁ : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    {H : DefectSector D E} {Υ}
    (hΥ : IsFirstUnit (X := (O.leftUnit D).sector.toBimodule) (Y := H.sector.toBimodule) u
      (O.verticalFusion (O.leftUnit D) H).product (O.verticalFusion (O.leftUnit D) H).iso Υ)
    (n : (B.net.alg gluingInterval).Elements) (η : H.sector.space) :
    Υ ((H.sector.firstBimodule.right n).unop η) =
      ((O.vertical (O.leftUnit D) H).sector.firstBimodule.right n).unop (Υ η) := by
  have hj := (O.verticalFusion (O.leftUnit D) H).isBimoduleUnitary
  refine DFunLike.congr_fun (commutesFirst_of_collapse hα
    (H₀ := H) (K₀ := O.vertical (O.leftUnit D) H)
    Υ.toContinuousLinearEquiv.toContinuousLinearMap
    (fun x => ContinuousLinearMap.ext fun a => (hΥ.intertwines hu₁ hj (hu x) a).1)
    (fun y => ContinuousLinearMap.ext fun a => ?_) n) η
  show Υ (H.sector.lower _ isLower_standard_reverse y a) =
    (O.vertical (O.leftUnit D) H).sector.lower _ isLower_standard_reverse y (Υ a)
  rw [Operations.lower_eq_right H y, Operations.lower_eq_right (O.vertical (O.leftUnit D) H) y]
  exact (hΥ.intertwines hu₁ hj (hu 1) a).2 _

/-- An expanded twist, read on the vacuum sector of the composite, respects the upper half and the
gluing interval on the black side. -/
theorem IsExpandedTwist.exists_vacuumTwist (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) {p : O.VacuumPresentation (Defect.identity A) E} {v}
    (hv : IsExpandedTwist O U₀ p (ut E) v) {Qp}
    (hQp : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ p.product p.iso Qp) :
    ∃ b : (O.vacuum (O.comp (Defect.identity A) E)).sector.space ≃ₗᵢ[ℂ]
        (O.leftUnit E).sector.space,
      (O.vacuumIso (O.comp (Defect.identity A) E)).trans b = v ∧
      (∀ η, b (Qp η) = (O.vacuumIso E).symm.trans (ut E) η) ∧
      (∀ n y, b (((O.vacuum (O.comp (Defect.identity A) E)).sector.firstBimodule.right n).unop y) =
        ((O.leftUnit E).sector.firstBimodule.right n).unop (b y)) ∧
      ∀ x y, b ((O.vacuum (O.comp (Defect.identity A) E)).sector.upper _ isUpper_standard x y) =
        (O.leftUnit E).sector.upper _ isUpper_standard x (b y) := by
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  have hvl := IsExpandedTwist.left_rep hd hid hid' hU₀ hu hv
  obtain ⟨Q, hQ, hvQ⟩ := hv
  obtain rfl := hQ.unique hQp hU₀.1
  let a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space :=
    (O.vacuumIso E).symm.trans (ut E)
  have ha : IsLeftTwist O hc a := isLeftTwist_of_standard hαE hE hE₁
  let b : (O.vacuum (O.comp (Defect.identity A) E)).sector.space ≃ₗᵢ[ℂ]
      (O.leftUnit E).sector.space := Q.symm.trans a
  have hbQ : ∀ η, b (Q η) = a η := fun η => congrArg a (Q.symm_apply_apply η)
  have hbv : ∀ w, b (O.vacuumIso (O.comp (Defect.identity A) E) w) = v w := fun w => by
    obtain ⟨η, hη⟩ := Q.surjective (O.vacuumIso (O.comp (Defect.identity A) E) w)
    obtain ⟨η, rfl⟩ := (O.vacuumIso E).surjective η
    rw [← hη, hvQ w η hη.symm]
    exact (hbQ _).trans (congrArg (ut E) ((O.vacuumIso E).symm_apply_apply η))
  refine ⟨b, LinearIsometryEquiv.ext hbv, hbQ, fun n y => ?_, fun x y => ?_⟩
  · obtain ⟨η, rfl⟩ := Q.surjective y
    exact (congrArg b (hQ.comp_gluingBlack hU₀.1 n η).symm).trans
      ((hbQ _).trans ((ha.comp_right n η).trans
        (congrArg (((O.leftUnit E).sector.firstBimodule.right n).unop) (hbQ η)).symm))
  · obtain ⟨w, rfl⟩ := (O.vacuumIso (O.comp (Defect.identity A) E)).surjective y
    exact (congrArg b ((O.isBimoduleUnitary_vacuumIso _).1 x w).symm).trans
      ((hbv _).trans ((hvl x w).trans
        (congrArg ((O.leftUnit E).sector.upper _ isUpper_standard x) (hbv w)).symm))

/-- **The expansion of the lower identity carries the transferred twist to the expanded twist.** -/
theorem IsLeftIdentityExpansion.apply_transfer (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {cEF : O.VacuumPresentation E F} {pE : O.VacuumPresentation (Defect.identity A) E}
    {c₁ : O.VacuumPresentation (O.comp (Defect.identity A) E) F}
    {p' : O.VacuumPresentation (Defect.identity A) (O.comp E F)}
    (hT : Operations.IsAssociativeTriple pE cEF c₁ p') {Qp}
    (hQp : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ pE.product pE.iso Qp)
    {b : (O.vacuum (O.comp (Defect.identity A) E)).sector.space ≃ₗᵢ[ℂ]
      (O.leftUnit E).sector.space}
    (hbQ : ∀ η, b (Qp η) = (O.vacuumIso E).symm.trans (ut E) η)
    (hb : ∀ n y, b (((O.vacuum (O.comp (Defect.identity A) E)).sector.firstBimodule.right n).unop
      y) = ((O.leftUnit E).sector.firstBimodule.right n).unop (b y))
    {T} (hTb : IsFusionTransfer (O.rightFusion (O.leftUnit E) F) c₁ b
      (LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) T)
    {W : (O.whiskerRight (O.leftUnit E) F).sector.space →L[ℂ]
      (O.leftUnit (O.comp E F)).sector.space}
    (hW : IsLeftIdentityExpansion cEF ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp E F)).symm.trans (ut (O.comp E F))) W)
    {v'} (hv' : IsExpandedTwist O U₀ p' (ut (O.comp E F)) v')
    {V : (O.standard (O.comp (O.comp (Defect.identity A) E) F)).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp (Defect.identity A) (O.comp E F))).space}
    (hV : IsCanonicalUnitary (O.standard (O.comp (O.comp (Defect.identity A) E) F))
      (O.standard (O.comp (Defect.identity A) (O.comp E F)))
      ((O.compAssociator (Defect.identity A) E F).hom.iso.hom standard) V)
    (w : (O.standard (O.comp (O.comp (Defect.identity A) E) F)).space) :
    W (T.symm (O.vacuumIso _ w)) = v' (V w) := by
  obtain ⟨Qp', hQp', hvQ'⟩ := hv'
  obtain ⟨V', hV', hVm⟩ := (O.isVacuumMap_vacuumFunctor
    (O.compAssociator (Defect.identity A) E F).hom).exists_isCanonicalUnitary
  obtain rfl := hV'.unique ((O.compAssociator _ _ _).hom.iso.bijective standard) hV
  let v'c : (O.vacuum (O.comp (O.comp (Defect.identity A) E) F)).sector.space →L[ℂ]
      (O.leftUnit (O.comp E F)).sector.space :=
    ((O.vacuumIso _).symm.trans (V'.trans v')).toContinuousLinearEquiv.toContinuousLinearMap
  refine Eq.trans (DFunLike.congr_fun (c₁.ext_tmul
    (P := W ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (Q := v'c) fun η x => ?_) (O.vacuumIso _ w))
    (congrArg (fun a => v' (V' a)) ((O.vacuumIso _).symm_apply_apply w))
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : (O.middle B).boundedVectors (O.vacuum E).sector.firstBimodule,
      ∀ a, η.1 a = Qp (η₀.1 a) :=
    ⟨(O.middle B).boundedVectorsComp
      (X := (O.vacuum (O.comp (Defect.identity A) E)).sector.firstBimodule)
      (X' := (O.vacuum E).sector.firstBimodule)
      Qp.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun n => ContinuousLinearMap.ext fun a => Qp.injective <|
        (Qp.apply_symm_apply _).trans ((congrArg
          ((O.vacuum (O.comp (Defect.identity A) E)).sector.firstBimodule.right n).unop
          (Qp.apply_symm_apply a).symm).trans
            (hQp.comp_gluingBlack hU₀.1 n (Qp.symm a)).symm)) η,
      fun a => (Qp.apply_symm_apply _).symm⟩
  obtain ⟨ζ', hζ'⟩ := exists_boundedVector_transfer hb η
  have hζ₀ : ∀ a, ζ'.1 a = (O.vacuumIso E).symm.trans (ut E) (η₀.1 a) := fun a =>
    (hζ' a).trans ((congrArg b (hη₀ a)).trans (hbQ _))
  let u₀ := unitVector (X := (O.vacuum (Defect.identity A)).sector.firstBimodule) U₀ hU₀.1
  let t := (O.vacuumIso (O.comp E F)).symm (cEF.iso (cEF.product.tmul η₀ x))
  have hlhs : W (T.symm (c₁.iso (c₁.product.tmul η x))) = ut (O.comp E F) t :=
    (congrArg W ((T.symm_apply_eq).2 (hTb η ζ' x hζ').symm)).trans (hW η₀ ζ' x hζ₀)
  refine hlhs.trans (hvQ' _ t ?_).symm
  refine ((hVm _).symm.trans (congrArg _ ((O.vacuumIso _).apply_symm_apply _))).trans
    ((hT u₀ η₀ η x fun a => (hη₀ a).trans (hQp.apply hU₀.1 _)).trans ?_)
  exact (hQp'.apply hU₀.1 _).symm.trans
    (congrArg Qp' ((O.vacuumIso (O.comp E F)).apply_symm_apply _).symm)

/-- **A whiskered left pass.** -/
theorem IsLeftPassIso.whiskerRight (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) {H : DefectSector D E} {cDF : O.VacuumPresentation D F}
    {cEF : O.VacuumPresentation E F} {pE : O.VacuumPresentation (Defect.identity A) E}
    {c₁ : O.VacuumPresentation (O.comp (Defect.identity A) E) F}
    {p' : O.VacuumPresentation (Defect.identity A) (O.comp E F)}
    (hT : Operations.IsAssociativeTriple pE cEF c₁ p') {e e'}
    (he : IsLeftPassIso O H U₀ pE (ut D) (ut E) e)
    (he' : IsLeftPassIso O (O.whiskerRight H F) U₀ p' (ut (O.comp D F)) (ut (O.comp E F)) e')
    {iD : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) F⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp D F)⟩}
    (hiDl : SectorObj.lowerFunctor.map iD.hom = 𝟙 (⟨A, C, O.comp D F⟩ : DefectObj))
    (hiD : IsLeftIdentityExpansion cDF ((O.vacuumIso D).symm.trans (ut D))
      ((O.vacuumIso (O.comp D F)).symm.trans (ut (O.comp D F))) (SectorHom.toCLM iD.hom))
    {iE : (⟨A, C, _, _, O.whiskerRight (O.leftUnit E) F⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.leftUnit (O.comp E F)⟩}
    (hiEu : SectorObj.upperFunctor.map iE.hom = (O.compAssociator (Defect.identity A) E F).hom)
    (hiE : IsLeftIdentityExpansion cEF ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp E F)).symm.trans (ut (O.comp E F))) (SectorHom.toCLM iE.hom))
    {k₁ : (⟨A, C, _, _, O.whiskerRight
        (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)) F⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.whiskerRight (O.vertical (O.leftUnit D) H) F⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ =
      𝟙 (⟨A, C, O.comp (O.comp (Defect.identity A) D) F⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, O.comp E F⟩ : DefectObj))
    (hk₁ : IsHorizontalValue
      (O.rightFusion (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)) F)
      (O.rightFusion (O.vertical (O.leftUnit D) H) F) e.hom
      (SectorHom.id ⟨B, C, F, F, O.vacuum F⟩) (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, O.vertical (O.whiskerRight (O.leftUnit D) F)
        (O.whiskerRight H F)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.leftUnit (O.comp D F)) (O.whiskerRight H F)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = (O.compAssociator (Defect.identity A) D F).hom)
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, O.comp E F⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue iD.hom
      (SectorHom.id ⟨A, C, O.comp D F, O.comp E F, O.whiskerRight H F⟩) (SectorHom.toCLM k₂))
    {k₃ : (⟨A, C, _, _, O.vertical (O.whiskerRight (O.whiskerLeft (Defect.identity A) H) F)
        (O.whiskerRight (O.leftUnit E) F)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerLeft (Defect.identity A) (O.whiskerRight H F))
        (O.leftUnit (O.comp E F))⟩}
    (hk₃u : SectorObj.upperFunctor.map k₃ = (O.compAssociator (Defect.identity A) D F).hom)
    (hk₃l : SectorObj.lowerFunctor.map k₃ = 𝟙 (⟨A, C, O.comp E F⟩ : DefectObj))
    (hk₃ : O.IsVerticalValue (O.whiskerAssociator (Defect.identity A) H F).hom iE.hom
      (SectorHom.toCLM k₃)) :
    k₁ ≫ (Operations.dewhiskerRight (O.leftUnit D) H cDF).hom ≫ k₂ =
      (Operations.dewhiskerRight (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E) c₁).hom ≫
        k₃ ≫ e'.hom := by
  obtain ⟨he₁, he₂, v, P, hv, hP, heP⟩ := he
  obtain ⟨he₁', he₂', v', P', hv', hP', heP'⟩ := he'
  obtain ⟨αD, hαD, hD, hD₁⟩ := hu D
  obtain ⟨-, -, -, hDF₁⟩ := hu (O.comp D F)
  have hvl' := IsExpandedTwist.left_rep hd hid hid' hU₀ hu hv'
  have hX := Operations.dewhiskerRight_boundary (O.leftUnit D) H cDF
  have hX' := Operations.dewhiskerRight_boundary (O.whiskerLeft (Defect.identity A) H)
    (O.leftUnit E) c₁
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hk₁u, hk₂u,
      hk₃u, hX.1, hX'.1, he₁']
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hk₁l, hk₂l,
      hk₃l, hX.2, hX'.2, he₂']
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, hPv⟩ := hP
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', hPv'⟩ := hP'
  obtain ⟨Qp, hQp, -⟩ := id hv
  obtain ⟨b, htwE, hbQ, hb, hbu⟩ := hv.exists_vacuumTwist hd hid hid' hU₀ hu hQp
  let aD : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space :=
    (O.vacuumIso D).symm.trans (ut D)
  have haD : IsLeftTwist O hc aD := isLeftTwist_of_standard hαD hD hD₁
  obtain ⟨T, hTf⟩ := exists_fusionTransfer (O.rightFusion (O.leftUnit D) F) cDF (a := aD)
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) haD.comp_right fun _ _ => rfl
  obtain ⟨Tb, hTb⟩ := exists_fusionTransfer (O.rightFusion (O.leftUnit E) F) c₁ (a := b)
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) hb fun _ _ => rfl
  -- the expansion of the upper identity is the transfer
  have hiT : ∀ y, SectorHom.toCLM iD.hom (T.symm y) =
      (O.vacuumIso (O.comp D F)).symm.trans (ut (O.comp D F)) y := fun y => by
    refine DFunLike.congr_fun (cDF.ext_tmul
      (P := SectorHom.toCLM iD.hom ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (Q := ((O.vacuumIso (O.comp D F)).symm.trans
        (ut (O.comp D F))).toContinuousLinearEquiv.toContinuousLinearMap) fun η x => ?_) y
    obtain ⟨ξ, hξ⟩ := exists_boundedVector_transfer haD.comp_right η
    exact (congrArg (SectorHom.toCLM iD.hom) ((T.symm_apply_eq).2 (hTf η ξ x hξ).symm)).trans
      (hiD η ξ x hξ)
  -- the expansion of the lower identity carries the transferred twist to the twist
  obtain ⟨κ, hk₃⟩ := hk₃
  have hκ := hk₃.isCanonicalUnitary
  have hσiE : iE.hom.upper.hom standard =
      (O.compAssociator (Defect.identity A) E F).hom.iso.hom standard :=
    congrArg (fun q : DefectHom _ _ => q.iso.hom standard) hiEu
  have hvert : ∀ w, SectorHom.toCLM iE.hom (Tb.symm (O.vacuumIso _ w)) = v' (κ w) :=
    hiE.apply_transfer hU₀ hT hQp hbQ hb hTb hv' (hσiE ▸ hκ)
  obtain ⟨W₁, hk₁⟩ := hk₁
  obtain rfl := hk₁.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  refine (O.rightFusion (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E))
    F).ext_tmul fun ζ x => ?_
  -- the vector of the lower sector
  have hΥ₁c := hΥ₁.comp_gluingBlack_leftUnit hαD hD hD₁
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : (O.middle B).boundedVectors
      (O.vertical (O.leftUnit D) H).sector.firstBimodule,
      ∀ a, ζ₁.1 a = SectorHom.toCLM e.hom (ζ.1 a) :=
    ⟨(O.middle B).boundedVectorsComp _ (SectorHom.comm_first e.hom (NetIso.id B.net)
      (congrArg DefectHom.tgt he₁ :)) ζ, fun _ => rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (O.middle B).boundedVectors H.sector.firstBimodule,
      ∀ a, ζ₁.1 a = Υ₁ (ξ.1 a) :=
    ⟨(O.middle B).boundedVectorsComp (X := (O.vertical (O.leftUnit D) H).sector.firstBimodule)
      (X' := H.sector.firstBimodule) Υ₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun n => ContinuousLinearMap.ext fun a => Υ₁.injective <|
        (Υ₁.apply_symm_apply _).trans ((congrArg
          ((O.vertical (O.leftUnit D) H).sector.firstBimodule.right n).unop
          (Υ₁.apply_symm_apply a).symm).trans (hΥ₁c n _).symm)) ζ₁,
      fun a => (Υ₁.apply_symm_apply _).symm⟩
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : (O.middle B).boundedVectors
      (O.whiskerLeft (Defect.identity A) H).sector.firstBimodule,
      ∀ a, ξ'.1 a = Q (ξ.1 a) :=
    ⟨(O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
      (X' := (O.whiskerLeft (Defect.identity A) H).sector.firstBimodule)
      Q.toContinuousLinearEquiv.toContinuousLinearMap
      (fun n => ContinuousLinearMap.ext (hQ.comp_gluingBlack hU₀.1 n)) ξ, fun _ => rfl⟩
  have hζ : ∀ a, ζ.1 a = Υ₂ (ξ'.1 a) := fun a => P.injective <|
    (heP _).symm.trans ((hζ₁ a).symm.trans ((hξ a).trans
      ((hPv _).symm.trans (congrArg (fun t => P (Υ₂ t)) (hξ' a)).symm)))
  let z := (O.rightFusion H F).iso ((O.rightFusion H F).product.tmul ξ x)
  -- the upper composite
  let uDF := unitVector (X := (O.leftUnit (O.comp D F)).sector.toBimodule) (ut (O.comp D F)) hDF₁
  have hiDl' : SectorObj.lowerFunctor.map iD.inv = 𝟙 (⟨A, C, O.comp D F⟩ : DefectObj) := by
    have h := congrArg SectorObj.lowerFunctor.map iD.inv_hom_id
    rw [SectorObj.lowerFunctor.map_comp, hiDl] at h
    exact (Category.comp_id _).symm.trans (h.trans (SectorObj.lowerFunctor.map_id _))
  let ι := (O.standard (O.comp D F)).boundedVectorsComp
    (X' := (O.whiskerRight (O.leftUnit D) F).sector.toBimodule)
    (SectorHom.toCLM iD.inv) (fun n => SectorHom.comm_right_of_map iD.inv hiDl' n) uDF
  have hιu : ∀ w, uDF.1 w = SectorHom.toCLM iD.hom (ι.1 w) := fun w =>
    (DFunLike.congr_fun (congrArg SectorHom.toCLM iD.inv_hom_id) _).symm
  have hι : ∀ w, ι.1 w = T.symm (O.vacuumIso (O.comp D F) w) := fun w =>
    (congrArg (SectorHom.toCLM iD.inv) ((congrArg (ut (O.comp D F))
      ((O.vacuumIso (O.comp D F)).symm_apply_apply w).symm).trans (hiT _).symm)).trans
      (DFunLike.congr_fun (congrArg SectorHom.toCLM iD.hom_inv_id) _)
  have htwD : (O.vacuumIso D).trans aD = ut D :=
    LinearIsometryEquiv.ext fun w => congrArg (ut D) ((O.vacuumIso D).symm_apply_apply w)
  obtain ⟨W₂, hk₂⟩ := hk₂
  obtain rfl : W₂ = LinearIsometryEquiv.refl ℂ _ :=
    hk₂.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  have hk₂' : ∀ z, SectorHom.toCLM k₂
      ((O.verticalFusion (O.whiskerRight (O.leftUnit D) F) (O.whiskerRight H F)).iso
        ((O.verticalFusion (O.whiskerRight (O.leftUnit D) F) (O.whiskerRight H F)).product.tmul
          ι z)) = (O.verticalFusion (O.leftUnit (O.comp D F)) (O.whiskerRight H F)).iso
      ((O.verticalFusion (O.leftUnit (O.comp D F)) (O.whiskerRight H F)).product.tmul uDF z) :=
    fun z => (LinearIsometryEquiv.symm_apply_eq _).1 (hk₂.map_tmul ι uDF z hιu)
  have lhs : SectorHom.toCLM k₂ (SectorHom.toCLM
      (Operations.dewhiskerRight (O.leftUnit D) H cDF).hom (SectorHom.toCLM k₁
        ((O.rightFusion _ F).iso ((O.rightFusion _ F).product.tmul ζ x)))) = Υ₁' z := by
    have h₁ := (LinearIsometryEquiv.symm_apply_eq _).1 (hk₁.map_tmul ζ ζ₁ x hζ₁)
    refine (congrArg (fun a => SectorHom.toCLM k₂ (SectorHom.toCLM
      (Operations.dewhiskerRight (O.leftUnit D) H cDF).hom a)) h₁).trans
      ((congrArg (SectorHom.toCLM k₂) (Operations.dewhiskerRight_twistTop haD.comp_right
        (fun n w => ?_) hTf (htwD ▸ hΥ₁) hι ξ ζ₁ hξ x)).trans
        ((hk₂' z).trans (hΥ₁'.apply hDF₁ z).symm))
    exact (congrArg (ut D) ((O.vacuumIso D).symm_apply_apply _)).trans ((hD₁ n w).trans
      (congrArg (fun a => ((O.leftUnit D).sector.toBimodule.right n).unop (ut D a))
        ((O.vacuumIso D).symm_apply_apply w)).symm)
  -- the lower composite
  have hVr : ∀ n w, ((O.vacuumIso (O.comp (O.comp (Defect.identity A) E) F)).trans Tb.symm)
      ((O.standard (O.comp (O.comp (Defect.identity A) E) F)).rep n w) =
      (O.whiskerRight (O.leftUnit E) F).sector.toBimodule.left n
        (((O.vacuumIso (O.comp (O.comp (Defect.identity A) E) F)).trans Tb.symm) w) := by
    intro n w
    have hinj : Function.Injective (SectorHom.toCLM iE.hom) := fun a b hab =>
      ((DFunLike.congr_fun (congrArg SectorHom.toCLM iE.hom_inv_id) a).symm.trans
        (congrArg (SectorHom.toCLM iE.inv) hab)).trans
        (DFunLike.congr_fun (congrArg SectorHom.toCLM iE.hom_inv_id) b)
    refine hinj ((hvert _).trans ?_)
    refine ((congrArg v' (hκ.1 n w)).trans (hvl' _ _)).trans ?_
    exact Eq.symm ((DFunLike.congr_fun (SectorHom.comm_left iE.hom n) _).trans
      (congrArg ((O.leftUnit (O.comp E F)).sector.toBimodule.left _) (hvert w)))
  obtain ⟨Υ'', hΥ''⟩ := exists_isSecondUnit
    (X := (O.whiskerRight (O.whiskerLeft (Defect.identity A) H) F).sector.toBimodule)
    (Y := (O.whiskerRight (O.leftUnit E) F).sector.toBimodule)
    (V := (O.vacuumIso (O.comp (O.comp (Defect.identity A) E) F)).trans Tb.symm) hVr
    (O.verticalFusion (O.whiskerRight (O.whiskerLeft (Defect.identity A) H) F)
      (O.whiskerRight (O.leftUnit E) F)).product
    (O.verticalFusion (O.whiskerRight (O.whiskerLeft (Defect.identity A) H) F)
      (O.whiskerRight (O.leftUnit E) F)).iso
  obtain ⟨-, -, hW⟩ :=
    (O.exists_whiskerAssociator (Defect.identity A) H F).choose_spec
  let u₀ := unitVector (X := (O.vacuum (Defect.identity A)).sector.firstBimodule) U₀ hU₀.1
  let z' := (O.rightFusion (O.whiskerLeft (Defect.identity A) H) F).iso
    ((O.rightFusion (O.whiskerLeft (Defect.identity A) H) F).product.tmul ξ' x)
  have hz' : SectorHom.toCLM (O.whiskerAssociator (Defect.identity A) H F).hom z' = Q' z :=
    (hW u₀ ξ ξ' x fun a => (hξ' a).trans (hQ.apply hU₀.1 _)).trans (hQ'.apply hU₀.1 z).symm
  refine lhs.trans (Eq.symm ((congrArg (fun a => SectorHom.toCLM e'.hom (SectorHom.toCLM k₃ a))
    (Operations.dewhiskerRight_twistBottom hb hbu hTb (htwE ▸ hΥ₂) hΥ'' ξ' ζ hζ x)).trans ?_))
  refine (congrArg (SectorHom.toCLM e'.hom) ((hΥ''.natural hΥ₂' hvert hk₃ z').trans
    (congrArg Υ₂' hz'))).trans ?_
  exact (heP' _).trans (hPv' z)

end FieldTheoryResults.ConformalNets
