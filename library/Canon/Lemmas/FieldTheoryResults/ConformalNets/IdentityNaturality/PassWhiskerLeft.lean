/-
Whiskers of the right identity pass.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.DewhiskerTwistLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassWhisker
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight

/-!
# Whiskers of the right identity pass

The right pass whiskered on the left is the right pass of the whisker, through the dewhiskers, the
inverse associator of the whiskers and the expansions of the identity sectors.

## Main results

* `FieldTheoryResults.ConformalNets.IsSecondUnit.comp_gluingWhite`: a second unit and the gluing interval.
* `FieldTheoryResults.ConformalNets.IsRightPassIso.whiskerLeft`: the whiskered pass.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A second unit of a horizontal fusion respects the gluing interval on the white side. -/
theorem IsSecondUnit.comp_gluingWhite {A B C : FiniteNet} {D₁ E₁ : Defect A B}
    {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C} {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net}
    {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {S : StandardForm (B.net.alg gluingInterval).alg} {H : DefectSector D₁ E₁}
    {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
    {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {V : S.space ≃ₗᵢ[ℂ] K.sector.space} {Q : H.sector.space ≃ₗᵢ[ℂ] L.sector.space}
    (hQ : IsSecondUnit (X := H.sector.firstBimodule) (Y := K.sector.secondBimodule) V c.product
      c.iso Q) (n : (A.net.alg gluingInterval).Elements) (η : H.sector.space) :
    Q (H.sector.secondBimodule.left n η) = L.sector.secondBimodule.left n (Q η) := by
  have hr : IsRealisedBy φ ψ ⟨S, c.product⟩ L.sector c.iso := c.isHorizontalFusionUnitary.halves
  exact (hQ.apply_first (a := H.sector.secondBimodule.left n)
    (T := L.sector.secondBimodule.left n)
    (fun ξ => (S.boundedVectorsComp (X := H.sector.firstBimodule) (X' := H.sector.firstBimodule)
      (H.sector.secondBimodule.left n)
      (fun y => H.sector.white_black_comm isWhite_gluingWhite isBlack_gluingBlack _ _) ξ).2)
    (fun ξ ξ' η h => hr.white A.isConformal gluingWhite isWhite_gluingWhite
      (A.net.map toGluingWhite n) ξ ξ' η h) η).symm

variable {O : Operations} {A B C : FiniteNet} {c d : ℝ → ℝ} {hc : IsGapCollapse c}
  {F : Defect A B} {D E : Defect B C}
  {U₀ : (O.middle C).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity C)).sector.space}

/-- An expanded right twist, read on the vacuum sector of the composite, respects the upper half
and the gluing interval on the white side. -/
theorem IsRightExpandedTwist.exists_vacuumTwist (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle C) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) {p : O.VacuumPresentation E (Defect.identity C)} {v}
    (hv : IsRightExpandedTwist O U₀ p (ut E) v) {Qp}
    (hQp : IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀ p.product p.iso Qp) :
    ∃ b : (O.vacuum (O.comp E (Defect.identity C))).sector.space ≃ₗᵢ[ℂ]
        (O.rightUnit E).sector.space,
      (O.vacuumIso (O.comp E (Defect.identity C))).trans b = v ∧
      (∀ η, b (Qp η) = (O.vacuumIso E).symm.trans (ut E) η) ∧
      (∀ n y, b ((O.vacuum (O.comp E (Defect.identity C))).sector.secondBimodule.left n y) =
        (O.rightUnit E).sector.secondBimodule.left n (b y)) ∧
      ∀ x y, b ((O.vacuum (O.comp E (Defect.identity C))).sector.upper _ isUpper_standard x y) =
        (O.rightUnit E).sector.upper _ isUpper_standard x (b y) := by
  obtain ⟨αE, hαE, hE, hE₁⟩ := hu E
  have hvl := IsRightExpandedTwist.left_rep hd hid hid' hU₀ hu hv
  obtain ⟨Q, hQ, hvQ⟩ := hv
  obtain rfl := hQ.unique hQp
  let a : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space :=
    (O.vacuumIso E).symm.trans (ut E)
  have ha : IsRightTwist O hc a := isRightTwist_of_standard hαE hE hE₁
  let b : (O.vacuum (O.comp E (Defect.identity C))).sector.space ≃ₗᵢ[ℂ]
      (O.rightUnit E).sector.space := Q.symm.trans a
  have hbQ : ∀ η, b (Q η) = a η := fun η => congrArg a (Q.symm_apply_apply η)
  have hbv : ∀ w, b (O.vacuumIso (O.comp E (Defect.identity C)) w) = v w := fun w => by
    obtain ⟨η, hη⟩ := Q.surjective (O.vacuumIso (O.comp E (Defect.identity C)) w)
    obtain ⟨η, rfl⟩ := (O.vacuumIso E).surjective η
    rw [← hη, hvQ w η hη.symm]
    exact (hbQ _).trans (congrArg (ut E) ((O.vacuumIso E).symm_apply_apply η))
  refine ⟨b, LinearIsometryEquiv.ext hbv, hbQ, fun n y => ?_, fun x y => ?_⟩
  · obtain ⟨η, rfl⟩ := Q.surjective y
    exact (congrArg b (hQ.comp_gluingWhite n η).symm).trans
      ((hbQ _).trans ((ha.comp_left n η).trans
        (congrArg ((O.rightUnit E).sector.secondBimodule.left n) (hbQ η)).symm))
  · obtain ⟨w, rfl⟩ := (O.vacuumIso (O.comp E (Defect.identity C))).surjective y
    exact (congrArg b ((O.isBimoduleUnitary_vacuumIso _).1 x w).symm).trans
      ((hbv _).trans ((hvl x w).trans
        (congrArg ((O.rightUnit E).sector.upper _ isUpper_standard x) (hbv w)).symm))

/-- **The expansion of the lower identity carries the transferred twist to the expanded twist.** -/
theorem IsRightIdentityExpansion.apply_transfer
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    {cFE : O.VacuumPresentation F E} {pE : O.VacuumPresentation E (Defect.identity C)}
    {c₂ : O.VacuumPresentation F (O.comp E (Defect.identity C))}
    {p' : O.VacuumPresentation (O.comp F E) (Defect.identity C)}
    (hT : Operations.IsAssociativeTriple cFE pE p' c₂) {Qp}
    (hQp : IsSecondUnit (X := (O.vacuum E).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀ pE.product pE.iso Qp)
    {b : (O.vacuum (O.comp E (Defect.identity C))).sector.space ≃ₗᵢ[ℂ]
      (O.rightUnit E).sector.space}
    (hbQ : ∀ η, b (Qp η) = (O.vacuumIso E).symm.trans (ut E) η)
    {T} (hTb : IsFusionTransfer (O.leftFusion F (O.rightUnit E)) c₂
      (LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) b T)
    {W : (O.whiskerLeft F (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp F E)).sector.space}
    (hW : IsRightIdentityExpansion cFE ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp F E)).symm.trans (ut (O.comp F E))) W)
    {v'} (hv' : IsRightExpandedTwist O U₀ p' (ut (O.comp F E)) v')
    {V : (O.standard (O.comp F (O.comp E (Defect.identity C)))).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp (O.comp F E) (Defect.identity C))).space}
    (hV : IsCanonicalUnitary (O.standard (O.comp F (O.comp E (Defect.identity C))))
      (O.standard (O.comp (O.comp F E) (Defect.identity C)))
      ((O.compAssociator F E (Defect.identity C)).inv.iso.hom standard) V)
    (w : (O.standard (O.comp F (O.comp E (Defect.identity C)))).space) :
    W (T.symm (O.vacuumIso _ w)) = v' (V w) := by
  obtain ⟨Qp', hQp', hvQ'⟩ := hv'
  obtain ⟨V', hV', hVm⟩ := (O.isVacuumMap_vacuumFunctor
    (O.compAssociator F E (Defect.identity C)).inv).exists_isCanonicalUnitary
  obtain rfl := hV'.unique ((O.compAssociator _ _ _).inv.iso.bijective standard) hV
  let R := SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator F E (Defect.identity C)).inv)
  have hR : ∀ q, R (SectorHom.toCLM
      (O.vacuumFunctor.map (O.compAssociator F E (Defect.identity C)).hom) q) = q := fun q =>
    DFunLike.congr_fun (congrArg SectorHom.toCLM
      (O.vacuumFunctor.mapIso (O.compAssociator F E (Defect.identity C))).hom_inv_id) q
  let Qc : (O.vacuum (O.comp F (O.comp E (Defect.identity C)))).sector.space →L[ℂ]
      (O.rightUnit (O.comp F E)).sector.space :=
    (((O.vacuumIso _).symm.trans v').toContinuousLinearEquiv.toContinuousLinearMap) ∘L R
  refine Eq.trans (DFunLike.congr_fun (c₂.ext_tmul
    (P := W ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (Q := Qc) fun θ x => ?_) (O.vacuumIso _ w))
    (congrArg v' ((congrArg (O.vacuumIso _).symm (hVm w)).trans
      ((O.vacuumIso _).symm_apply_apply (V' w))))
  obtain ⟨y, rfl⟩ := Qp.surjective x
  have hR₂ : R (c₂.iso (c₂.product.tmul θ (Qp y))) =
      Qp' (cFE.iso (cFE.product.tmul θ y)) := by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle C)
      (X := (O.vacuum E).sector.firstBimodule)
      (A := R ∘L c₂.iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        c₂.product.creation θ ∘L Qp.toContinuousLinearEquiv.toContinuousLinearMap)
      (B := Qp'.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        cFE.iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L cFE.product.creation θ)
      fun η u => ?_) y
    obtain ⟨θ', hθ'⟩ := exists_pairVector cFE θ η
    show R (c₂.iso (c₂.product.tmul θ (Qp (η.1 u)))) =
      Qp' (cFE.iso (cFE.product.tmul θ (η.1 u)))
    exact (congrArg R ((congrArg (fun a => c₂.iso (c₂.product.tmul θ a)) (hQp η u)).trans
      (hT θ η θ' (U₀ u) hθ').symm)).trans ((hR _).trans
        ((hQp' θ' u).symm.trans (congrArg Qp' (hθ' u))))
  let t := (O.vacuumIso (O.comp F E)).symm (cFE.iso (cFE.product.tmul θ y))
  have hlhs : W (T.symm (c₂.iso (c₂.product.tmul θ (Qp y)))) = ut (O.comp F E) t :=
    (congrArg W ((T.symm_apply_eq).2 (hTb θ θ (Qp y) fun _ => rfl).symm)).trans
      ((congrArg (fun a => W ((O.leftFusion F (O.rightUnit E)).iso
        ((O.leftFusion F (O.rightUnit E)).product.tmul θ a))) (hbQ y)).trans (hW θ y))
  refine hlhs.trans (hvQ' _ t ?_).symm
  exact ((O.vacuumIso _).apply_symm_apply _).trans
    (hR₂.trans (congrArg Qp' ((O.vacuumIso (O.comp F E)).apply_symm_apply _).symm))

/-- The inverse associator of the whiskers carries the quasi-identity of the whisker to the fused
quasi-identity. -/
theorem Operations.whiskerAssociator_secondUnit {H : DefectSector D E} {Q Q'}
    (hQ : IsSecondUnit (X := H.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀
      (O.rightFusion H (Defect.identity C)).product (O.rightFusion H (Defect.identity C)).iso Q)
    (hQ' : IsSecondUnit (X := (O.whiskerLeft F H).sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity C)).sector.secondBimodule) U₀
      (O.rightFusion (O.whiskerLeft F H) (Defect.identity C)).product
      (O.rightFusion (O.whiskerLeft F H) (Defect.identity C)).iso Q')
    (ζ : (O.middle B).boundedVectors (O.vacuum F).sector.firstBimodule) (y : H.sector.space) :
    SectorHom.toCLM (O.whiskerAssociator F H (Defect.identity C)).inv
        ((O.leftFusion F (O.whiskerRight H (Defect.identity C))).iso
          ((O.leftFusion F (O.whiskerRight H (Defect.identity C))).product.tmul ζ (Q y))) =
      Q' ((O.leftFusion F H).iso ((O.leftFusion F H).product.tmul ζ y)) := by
  obtain ⟨-, -, hW⟩ := (O.exists_whiskerAssociator F H (Defect.identity C)).choose_spec
  let W := O.whiskerAssociator F H (Defect.identity C)
  refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle C)
    (X := H.sector.firstBimodule)
    (A := SectorHom.toCLM W.inv ∘L (O.leftFusion F (O.whiskerRight H
      (Defect.identity C))).iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (O.leftFusion F (O.whiskerRight H (Defect.identity C))).product.creation ζ ∘L
          Q.toContinuousLinearEquiv.toContinuousLinearMap)
    (B := Q'.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (O.leftFusion F H).iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (O.leftFusion F H).product.creation ζ) fun η u => ?_) y
  obtain ⟨θ, hθ⟩ := exists_pairVector (O.leftFusion F H) ζ η
  show SectorHom.toCLM W.inv ((O.leftFusion F (O.whiskerRight H (Defect.identity C))).iso
    ((O.leftFusion F (O.whiskerRight H (Defect.identity C))).product.tmul ζ (Q (η.1 u)))) =
      Q' ((O.leftFusion F H).iso ((O.leftFusion F H).product.tmul ζ (η.1 u)))
  refine (congrArg (SectorHom.toCLM W.inv) ((congrArg (fun a =>
    (O.leftFusion F (O.whiskerRight H (Defect.identity C))).iso
      ((O.leftFusion F (O.whiskerRight H (Defect.identity C))).product.tmul ζ a)) (hQ η u)).trans
    (hW ζ η θ (U₀ u) hθ).symm)).trans ?_
  exact (DFunLike.congr_fun (congrArg SectorHom.toCLM W.hom_inv_id) _).trans
    ((hQ' θ u).symm.trans (congrArg Q' (hθ u)))

/-- **A whiskered right pass.** -/
theorem IsRightPassIso.whiskerLeft (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle C) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) {H : DefectSector D E} {cFD : O.VacuumPresentation F D}
    {cFE : O.VacuumPresentation F E} {pE : O.VacuumPresentation E (Defect.identity C)}
    {c₂ : O.VacuumPresentation F (O.comp E (Defect.identity C))}
    {p' : O.VacuumPresentation (O.comp F E) (Defect.identity C)}
    (hT : Operations.IsAssociativeTriple cFE pE p' c₂) {e e'}
    (he : IsRightPassIso O H U₀ pE (ut D) (ut E) e)
    (he' : IsRightPassIso O (O.whiskerLeft F H) U₀ p' (ut (O.comp F D)) (ut (O.comp F E)) e')
    {iD : (⟨A, C, _, _, O.whiskerLeft F (O.rightUnit D)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp F D)⟩}
    (hiDl : SectorObj.lowerFunctor.map iD.hom = 𝟙 (⟨A, C, O.comp F D⟩ : DefectObj))
    (hiD : IsRightIdentityExpansion cFD ((O.vacuumIso D).symm.trans (ut D))
      ((O.vacuumIso (O.comp F D)).symm.trans (ut (O.comp F D))) (SectorHom.toCLM iD.hom))
    {iE : (⟨A, C, _, _, O.whiskerLeft F (O.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.rightUnit (O.comp F E)⟩}
    (hiEu : SectorObj.upperFunctor.map iE.hom = (O.compAssociator F E (Defect.identity C)).inv)
    (hiE : IsRightIdentityExpansion cFE ((O.vacuumIso E).symm.trans (ut E))
      ((O.vacuumIso (O.comp F E)).symm.trans (ut (O.comp F E))) (SectorHom.toCLM iE.hom))
    {k₁ : (⟨A, C, _, _, O.whiskerLeft F
        (O.vertical (O.whiskerRight H (Defect.identity C)) (O.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.whiskerLeft F (O.vertical (O.rightUnit D) H)⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ =
      𝟙 (⟨A, C, O.comp F (O.comp D (Defect.identity C))⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, O.comp F E⟩ : DefectObj))
    (hk₁ : IsHorizontalValue
      (O.leftFusion F (O.vertical (O.whiskerRight H (Defect.identity C)) (O.rightUnit E)))
      (O.leftFusion F (O.vertical (O.rightUnit D) H)) (SectorHom.id ⟨A, B, F, F, O.vacuum F⟩)
      e.hom (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, O.vertical (O.whiskerLeft F (O.rightUnit D))
        (O.whiskerLeft F H)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.rightUnit (O.comp F D)) (O.whiskerLeft F H)⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = (O.compAssociator F D (Defect.identity C)).inv)
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, O.comp F E⟩ : DefectObj))
    (hk₂ : O.IsVerticalValue iD.hom
      (SectorHom.id ⟨A, C, O.comp F D, O.comp F E, O.whiskerLeft F H⟩) (SectorHom.toCLM k₂))
    {k₃ : (⟨A, C, _, _, O.vertical (O.whiskerLeft F (O.whiskerRight H (Defect.identity C)))
        (O.whiskerLeft F (O.rightUnit E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.vertical (O.whiskerRight (O.whiskerLeft F H) (Defect.identity C))
        (O.rightUnit (O.comp F E))⟩}
    (hk₃u : SectorObj.upperFunctor.map k₃ = (O.compAssociator F D (Defect.identity C)).inv)
    (hk₃l : SectorObj.lowerFunctor.map k₃ = 𝟙 (⟨A, C, O.comp F E⟩ : DefectObj))
    (hk₃ : O.IsVerticalValue (O.whiskerAssociator F H (Defect.identity C)).inv iE.hom
      (SectorHom.toCLM k₃)) :
    k₁ ≫ (Operations.dewhiskerLeft (O.rightUnit D) H cFD).hom ≫ k₂ =
      (Operations.dewhiskerLeft (O.whiskerRight H (Defect.identity C)) (O.rightUnit E) c₂).hom ≫
        k₃ ≫ e'.hom := by
  obtain ⟨he₁, he₂, v, P, hv, hP, heP⟩ := he
  obtain ⟨he₁', he₂', v', P', hv', hP', heP'⟩ := he'
  obtain ⟨αD, hαD, hD, hD₁⟩ := hu D
  obtain ⟨-, -, -, hFD₁⟩ := hu (O.comp F D)
  have hvl' := IsRightExpandedTwist.left_rep hd hid hid' hU₀ hu hv'
  have hX := Operations.dewhiskerLeft_boundary (O.rightUnit D) H cFD
  have hX' := Operations.dewhiskerLeft_boundary (O.whiskerRight H (Defect.identity C))
    (O.rightUnit E) c₂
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
  let aD : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space :=
    (O.vacuumIso D).symm.trans (ut D)
  have haD : IsRightTwist O hc aD := isRightTwist_of_standard hαD hD hD₁
  obtain ⟨T, hTf⟩ := exists_fusionTransfer (O.leftFusion F (O.rightUnit D)) cFD
    (a := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) (b := aD)
    (fun _ _ => rfl) haD.comp_left
  obtain ⟨Tb, hTb⟩ := exists_fusionTransfer (O.leftFusion F (O.rightUnit E)) c₂
    (a := LinearIsometryEquiv.refl ℂ (O.vacuum F).sector.space) (b := b) (fun _ _ => rfl) hb
  -- the expansion of the upper identity is the transfer
  have hiT : ∀ y, SectorHom.toCLM iD.hom (T.symm y) =
      (O.vacuumIso (O.comp F D)).symm.trans (ut (O.comp F D)) y := fun y => by
    refine DFunLike.congr_fun (cFD.ext_tmul
      (P := SectorHom.toCLM iD.hom ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (Q := ((O.vacuumIso (O.comp F D)).symm.trans
        (ut (O.comp F D))).toContinuousLinearEquiv.toContinuousLinearMap) fun η x => ?_) y
    exact (congrArg (SectorHom.toCLM iD.hom)
      ((T.symm_apply_eq).2 (hTf η η x fun _ => rfl).symm)).trans (hiD η x)
  -- the expansion of the lower identity carries the transferred twist to the twist
  obtain ⟨κ, hk₃⟩ := hk₃
  have hκ := hk₃.isCanonicalUnitary
  have hσiE : iE.hom.upper.hom standard =
      (O.compAssociator F E (Defect.identity C)).inv.iso.hom standard :=
    congrArg (fun q : DefectHom _ _ => q.iso.hom standard) hiEu
  have hvert : ∀ w, SectorHom.toCLM iE.hom (Tb.symm (O.vacuumIso _ w)) = v' (κ w) :=
    hiE.apply_transfer hT hQp hbQ hTb hv' (hσiE ▸ hκ)
  obtain ⟨W₁, hk₁⟩ := hk₁
  rw [show SectorHom.src e.hom = NetIso.id B.net from (congrArg DefectHom.src he₁ :)] at hk₁
  obtain rfl := hk₁.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  refine (O.leftFusion F (O.vertical (O.whiskerRight H (Defect.identity C))
    (O.rightUnit E))).ext_tmul fun ζ x => ?_
  obtain ⟨q, rfl⟩ := Υ₂.surjective x
  obtain ⟨y, rfl⟩ := Q.surjective q
  let z := (O.leftFusion F H).iso ((O.leftFusion F H).product.tmul ζ y)
  -- the upper composite
  let uFD := unitVector (X := (O.rightUnit (O.comp F D)).sector.toBimodule) (ut (O.comp F D)) hFD₁
  have hiDl' : SectorObj.lowerFunctor.map iD.inv = 𝟙 (⟨A, C, O.comp F D⟩ : DefectObj) := by
    have h := congrArg SectorObj.lowerFunctor.map iD.inv_hom_id
    rw [SectorObj.lowerFunctor.map_comp, hiDl] at h
    exact (Category.comp_id _).symm.trans (h.trans (SectorObj.lowerFunctor.map_id _))
  let ι := (O.standard (O.comp F D)).boundedVectorsComp
    (X' := (O.whiskerLeft F (O.rightUnit D)).sector.toBimodule)
    (SectorHom.toCLM iD.inv) (fun n => SectorHom.comm_right_of_map iD.inv hiDl' n) uFD
  have hιu : ∀ w, uFD.1 w = SectorHom.toCLM iD.hom (ι.1 w) := fun w =>
    (DFunLike.congr_fun (congrArg SectorHom.toCLM iD.inv_hom_id) _).symm
  have hι : ∀ w, ι.1 w = T.symm (O.vacuumIso (O.comp F D) w) := fun w =>
    (congrArg (SectorHom.toCLM iD.inv) ((congrArg (ut (O.comp F D))
      ((O.vacuumIso (O.comp F D)).symm_apply_apply w).symm).trans (hiT _).symm)).trans
      (DFunLike.congr_fun (congrArg SectorHom.toCLM iD.hom_inv_id) _)
  have htwD : (O.vacuumIso D).trans aD = ut D :=
    LinearIsometryEquiv.ext fun w => congrArg (ut D) ((O.vacuumIso D).symm_apply_apply w)
  obtain ⟨W₂, hk₂⟩ := hk₂
  obtain rfl : W₂ = LinearIsometryEquiv.refl ℂ _ :=
    hk₂.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  have har : ∀ n w, aD (O.vacuumIso D (((O.standard D).right n).unop w)) =
      ((O.rightUnit D).sector.toBimodule.right n).unop (aD (O.vacuumIso D w)) := fun n w =>
    (congrArg (ut D) ((O.vacuumIso D).symm_apply_apply _)).trans ((hD₁ n w).trans
      (congrArg (fun a => ((O.rightUnit D).sector.toBimodule.right n).unop (ut D a))
        ((O.vacuumIso D).symm_apply_apply w)).symm)
  have lhs : SectorHom.toCLM k₂ (SectorHom.toCLM
      (Operations.dewhiskerLeft (O.rightUnit D) H cFD).hom (SectorHom.toCLM k₁
        ((O.leftFusion F _).iso ((O.leftFusion F _).product.tmul ζ (Υ₂ (Q y)))))) = Υ₁' z := by
    have h₁ := ((LinearIsometryEquiv.symm_apply_eq _).1
      (hk₁.map_tmul ζ ζ (Υ₂ (Q y)) fun _ => rfl)).trans
      (congrArg (fun a => (O.leftFusion F (O.vertical (O.rightUnit D) H)).iso
        ((O.leftFusion F (O.vertical (O.rightUnit D) H)).product.tmul ζ a))
        ((heP _).trans (hPv y)))
    refine (congrArg (fun a => SectorHom.toCLM k₂ (SectorHom.toCLM
      (Operations.dewhiskerLeft (O.rightUnit D) H cFD).hom a)) h₁).trans
      ((congrArg (SectorHom.toCLM k₂) (Operations.dewhiskerLeft_twistTop har hTf (htwD ▸ hΥ₁) hι
        ζ y)).trans ?_)
    exact ((LinearIsometryEquiv.symm_apply_eq _).1 (hk₂.map_tmul ι uFD z hιu)).trans
      (hΥ₁'.apply hFD₁ z).symm
  -- the lower composite
  have hVr : ∀ n w, ((O.vacuumIso (O.comp F (O.comp E (Defect.identity C)))).trans Tb.symm)
      ((O.standard (O.comp F (O.comp E (Defect.identity C)))).rep n w) =
      (O.whiskerLeft F (O.rightUnit E)).sector.toBimodule.left n
        (((O.vacuumIso (O.comp F (O.comp E (Defect.identity C)))).trans Tb.symm) w) := by
    intro n w
    have hinj : Function.Injective (SectorHom.toCLM iE.hom) := fun a b hab =>
      ((DFunLike.congr_fun (congrArg SectorHom.toCLM iE.hom_inv_id) a).symm.trans
        (congrArg (SectorHom.toCLM iE.inv) hab)).trans
        (DFunLike.congr_fun (congrArg SectorHom.toCLM iE.hom_inv_id) b)
    refine hinj ((hvert _).trans ?_)
    refine ((congrArg v' (hκ.1 n w)).trans (hvl' _ _)).trans ?_
    exact Eq.symm ((DFunLike.congr_fun (SectorHom.comm_left iE.hom n) _).trans
      (congrArg ((O.rightUnit (O.comp F E)).sector.toBimodule.left _) (hvert w)))
  obtain ⟨Υ'', hΥ''⟩ := exists_isSecondUnit
    (X := (O.whiskerLeft F (O.whiskerRight H (Defect.identity C))).sector.toBimodule)
    (Y := (O.whiskerLeft F (O.rightUnit E)).sector.toBimodule)
    (V := (O.vacuumIso (O.comp F (O.comp E (Defect.identity C)))).trans Tb.symm) hVr
    (O.verticalFusion (O.whiskerLeft F (O.whiskerRight H (Defect.identity C)))
      (O.whiskerLeft F (O.rightUnit E))).product
    (O.verticalFusion (O.whiskerLeft F (O.whiskerRight H (Defect.identity C)))
      (O.whiskerLeft F (O.rightUnit E))).iso
  refine lhs.trans (Eq.symm ((congrArg (fun a => SectorHom.toCLM e'.hom (SectorHom.toCLM k₃ a))
    (Operations.dewhiskerLeft_twistBottom hb hbu hTb (htwE ▸ hΥ₂) hΥ'' ζ (Q y))).trans ?_))
  refine (congrArg (SectorHom.toCLM e'.hom) ((hΥ''.natural hΥ₂' hvert hk₃ _).trans
    (congrArg Υ₂' (Operations.whiskerAssociator_secondUnit hQ hQ' ζ y)))).trans ?_
  exact (heP' _).trans (hPv' z)

end FieldTheoryResults.ConformalNets
