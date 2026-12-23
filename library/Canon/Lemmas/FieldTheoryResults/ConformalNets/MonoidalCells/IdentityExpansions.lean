/-
The identity expansions and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.IdentityAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TransferTensor

/-!
# The identity expansions are monoidal

An identity expansion is a transfer of fusions followed by a twist. With positive presentations
transfers out of whiskers of tensor products are tensor products of transfers, and the comparisons
of identity sectors respect the twists, so the expansion at a pair of tensor products is the
tensor product of the two expansions.

## Main results

* `FieldTheoryResults.ConformalNets.IsLeftIdentityExpansion.exists_transfer`,
  `FieldTheoryResults.ConformalNets.IsRightIdentityExpansion.exists_transfer`: expansions as transfers.
* `FieldTheoryResults.ConformalNets.Choices.splitWhiskerRight_idExpandLeft`,
  `FieldTheoryResults.ConformalNets.Choices.splitWhiskerLeft_idExpandRight`: the two expansions.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory

open SectorObj (upperFunctor lowerFunctor)

/-- **A left identity expansion is a transfer followed by a twist.** -/
theorem IsLeftIdentityExpansion.exists_transfer {O : Operations} {A B C : FiniteNet}
    {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B} {E : Defect B C}
    {p : O.VacuumPresentation D E}
    {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {a₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    {W : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space} (hW : IsLeftIdentityExpansion p a a₂ W)
    (ha : IsLeftTwist O hc a) :
    ∃ T, IsFusionTransfer (O.rightFusion (O.leftUnit D) E) p a (LinearIsometryEquiv.refl ℂ _) T ∧
      ∀ v, W v = a₂ (T v) := by
  obtain ⟨T, hT⟩ := exists_fusionTransfer (O.rightFusion (O.leftUnit D) E) p ha.comp_right
    (b := LinearIsometryEquiv.refl ℂ (O.vacuum E).sector.space) fun _ _ => rfl
  refine ⟨T, hT, fun v => ?_⟩
  let r := O.rightFusion (O.leftUnit D) E
  have key : W ∘L (r.iso.toContinuousLinearEquiv :
        r.product.toBimodule.space →L[ℂ] (O.whiskerRight (O.leftUnit D) E).sector.space) =
      a₂.toLinearIsometry.toContinuousLinearMap ∘L T.toLinearIsometry.toContinuousLinearMap ∘L
        (r.iso.toContinuousLinearEquiv :
          r.product.toBimodule.space →L[ℂ] (O.whiskerRight (O.leftUnit D) E).sector.space) := by
    refine r.product.ext_tmul fun ξ x => ?_
    let η : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule :=
      (O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
        (X' := (O.vacuum D).sector.firstBimodule)
        (a.symm.toContinuousLinearEquiv :
          (O.leftUnit D).sector.space →L[ℂ] (O.vacuum D).sector.space)
        (fun n => ContinuousLinearMap.ext fun v => a.injective <| (a.apply_symm_apply _).trans
          ((congrArg ((O.leftUnit D).sector.firstBimodule.right n).unop
            (a.apply_symm_apply v)).symm.trans (ha.comp_right n (a.symm v)).symm)) ξ
    have hη : ∀ v, ξ.1 v = a (η.1 v) := fun v => (a.apply_symm_apply (ξ.1 v)).symm
    exact (hW η ξ x hη).trans (congrArg a₂ (hT η ξ x hη).symm)
  obtain ⟨w, rfl⟩ := r.iso.surjective v
  exact DFunLike.congr_fun key w

/-- **A right identity expansion is a transfer followed by a twist.** -/
theorem IsRightIdentityExpansion.exists_transfer {O : Operations} {A B C : FiniteNet}
    {c : ℝ → ℝ} {hc : IsGapCollapse c} {D : Defect A B} {E : Defect B C}
    {p : O.VacuumPresentation D E}
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {b₂ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    {W : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space} (hW : IsRightIdentityExpansion p b b₂ W)
    (hb : IsRightTwist O hc b) :
    ∃ T, IsFusionTransfer (O.leftFusion D (O.rightUnit E)) p (LinearIsometryEquiv.refl ℂ _) b T ∧
      ∀ v, W v = b₂ (T v) := by
  obtain ⟨T, hT⟩ := exists_fusionTransfer (O.leftFusion D (O.rightUnit E)) p
    (a := LinearIsometryEquiv.refl ℂ (O.vacuum D).sector.space) (fun _ _ => rfl) hb.comp_left
  refine ⟨T, hT, fun v => ?_⟩
  let l := O.leftFusion D (O.rightUnit E)
  have key : W ∘L (l.iso.toContinuousLinearEquiv :
        l.product.toBimodule.space →L[ℂ] (O.whiskerLeft D (O.rightUnit E)).sector.space) =
      b₂.toLinearIsometry.toContinuousLinearMap ∘L T.toLinearIsometry.toContinuousLinearMap ∘L
        (l.iso.toContinuousLinearEquiv :
          l.product.toBimodule.space →L[ℂ] (O.whiskerLeft D (O.rightUnit E)).sector.space) := by
    refine l.product.ext_tmul fun ξ y => ?_
    obtain ⟨x, rfl⟩ := b.surjective y
    exact (hW ξ x).trans (congrArg b₂ (hT ξ ξ x fun _ => rfl).symm)
  obtain ⟨w, rfl⟩ := l.iso.surjective v
  exact DFunLike.congr_fun key w

namespace Choices

variable (C : Choices)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The left identity expansion is monoidal.** -/
theorem splitWhiskerRight_idExpandLeft
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    letI L := (C.op.leftTwisting C.isLeftTwist).functor
    letI μL := Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
    ∀ (w : SectorHom.tgt (μL X X') ≫ eqToHom (Operations.tensor_composable e e') =
        eqToHom (Operations.tensor_whiskerable (H := L.obj X) (H' := L.obj X') e e') ≫
          DefectHom.src (𝟙 (DefectObj.tensor Y Y'))),
      C.op.splitWhiskerRight C.middleSplitting (H := L.obj X) (H' := L.obj X') e e' ≫
          SectorObj.tensorMap (C.idExpandLeft X Y e).hom (C.idExpandLeft X' Y' e').hom ≫
            μL (C.op.compObj X Y e) (C.op.compObj X' Y' e') =
        C.op.whiskerRightMap (Operations.tensor_whiskerable (H := L.obj X) (H' := L.obj X') e e')
            (H' := L.obj (DefectObj.tensor X X')) (Operations.tensor_composable e e')
            (μL X X') (𝟙 (DefectObj.tensor Y Y')) w ≫
          (C.idExpandLeft (DefectObj.tensor X X') (DefectObj.tensor Y Y')
              (Operations.tensor_composable e e')).hom ≫
            L.map (C.op.splitTensor e e') := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  intro w
  obtain ⟨A, B, D⟩ := X
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₁, F, E⟩ := Y
  obtain ⟨B₁', F', E'⟩ := Y'
  change B = B₁ at e
  change B' = B₁' at e'
  subst e e'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨B, F, E⟩
  let Y' : DefectObj := ⟨B', F', E'⟩
  let XY := C.op.compObj X Y rfl
  let XY' := C.op.compObj X' Y' rfl
  let hT := C.op.leftUnit_isTensorCompatible C.isLeftTwist
  let s := C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl
  let k := C.op.whiskerRightMap (H := SectorObj.tensor (C.op.leftUnitObj X) (C.op.leftUnitObj X'))
    (H' := C.op.leftUnitObj (DefectObj.tensor X X')) (Y := DefectObj.tensor Y Y')
    (Y' := DefectObj.tensor Y Y') rfl rfl (Operations.Twisting.comparison hT X X') (𝟙 _) w
  have hμ := Operations.Twisting.isTwistHom_comparison hT X X'
  have hν := Operations.Twisting.isTwistHom_comparison hT XY XY'
  obtain ⟨hsu, hsl, hst⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec s
  obtain ⟨hu, hl, hW⟩ := C.leftExpansionIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := C.leftExpansionIso_spec D' E'
  obtain ⟨hu'', hl'', hW''⟩ := C.leftExpansionIso_spec (DefectObj.tensor X X').defect
    (DefectObj.tensor Y Y').defect
  refine SectorObj.hom_ext ?_ ?_ ?_
  · have wμ := comp_eqToHom_of_id (hT.tgt_comparison X X')
      (show DefectHom.src (𝟙 (DefectObj.tensor Y Y')) = NetIso.id _ from rfl)
    refine (map_comp₃_eq upperFunctor (C.op.upper_splitWhiskerRight C.middleSplitting _ _)
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap hu hu')) hν.1).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor
        ((C.op.upper_whiskerRightMap _ _ _ _ w).trans
          (C.op.compMap_congr (Y := DefectObj.tensor Y Y') (Y' := DefectObj.tensor Y Y') (e := rfl)
            (e' := rfl) hμ.1 rfl _ wμ)) hu'' hsu).symm)
    exact C.op.compAssocIso_leftPair (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl
      (C.op.isLeftPairComparison_μ X X') (C.op.isLeftPairComparison_μ XY XY') wμ
  · refine (map_comp₃_eq lowerFunctor (C.op.lower_splitWhiskerRight C.middleSplitting _ _)
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hl hl').trans
        (DefectObj.tensorMap_id _ _))) hν.2.1).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor
        ((C.op.lower_whiskerRightMap _ _ _ _ w).trans ((C.op.compMap_congr hμ.2.1 rfl _ rfl).trans
          (C.op.compMap_id _ _))) hl'' hsl).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  obtain ⟨T, hTf, hTv⟩ := hW.exists_transfer (C.isLeftTwist_leftVacuumTwist D)
  obtain ⟨T', hTf', hTv'⟩ := hW'.exists_transfer (C.isLeftTwist_leftVacuumTwist D')
  obtain ⟨TT, hTTf, hTTv⟩ := hW''.exists_transfer
    (C.isLeftTwist_leftVacuumTwist (DefectObj.tensor X X').defect)
  refine ContinuousLinearMap.ext fun v => ?_
  let a₂ := C.leftVacuumTwist XY.defect
  let a₂' := C.leftVacuumTwist XY'.defect
  let bT := C.leftVacuumTwist (DefectObj.tensor XY XY').defect
  let z := SectorObj.space (C.op.whiskerRightObj (C.op.leftUnitObj X) Y rfl)
    (C.op.whiskerRightObj (C.op.leftUnitObj X') Y' rfl)
    ((C.op.splitWhiskerRight C.middleSplitting (H := C.op.leftUnitObj X)
      (H' := C.op.leftUnitObj X') (Y := Y) (Y' := Y') rfl rfl).toCLM v)
  have hz : C.op.vacuumSplit D E D' E' (TT (k.toCLM v)) =
      map (T.toContinuousLinearEquiv :
          (C.op.whiskerRight (C.op.leftUnit D) E).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv :
          (C.op.whiskerRight (C.op.leftUnit D') E').sector.space →L[ℂ] _) z :=
    IsFusionTransfer.tensor_right
      (C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2 (hC D' E').2
        (hC _ _).2)
      (C.isLeftTwist_leftVacuumTwist D).comp_right (C.isLeftTwist_leftVacuumTwist D').comp_right
      (C.isLeftTwist_leftVacuumTwist _).comp_right
      (fun x x' => Operations.Twisting.comparison_vacuumTwist hT X X' x x') hTf hTf' hTTf
      (fun ξ ξ' η h => Operations.whiskerRightMap_tmul _
        ((congrArg DefectHom.tgt hμ.2.1).trans rfl) w ξ ξ' η h) v
  let Tc : (C.op.whiskerRight (C.op.leftUnit D) E).sector.space →L[ℂ]
      (C.op.vacuum XY.defect).sector.space := T.toLinearIsometry.toContinuousLinearMap
  let Tc' : (C.op.whiskerRight (C.op.leftUnit D') E').sector.space →L[ℂ]
      (C.op.vacuum XY'.defect).sector.space := T'.toLinearIsometry.toContinuousLinearMap
  let a₂c : (C.op.vacuum XY.defect).sector.space →L[ℂ]
      (C.op.leftUnitObj XY).sector.sector.space := a₂.toLinearIsometry.toContinuousLinearMap
  let a₂c' : (C.op.vacuum XY'.defect).sector.space →L[ℂ]
      (C.op.leftUnitObj XY').sector.sector.space := a₂'.toLinearIsometry.toContinuousLinearMap
  have hv : (C.idExpandLeft X Y rfl).hom.toCLM = a₂c ∘L Tc :=
    ContinuousLinearMap.ext fun v => hTv v
  have hv' : (C.idExpandLeft X' Y' rfl).hom.toCLM = a₂c' ∘L Tc' :=
    ContinuousLinearMap.ext fun v => hTv' v
  have hw : ∀ z, map (C.idExpandLeft X Y rfl).hom.toCLM (C.idExpandLeft X' Y' rfl).hom.toCLM z =
      map a₂c a₂c' (map Tc Tc' z) := fun z =>
    (congrArg₂ (fun f g => map f g z) hv hv').trans
      (DFunLike.congr_fun (HilbertTensor.map_comp _ _ _ _) z)
  have hn : ∀ v, SectorHom.toCLM ((C.op.leftTwisting C.isLeftTwist).functor.map s)
      (C.leftVacuumTwist _ v) = bT (SectorHom.toCLM (C.op.vacuumFunctor.map s) v) :=
    twist_comp_vacuumFunctor (d := s) (u := C.leftTwist _) (u' := C.leftTwist _)
      (k := SectorHom.toCLM ((C.op.leftTwisting C.isLeftTwist).functor.map s)) hst
  let ν := Operations.Twisting.comparison hT XY XY'
  show ν.toCLM ((SectorObj.tensorMap (C.idExpandLeft X Y rfl).hom
      (C.idExpandLeft X' Y' rfl).hom).toCLM _) =
    SectorHom.toCLM ((C.op.leftTwisting C.isLeftTwist).functor.map s)
      ((C.idExpandLeft (DefectObj.tensor X X') (DefectObj.tensor Y Y') rfl).hom.toCLM (k.toCLM v))
  refine ((congrArg ν.toCLM ((SectorObj.tensorMap_apply_map _ _ _).trans
      (congrArg _ ((hw z).trans (congrArg _ hz.symm))))).trans
    ((Operations.Twisting.comparison_map_vacuumTwist hT XY XY' (a := a₂c) (b := a₂c')
      (fun _ => rfl) (fun _ => rfl) _).trans (congrArg bT
        ((C.op.vacuumTensorSpace XY XY').symm_apply_apply _)))).trans ?_
  exact ((congrArg (SectorHom.toCLM ((C.op.leftTwisting C.isLeftTwist).functor.map s))
    (hTTv _)).trans (hn _)).symm

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The right identity expansion is monoidal.** -/
theorem splitWhiskerLeft_idExpandRight
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    letI R := (C.op.rightTwisting C.isRightTwist).functor
    letI μR := Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
    ∀ (w : DefectHom.tgt (𝟙 (DefectObj.tensor X X')) ≫
          eqToHom (Operations.tensor_composable e e') =
        eqToHom (Operations.tensor_leftWhiskerable (H := R.obj Y) (H' := R.obj Y') e e') ≫
          SectorHom.src (μR Y Y')),
      C.op.splitWhiskerLeft C.middleSplitting (H := R.obj Y) (H' := R.obj Y') e e' ≫
          SectorObj.tensorMap (C.idExpandRight X Y e).hom (C.idExpandRight X' Y' e').hom ≫
            μR (C.op.compObj X Y e) (C.op.compObj X' Y' e') =
        C.op.whiskerLeftMap (Operations.tensor_leftWhiskerable (H := R.obj Y) (H' := R.obj Y') e e')
            (Y' := DefectObj.tensor X X') (H' := R.obj (DefectObj.tensor Y Y'))
            (Operations.tensor_composable e e') (𝟙 (DefectObj.tensor X X')) (μR Y Y') w ≫
          (C.idExpandRight (DefectObj.tensor X X') (DefectObj.tensor Y Y')
              (Operations.tensor_composable e e')).hom ≫
            R.map (C.op.splitTensor e e') := by
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  intro w
  obtain ⟨A, B, D⟩ := X
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₁, F, E⟩ := Y
  obtain ⟨B₁', F', E'⟩ := Y'
  change B = B₁ at e
  change B' = B₁' at e'
  subst e e'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨B, F, E⟩
  let Y' : DefectObj := ⟨B', F', E'⟩
  let XY := C.op.compObj X Y rfl
  let XY' := C.op.compObj X' Y' rfl
  let hT := C.op.rightUnit_isTensorCompatible C.isRightTwist
  let s := C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl
  let k := C.op.whiskerLeftMap (H := SectorObj.tensor (C.op.rightUnitObj Y) (C.op.rightUnitObj Y'))
    (H' := C.op.rightUnitObj (DefectObj.tensor Y Y')) (Y := DefectObj.tensor X X')
    (Y' := DefectObj.tensor X X') rfl rfl (𝟙 _) (Operations.Twisting.comparison hT Y Y') w
  have hμ := Operations.Twisting.isTwistHom_comparison hT Y Y'
  have hν := Operations.Twisting.isTwistHom_comparison hT XY XY'
  obtain ⟨hsu, hsl, hst⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec s
  obtain ⟨hu, hl, hW⟩ := C.rightExpansionIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := C.rightExpansionIso_spec D' E'
  obtain ⟨hu'', hl'', hW''⟩ := C.rightExpansionIso_spec (DefectObj.tensor X X').defect
    (DefectObj.tensor Y Y').defect
  refine SectorObj.hom_ext ?_ ?_ ?_
  · have wμ := comp_eqToHom_of_id
      (show DefectHom.tgt (𝟙 (DefectObj.tensor X X')) = NetIso.id _ from rfl)
      (hT.src_comparison Y Y')
    refine (map_comp₃_eq upperFunctor (C.op.upper_splitWhiskerLeft C.middleSplitting _ _)
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap hu hu')) hν.1).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor
        ((C.op.upper_whiskerLeftMap _ _ _ _ w).trans
          (C.op.compMap_congr (X := DefectObj.tensor X X') (X' := DefectObj.tensor X X') (e := rfl)
            (e' := rfl) rfl hμ.1 _ wμ)) hu'' hsu).symm)
    exact C.op.compAssocIso_rightPair (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl
      (C.op.isRightPairComparison_μ Y Y') (C.op.isRightPairComparison_μ XY XY') wμ
  · refine (map_comp₃_eq lowerFunctor (C.op.lower_splitWhiskerLeft C.middleSplitting _ _)
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hl hl').trans
        (DefectObj.tensorMap_id _ _))) hν.2.1).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor
        ((C.op.lower_whiskerLeftMap _ _ _ _ w).trans ((C.op.compMap_congr rfl hμ.2.1 _ rfl).trans
          (C.op.compMap_id _ _))) hl'' hsl).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  obtain ⟨T, hTf, hTv⟩ := hW.exists_transfer (C.isRightTwist_rightVacuumTwist E)
  obtain ⟨T', hTf', hTv'⟩ := hW'.exists_transfer (C.isRightTwist_rightVacuumTwist E')
  obtain ⟨TT, hTTf, hTTv⟩ := hW''.exists_transfer
    (C.isRightTwist_rightVacuumTwist (DefectObj.tensor Y Y').defect)
  refine ContinuousLinearMap.ext fun v => ?_
  let a₂ := C.rightVacuumTwist XY.defect
  let a₂' := C.rightVacuumTwist XY'.defect
  let bT := C.rightVacuumTwist (DefectObj.tensor XY XY').defect
  let z := SectorObj.space (C.op.whiskerLeftObj X (C.op.rightUnitObj Y) rfl)
    (C.op.whiskerLeftObj X' (C.op.rightUnitObj Y') rfl)
    ((C.op.splitWhiskerLeft C.middleSplitting (H := C.op.rightUnitObj Y)
      (H' := C.op.rightUnitObj Y') (Y := X) (Y' := X') rfl rfl).toCLM v)
  have hz : C.op.vacuumSplit D E D' E' (TT (k.toCLM v)) =
      map (T.toContinuousLinearEquiv :
          (C.op.whiskerLeft D (C.op.rightUnit E)).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv :
          (C.op.whiskerLeft D' (C.op.rightUnit E')).sector.space →L[ℂ] _) z :=
    IsFusionTransfer.tensor_left
      (C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2 (hC D' E').2
        (hC _ _).2)
      (fun x x' => Operations.Twisting.comparison_vacuumTwist hT Y Y' x x') hTf hTf' hTTf
      (fun ξ η => Operations.whiskerLeftMap_tmul _
        ((congrArg DefectHom.src hμ.2.1).trans rfl) w ξ η) v
  let Tc : (C.op.whiskerLeft D (C.op.rightUnit E)).sector.space →L[ℂ]
      (C.op.vacuum XY.defect).sector.space := T.toLinearIsometry.toContinuousLinearMap
  let Tc' : (C.op.whiskerLeft D' (C.op.rightUnit E')).sector.space →L[ℂ]
      (C.op.vacuum XY'.defect).sector.space := T'.toLinearIsometry.toContinuousLinearMap
  let a₂c : (C.op.vacuum XY.defect).sector.space →L[ℂ]
      (C.op.rightUnitObj XY).sector.sector.space := a₂.toLinearIsometry.toContinuousLinearMap
  let a₂c' : (C.op.vacuum XY'.defect).sector.space →L[ℂ]
      (C.op.rightUnitObj XY').sector.sector.space := a₂'.toLinearIsometry.toContinuousLinearMap
  have hv : (C.idExpandRight X Y rfl).hom.toCLM = a₂c ∘L Tc :=
    ContinuousLinearMap.ext fun v => hTv v
  have hv' : (C.idExpandRight X' Y' rfl).hom.toCLM = a₂c' ∘L Tc' :=
    ContinuousLinearMap.ext fun v => hTv' v
  have hw : ∀ z, map (C.idExpandRight X Y rfl).hom.toCLM (C.idExpandRight X' Y' rfl).hom.toCLM z =
      map a₂c a₂c' (map Tc Tc' z) := fun z =>
    (congrArg₂ (fun f g => map f g z) hv hv').trans
      (DFunLike.congr_fun (HilbertTensor.map_comp _ _ _ _) z)
  have hn : ∀ v, SectorHom.toCLM ((C.op.rightTwisting C.isRightTwist).functor.map s)
      (C.rightVacuumTwist _ v) = bT (SectorHom.toCLM (C.op.vacuumFunctor.map s) v) :=
    twist_comp_vacuumFunctor (d := s) (u := C.rightTwist _) (u' := C.rightTwist _)
      (k := SectorHom.toCLM ((C.op.rightTwisting C.isRightTwist).functor.map s)) hst
  let ν := Operations.Twisting.comparison hT XY XY'
  show ν.toCLM ((SectorObj.tensorMap (C.idExpandRight X Y rfl).hom
      (C.idExpandRight X' Y' rfl).hom).toCLM _) =
    SectorHom.toCLM ((C.op.rightTwisting C.isRightTwist).functor.map s)
      ((C.idExpandRight (DefectObj.tensor X X') (DefectObj.tensor Y Y') rfl).hom.toCLM (k.toCLM v))
  refine ((congrArg ν.toCLM ((SectorObj.tensorMap_apply_map _ _ _).trans
      (congrArg _ ((hw z).trans (congrArg _ hz.symm))))).trans
    ((Operations.Twisting.comparison_map_vacuumTwist hT XY XY' (a := a₂c) (b := a₂c')
      (fun _ => rfl) (fun _ => rfl) _).trans (congrArg bT
        ((C.op.vacuumTensorSpace XY XY').symm_apply_apply _)))).trans ?_
  exact ((congrArg (SectorHom.toCLM ((C.op.rightTwisting C.isRightTwist).functor.map s))
    (hTTv _)).trans (hn _)).symm

end Choices

end FieldTheoryResults.ConformalNets
