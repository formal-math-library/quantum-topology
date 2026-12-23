/-
The flip and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.IdentityAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTensor

/-!
# The flip is monoidal

The flip is the flip operator of the gap shift, read through two transfers to the fused vacuum
sector. With positive presentations transfers out of whiskers of tensor products are tensor
products of transfers, and the flip operator of a tensor product is the tensor product of the two
flip operators, so the flip at a pair of tensor products is the tensor product of the two flips.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.splitWhiskerRight_flip`: the flip.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (C : Choices)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The flip is monoidal**: a morphism between the whiskers of tensor products of identity
sectors that the comparisons of identity sectors carry to the flip of the tensor products splits
into the two flips. -/
theorem splitWhiskerRight_flip
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    letI L := (C.op.leftTwisting C.isLeftTwist).functor
    letI R := (C.op.rightTwisting C.isRightTwist).functor
    letI μL := Operations.Twisting.comparison (C.op.leftUnit_isTensorCompatible C.isLeftTwist)
    letI μR := Operations.Twisting.comparison (C.op.rightUnit_isTensorCompatible C.isRightTwist)
    ∀ (w₁ : SectorHom.tgt (μR X X') ≫ eqToHom (Operations.tensor_composable e e') =
        eqToHom (Operations.tensor_whiskerable (H := R.obj X) (H' := R.obj X') e e') ≫
          DefectHom.src (𝟙 (DefectObj.tensor Y Y')))
      (w₂ : DefectHom.tgt (𝟙 (DefectObj.tensor X X')) ≫
          eqToHom (Operations.tensor_composable e e') =
        eqToHom (Operations.tensor_leftWhiskerable (H := L.obj Y) (H' := L.obj Y') e e') ≫
          SectorHom.src (μL Y Y'))
      (ψ : C.op.whiskerRightObj (SectorObj.tensor (R.obj X) (R.obj X')) (DefectObj.tensor Y Y')
          (Operations.tensor_whiskerable (H := R.obj X) (H' := R.obj X') e e') ⟶
        C.op.whiskerLeftObj (DefectObj.tensor X X') (SectorObj.tensor (L.obj Y) (L.obj Y'))
          (Operations.tensor_leftWhiskerable (H := L.obj Y) (H' := L.obj Y') e e')),
      ψ ≫ C.op.whiskerLeftMap
            (Operations.tensor_leftWhiskerable (H := L.obj Y) (H' := L.obj Y') e e')
            (Y' := DefectObj.tensor X X') (H' := L.obj (DefectObj.tensor Y Y'))
            (Operations.tensor_composable e e') (𝟙 (DefectObj.tensor X X')) (μL Y Y') w₂ =
        C.op.whiskerRightMap (Operations.tensor_whiskerable (H := R.obj X) (H' := R.obj X') e e')
            (H' := R.obj (DefectObj.tensor X X')) (Operations.tensor_composable e e')
            (μR X X') (𝟙 (DefectObj.tensor Y Y')) w₁ ≫
          (C.flip (DefectObj.tensor X X') (DefectObj.tensor Y Y')
            (Operations.tensor_composable e e')).hom →
      C.op.splitWhiskerRight C.middleSplitting (H := R.obj X) (H' := R.obj X') e e' ≫
          SectorObj.tensorMap (C.flip X Y e).hom (C.flip X' Y' e').hom =
        ψ ≫ C.op.splitWhiskerLeft C.middleSplitting (H := L.obj Y) (H' := L.obj Y') e e' := by
  let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  intro w₁ w₂ ψ hψ
  obtain ⟨A, B, D⟩ := X
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₁, N, E⟩ := Y
  obtain ⟨B₁', N', E'⟩ := Y'
  change B = B₁ at e
  change B' = B₁' at e'
  subst e e'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨B, N, E⟩
  let Y' : DefectObj := ⟨B', N', E'⟩
  let XT := DefectObj.tensor X X'
  let YT := DefectObj.tensor Y Y'
  let hTL := C.op.leftUnit_isTensorCompatible C.isLeftTwist
  let hTR := C.op.rightUnit_isTensorCompatible C.isRightTwist
  have hμR := Operations.Twisting.isTwistHom_comparison hTR X X'
  have hμL := Operations.Twisting.isTwistHom_comparison hTL Y Y'
  obtain ⟨hu, hl⟩ := C.flip_boundary D E
  obtain ⟨hu', hl'⟩ := C.flip_boundary D' E'
  obtain ⟨hu'', hl''⟩ := C.flip_boundary XT.defect YT.defect
  have wR := comp_eqToHom_of_id (hTR.tgt_comparison X X')
    (show DefectHom.src (𝟙 YT) = NetIso.id _ from rfl)
  have wL := comp_eqToHom_of_id (show DefectHom.tgt (𝟙 XT) = NetIso.id _ from rfl)
    (hTL.src_comparison Y Y')
  refine SectorObj.hom_ext ?_ ?_ ?_
  · refine ((upperFunctor.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (C.op.upper_splitWhiskerRight C.middleSplitting _ _)
        ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap hu hu')))).trans
      (Eq.trans ?_ ((upperFunctor.map_comp _ _).trans
        (congrArg (_ ≫ ·) (C.op.upper_splitWhiskerLeft C.middleSplitting _ _))).symm)
    refine C.op.compAssocIso_middlePair D E D' E' (C.op.isRightPairComparison_μ X X')
      (C.op.isLeftPairComparison_μ Y Y') wR wL (upperFunctor.map ψ) ?_
    exact ((congrArg (_ ≫ ·) ((C.op.upper_whiskerLeftMap _ _ _ _ w₂).trans
        (C.op.compMap_congr (X := XT) (X' := XT) (e := rfl) (e' := rfl) rfl hμL.1 _ wL))).symm.trans
      (upperFunctor.map_comp _ _).symm).trans ((congrArg upperFunctor.map hψ).trans
        ((upperFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
          ((C.op.upper_whiskerRightMap _ _ _ _ w₁).trans
            (C.op.compMap_congr (Y := YT) (Y' := YT) (e := rfl) (e' := rfl) hμR.1 rfl _ wR))
          hu'')))
  · have hψl : lowerFunctor.map ψ = 𝟙 _ := by
      refine (Category.comp_id _).symm.trans (((congrArg (_ ≫ ·)
        ((C.op.lower_whiskerLeftMap _ _ _ _ w₂).trans ((C.op.compMap_congr rfl hμL.2.1 _ rfl).trans
          (C.op.compMap_id _ _)))).symm.trans (lowerFunctor.map_comp _ _).symm).trans
            ((congrArg lowerFunctor.map hψ).trans ((lowerFunctor.map_comp _ _).trans
              ((congrArg₂ (· ≫ ·) ((C.op.lower_whiskerRightMap _ _ _ _ w₁).trans
                ((C.op.compMap_congr hμR.2.1 rfl _ rfl).trans (C.op.compMap_id _ _))) hl'').trans
                  (Category.comp_id _)))))
    exact ((lowerFunctor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (C.op.lower_splitWhiskerRight C.middleSplitting _ _)
        ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hl hl').trans
          (DefectObj.tensorMap_id _ _)))).trans (Category.comp_id _))).trans
      ((lowerFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hψl
        (C.op.lower_splitWhiskerLeft C.middleSplitting _ _)).trans (Category.id_comp _))).symm
  obtain ⟨F, T₁, T₂, hF, hT₁, hT₂, hW⟩ := (C.flipIso_spec D E).2.2
  obtain ⟨F', T₁', T₂', hF', hT₁', hT₂', hW'⟩ := (C.flipIso_spec D' E').2.2
  obtain ⟨FT, T₁T, T₂T, hFT, hT₁T, hT₂T, hWT⟩ := (C.flipIso_spec XT.defect YT.defect).2.2
  refine ContinuousLinearMap.ext fun v => ?_
  let kR := C.op.whiskerRightMap
    (H := SectorObj.tensor (C.op.rightUnitObj X) (C.op.rightUnitObj X'))
    (H' := C.op.rightUnitObj XT) (Y := YT) (Y' := YT) rfl rfl
    (Operations.Twisting.comparison hTR X X') (𝟙 _) w₁
  let kL := C.op.whiskerLeftMap (H := SectorObj.tensor (C.op.leftUnitObj Y) (C.op.leftUnitObj Y'))
    (H' := C.op.leftUnitObj YT) (Y := XT) (Y' := XT) rfl rfl (𝟙 _)
    (Operations.Twisting.comparison hTL Y Y') w₂
  let zR := SectorObj.space (C.op.whiskerRightObj (C.op.rightUnitObj X) Y rfl)
    (C.op.whiskerRightObj (C.op.rightUnitObj X') Y' rfl)
    ((C.op.splitWhiskerRight C.middleSplitting (H := C.op.rightUnitObj X)
      (H' := C.op.rightUnitObj X') (Y := Y) (Y' := Y') rfl rfl).toCLM v)
  let zL := SectorObj.space (C.op.whiskerLeftObj X (C.op.leftUnitObj Y) rfl)
    (C.op.whiskerLeftObj X' (C.op.leftUnitObj Y') rfl)
    ((C.op.splitWhiskerLeft C.middleSplitting (H := C.op.leftUnitObj Y)
      (H' := C.op.leftUnitObj Y') (Y := X) (Y' := X') rfl rfl).toCLM (ψ.toCLM v))
  have hp := C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2 (hC D' E').2
    (hC XT.defect YT.defect).2
  have hb := fun {A B : FiniteNet} (D : Defect A B) =>
    (C.isRightTwist_rightVacuumTwist D).comp_right fun _ hy => C.gap.right_translation hy
  let T₁c : (C.op.whiskerRight (C.op.rightUnit D) E).sector.space →L[ℂ]
      (C.op.vacuum (C.op.comp D E)).sector.space := T₁.toContinuousLinearEquiv
  let T₁c' : (C.op.whiskerRight (C.op.rightUnit D') E').sector.space →L[ℂ]
      (C.op.vacuum (C.op.comp D' E')).sector.space := T₁'.toContinuousLinearEquiv
  let T₂c : (C.op.whiskerLeft D (C.op.leftUnit E)).sector.space →L[ℂ]
      (C.op.vacuum (C.op.comp D E)).sector.space := T₂.toContinuousLinearEquiv
  let T₂c' : (C.op.whiskerLeft D' (C.op.leftUnit E')).sector.space →L[ℂ]
      (C.op.vacuum (C.op.comp D' E')).sector.space := T₂'.toContinuousLinearEquiv
  let W := SectorHom.toCLM (C.flip X Y rfl).hom
  let W' := SectorHom.toCLM (C.flip X' Y' rfl).hom
  have hzR : C.op.vacuumSplit D E D' E' (T₁T (kR.toCLM v)) = map T₁c T₁c' zR :=
    IsFusionTransfer.tensor_right hp (hb D) (hb D') (hb _)
      (fun x x' => Operations.Twisting.comparison_vacuumTwist hTR X X' x x') hT₁ hT₁' hT₁T
      (fun ξ ξ' η h => Operations.whiskerRightMap_tmul _
        ((congrArg DefectHom.tgt hμR.2.1).trans rfl) w₁ ξ ξ' η h) v
  have hzL : C.op.vacuumSplit D E D' E' (T₂T (kL.toCLM (ψ.toCLM v))) = map T₂c T₂c' zL :=
    IsFusionTransfer.tensor_left hp
      (fun x x' => Operations.Twisting.comparison_vacuumTwist hTL Y Y' x x') hT₂ hT₂' hT₂T
      (fun ξ η => Operations.whiskerLeftMap_tmul _
        ((congrArg DefectHom.src hμL.2.1).trans rfl) w₂ ξ η) (ψ.toCLM v)
  have hk : T₂T (kL.toCLM (ψ.toCLM v)) = FT (T₁T (kR.toCLM v)) :=
    (congrArg T₂T (congrArg (fun t => SectorHom.toCLM t v) hψ :)).trans (hWT _)
  have hv : T₂c ∘L W = F ∘L T₁c := ContinuousLinearMap.ext fun v => hW v
  have hv' : T₂c' ∘L W' = F' ∘L T₁c' := ContinuousLinearMap.ext fun v => hW' v
  have hmap : ∀ z, map T₂c T₂c' (map W W' z) = map F F' (map T₁c T₁c' z) := fun z =>
    (DFunLike.congr_fun (HilbertTensor.map_comp T₂c W T₂c' W') z).symm.trans
      ((congrArg₂ (fun f g => map f g z) hv hv').trans
          (DFunLike.congr_fun (HilbertTensor.map_comp F T₁c F' T₁c') z))
  have hz : map T₂c T₂c' (map W W' zR) = map T₂c T₂c' zL :=
    ((hmap zR).trans ((congrArg (map F F') hzR.symm).trans
      ((DFunLike.congr_fun (hF.vacuumSplit hF' hFT) _).symm.trans
        (congrArg (C.op.vacuumSplit D E D' E') hk.symm)))).trans hzL
  have hinj : ∀ z z', map T₂c T₂c' z = map T₂c T₂c' z' → z = z' := by
    intro z z' h
    have h₀ : ∀ z, map T₂.symm.toLinearIsometry.toContinuousLinearMap
        T₂'.symm.toLinearIsometry.toContinuousLinearMap (map T₂c T₂c' z) = z := fun z =>
      (DFunLike.congr_fun (HilbertTensor.map_comp _ T₂c _ T₂c') z).symm.trans
        ((congrArg₂ (fun f g => map f g z) (ContinuousLinearMap.ext T₂.symm_apply_apply)
          (ContinuousLinearMap.ext T₂'.symm_apply_apply)).trans
            (DFunLike.congr_fun HilbertTensor.map_one z))
    exact (h₀ z).symm.trans ((congrArg _ h).trans (h₀ z'))
  show (SectorObj.tensorMap (C.flip X Y rfl).hom (C.flip X' Y' rfl).hom).toCLM _ = _
  exact (SectorObj.tensorMap_apply_map _ _ _).trans
    ((LinearIsometryEquiv.symm_apply_eq _).2 (hinj _ _ hz))

end Choices

end FieldTheoryResults.ConformalNets
