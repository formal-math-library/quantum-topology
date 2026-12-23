/-
The vertical identity expansions and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.PassVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightExchange

/-!
# The vertical identity expansions are monoidal

When the presentations are positive for real left gap units, the expansion at a pair of tensor
products of defects is the tensor product of the two expansions, through the comparisons of
whiskers, of vacuum sectors and of composites.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.splitWhiskerRight_expandRight`: the right expansion.
* `FieldTheoryResults.ConformalNets.Choices.splitWhiskerLeft_expandLeft`: the left expansion.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (C : Choices)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The right expansion is monoidal.** -/
theorem splitWhiskerRight_expandRight
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (w : SectorHom.tgt (C.op.vacuumComparison X X') ≫ eqToHom (Operations.tensor_composable e e') =
      eqToHom (Operations.tensor_whiskerable (H := C.op.vacuumFunctor.obj X)
        (H' := C.op.vacuumFunctor.obj X') e e') ≫ DefectHom.src (𝟙 (DefectObj.tensor Y Y'))) :
    C.op.splitWhiskerRight C.middleSplitting (H := C.op.vacuumFunctor.obj X)
          (H' := C.op.vacuumFunctor.obj X') e e' ≫
        SectorObj.tensorMap (C.expandRight e).hom (C.expandRight e').hom ≫
          C.op.vacuumComparison (C.op.compObj X Y e) (C.op.compObj X' Y' e') =
      C.op.whiskerRightMap (Operations.tensor_whiskerable (H := C.op.vacuumFunctor.obj X)
            (H' := C.op.vacuumFunctor.obj X') e e') (Operations.tensor_composable e e')
          (C.op.vacuumComparison X X') (𝟙 (DefectObj.tensor Y Y')) w ≫
        (C.expandRight (Operations.tensor_composable e e')).hom ≫
          C.op.vacuumFunctor.map (C.op.splitTensor e e') := by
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
  let H := C.op.vacuumFunctor.obj X
  let H' := C.op.vacuumFunctor.obj X'
  let q := C.op.vacuumComparison X X'
  have hb := C.expandRight_boundary (X := X) (Y := Y) rfl
  have hb' := C.expandRight_boundary (X := X') (Y := Y') rfl
  have hb'' := C.expandRight_boundary (X := DefectObj.tensor X X') (Y := DefectObj.tensor Y Y') rfl
  have hs := C.op.vacuumFunctor_map_boundary
    (C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl)
  refine SectorObj.hom_ext ?_ ?_ ?_
  · refine (map_comp₃_eq upperFunctor (C.op.upper_splitWhiskerRight C.middleSplitting _ _)
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hb.1 hb'.1).trans
        (DefectObj.tensorMap_id _ _))) (C.op.upper_vacuumComparison _ _)).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor
        ((C.op.upper_whiskerRightMap _ _ _ _ w).trans ((C.op.compMap_congr
          (C.op.upper_vacuumComparison X X') rfl _ rfl).trans (C.op.compMap_id _ _)))
        hb''.1 hs.1).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  · refine (map_comp₃_eq lowerFunctor (C.op.lower_splitWhiskerRight C.middleSplitting _ _)
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hb.2 hb'.2).trans
        (DefectObj.tensorMap_id _ _))) (C.op.lower_vacuumComparison _ _)).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor
        ((C.op.lower_whiskerRightMap _ _ _ _ w).trans ((C.op.compMap_congr
          (C.op.lower_vacuumComparison X X') rfl _ rfl).trans (C.op.compMap_id _ _)))
        hb''.2 hs.2).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  refine ext_horizontalFusion_tensor (V := C.op.castVacuumSpace (Y := Y) (Y' := Y') rfl rfl)
    (SectorObj.isTensor H H') (C.middleSplitting.isTensorSplit B B')
    (C.op.rightFusion (SectorObj.tensor H H').sector
      (castSrc (Operations.tensor_whiskerable (H := H) (H' := H') (Y := Y) (Y' := Y') rfl rfl)))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  -- the comparison of the vacuum sectors on a bounded vector
  have ht : SectorHom.tgt q = NetIso.id _ :=
    congrArg DefectHom.tgt (C.op.upper_vacuumComparison X X')
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.middle (B.tensor B'))
    (C.op.middle (B.tensor B')) ((SectorHom.tgt q).hom gluingInterval)
    ((SectorHom.tgt q).bijective _)
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ := hW.eq_refl
    (NormalStarAlgHom.ext fun y => congrArg (fun α : NetIso _ _ => α.hom gluingInterval y) ht)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (SectorObj.tensor H H').sector.sector.firstBimodule)
    (X' := (C.op.vacuumFunctor.obj (DefectObj.tensor X X')).sector.sector.firstBimodule)
    (f := q.toCLM) ((SectorHom.tgt q).bijective gluingInterval) hW.right
    (SectorHom.comm_first (H := (SectorObj.tensor H H').sector)
      (H' := (C.op.vacuumFunctor.obj (DefectObj.tensor X X')).sector) q _ rfl) ξ
  have hξV : ∀ v, C.op.vacuumTensorSpace X X' (ξ'.1 v) =
      map ξ₁.1 ξ₂.1 (C.middleSplitting.iso B B' v) := fun v => by
    refine ((congrArg (C.op.vacuumTensorSpace X X') ((hξ' v).trans ?_)).trans
      ((C.op.vacuumTensorSpace X X').apply_symm_apply _)).trans (hξ v)
    exact (congrArg q.toCLM ((SectorObj.space H H').symm_apply_apply (ξ.1 v)).symm).trans
      (C.op.vacuumTensorSpace_symm X X' _).symm
  let η := (C.op.castVacuumSpace (Y := Y) (Y' := Y') rfl rfl).symm (tensorVector η₁ η₂)
  have hcast : C.op.vacuumFunctor.map (castHom _ _ (SectorHom.tgt q)
      (𝟙 (DefectObj.tensor Y Y')) w) = 𝟙 _ :=
    (congrArg C.op.vacuumFunctor.map (castHom_eq_self _ _ w)).trans
      (C.op.vacuumFunctor.map_id _)
  have hright : (C.op.whiskerRightMap _ _ q (𝟙 (DefectObj.tensor Y Y')) w).toCLM
      ((C.op.rightFusion _ _).iso ((C.op.rightFusion _ _).product.tmul ξ η)) =
      (C.op.rightFusion (C.op.vacuum (DefectObj.tensor X X').defect)
          (DefectObj.tensor Y Y').defect).iso
        ((C.op.rightFusion (C.op.vacuum (DefectObj.tensor X X').defect)
          (DefectObj.tensor Y Y').defect).product.tmul ξ' η) :=
    (C.op.whiskerRightMap_apply _ _ q _ w hW ξ ξ' hξ' η).trans
      (congrArg (fun z => (C.op.rightFusion _ _).iso ((C.op.rightFusion _ _).product.tmul ξ' z))
        ((congrArg (fun f : SectorHom _ _ => f.toCLM η) hcast).trans rfl))
  have hval : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N)
      (ξ : (C.op.middle B).boundedVectors (C.op.vacuum D).sector.firstBimodule)
      (η : (C.op.vacuum E).sector.space),
      (C.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl).hom.toCLM
          ((C.op.rightFusion (C.op.vacuum D) E).iso
            ((C.op.rightFusion (C.op.vacuum D) E).product.tmul ξ η)) =
        (C.presentation D E).iso ((C.presentation D E).product.tmul ξ η) := fun D E ξ η =>
    ((exists_fusionComparison (C.op.rightFusion (C.op.vacuum D) E)
      (C.presentation D E)).choose_spec.2.2).apply_id (fun _ => rfl) ξ ξ η fun _ => rfl
  have hint := C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2
    (hC D' E').2 (hC _ _).2 ξ₁ ξ₂ ξ' η₁ η₂ hξV
  refine ((congrArg (fun z => (C.op.vacuumComparison _ _).toCLM ((SectorObj.tensorMap
      (C.expandRight (X := X) (Y := Y) rfl).hom
      (C.expandRight (X := X') (Y := Y') rfl).hom).toCLM z))
      (C.op.splitWhiskerRight_apply C.middleSplitting (H := H) (H' := H') (Y := Y) (Y' := Y')
        rfl rfl hξ η₁ η₂)).trans ?_).trans
    ((congrArg (fun z => (C.op.vacuumFunctor.map
      (C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl)).toCLM
        ((C.expandRight (X := DefectObj.tensor X X') (Y := DefectObj.tensor Y Y') rfl).hom.toCLM z))
      hright).trans (congrArg _ (hval _ _ ξ' η))).symm
  refine ((congrArg (C.op.vacuumComparison _ _).toCLM ((SectorObj.tensorMap_apply _ _ _ _).trans
    (congrArg₂ (fun a b => (SectorObj.space _ _).symm (tensorVector a b))
      (hval D E ξ₁ η₁) (hval D' E' ξ₂ η₂)))).trans
    (C.op.vacuumTensorSpace_symm _ _ _).symm).trans ?_
  exact (LinearIsometryEquiv.symm_apply_eq _).2 hint.symm

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The left expansion is monoidal.** -/
theorem splitWhiskerLeft_expandLeft
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (w : (DefectHom.tgt (𝟙 (DefectObj.tensor X X'))) ≫
        eqToHom (Operations.tensor_composable e e') =
      eqToHom (Operations.tensor_leftWhiskerable (H := C.op.vacuumFunctor.obj Y)
        (H' := C.op.vacuumFunctor.obj Y') e e') ≫ SectorHom.src (C.op.vacuumComparison Y Y')) :
    C.op.splitWhiskerLeft C.middleSplitting (H := C.op.vacuumFunctor.obj Y)
          (H' := C.op.vacuumFunctor.obj Y') e e' ≫
        SectorObj.tensorMap (C.expandLeft e).hom (C.expandLeft e').hom ≫
          C.op.vacuumComparison (C.op.compObj X Y e) (C.op.compObj X' Y' e') =
      C.op.whiskerLeftMap (Operations.tensor_leftWhiskerable (H := C.op.vacuumFunctor.obj Y)
            (H' := C.op.vacuumFunctor.obj Y') e e')
          (Operations.tensor_composable e e' :
            (DefectObj.tensor X X').tgt = (C.op.vacuumFunctor.obj (DefectObj.tensor Y Y')).src)
          (𝟙 (DefectObj.tensor X X')) (C.op.vacuumComparison Y Y') w ≫
        (C.expandLeft (Operations.tensor_composable e e')).hom ≫
          C.op.vacuumFunctor.map (C.op.splitTensor e e') := by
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
  let H := C.op.vacuumFunctor.obj Y
  let H' := C.op.vacuumFunctor.obj Y'
  let q := C.op.vacuumComparison Y Y'
  have hb := C.expandLeft_boundary (X := X) (Y := Y) rfl
  have hb' := C.expandLeft_boundary (X := X') (Y := Y') rfl
  have hb'' := C.expandLeft_boundary (X := DefectObj.tensor X X') (Y := DefectObj.tensor Y Y') rfl
  have hs := C.op.vacuumFunctor_map_boundary
    (C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl)
  refine SectorObj.hom_ext ?_ ?_ ?_
  · refine (map_comp₃_eq upperFunctor (C.op.upper_splitWhiskerLeft C.middleSplitting _ _)
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hb.1 hb'.1).trans
        (DefectObj.tensorMap_id _ _))) (C.op.upper_vacuumComparison _ _)).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor
        ((C.op.upper_whiskerLeftMap _ _ _ _ w).trans ((C.op.compMap_congr rfl
          (C.op.upper_vacuumComparison Y Y') _ rfl).trans (C.op.compMap_id _ _)))
        hb''.1 hs.1).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  · refine (map_comp₃_eq lowerFunctor (C.op.lower_splitWhiskerLeft C.middleSplitting _ _)
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap hb.2 hb'.2).trans
        (DefectObj.tensorMap_id _ _))) (C.op.lower_vacuumComparison _ _)).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor
        ((C.op.lower_whiskerLeftMap _ _ _ _ w).trans ((C.op.compMap_congr rfl
          (C.op.lower_vacuumComparison Y Y') _ rfl).trans (C.op.compMap_id _ _)))
        hb''.2 hs.2).symm)
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  refine ext_horizontalFusion_tensor (V := castSectorSpace (H := H) (H' := H') rfl rfl)
    (C.op.isTensor_vacuumTensorSpace X X') (C.middleSplitting.isTensorSplit B B')
    (C.op.leftFusion (DefectObj.tensor X X').defect
      (castSector (Operations.tensor_leftWhiskerable (H := H) (H' := H') (Y := X) (Y' := X')
        rfl rfl)))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.middle (B.tensor B'))
    (C.op.middle (B.tensor B')) ((DefectHom.tgt (𝟙 (DefectObj.tensor X X'))).hom gluingInterval)
    ((DefectHom.tgt (𝟙 (DefectObj.tensor X X'))).bijective _)
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ := hW.eq_refl (NormalStarAlgHom.ext fun y => rfl)
  have hξ' : ∀ v, ξ.1 (LinearIsometryEquiv.refl ℂ _ v) =
      (C.op.vacuumFunctor.map (𝟙 (DefectObj.tensor X X'))).toCLM (ξ.1 v) := fun v =>
    (congrArg (fun f : SectorHom _ _ => f.toCLM (ξ.1 v)) (C.op.vacuumFunctor.map_id _)).symm
  let η := (castSectorSpace (H := H) (H' := H') rfl rfl).symm (tensorVector η₁ η₂)
  have hcast : (castSectorHom _ _ (DefectHom.tgt (𝟙 (DefectObj.tensor X X'))) q w).toCLM η =
      (C.op.vacuumTensorSpace Y Y').symm (tensorVector η₁ η₂) :=
    (congrArg (fun f : SectorHom _ _ => f.toCLM η) (castSectorHom_eq_self _ _ w)).trans
      (C.op.vacuumTensorSpace_symm Y Y' _).symm
  have hleft : (C.op.whiskerLeftMap _ _ (𝟙 (DefectObj.tensor X X')) q w).toCLM
      ((C.op.leftFusion _ _).iso ((C.op.leftFusion _ _).product.tmul ξ η)) =
      (C.op.leftFusion (DefectObj.tensor X X').defect
          (C.op.vacuum (DefectObj.tensor Y Y').defect)).iso
        ((C.op.leftFusion (DefectObj.tensor X X').defect
          (C.op.vacuum (DefectObj.tensor Y Y').defect)).product.tmul ξ
            ((C.op.vacuumTensorSpace Y Y').symm (tensorVector η₁ η₂))) :=
    (C.op.whiskerLeftMap_apply _ _ _ q w hW ξ ξ hξ' η).trans
      (congrArg (fun z => (C.op.leftFusion _ _).iso ((C.op.leftFusion _ _).product.tmul ξ z))
        hcast)
  have hval : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N)
      (ξ : (C.op.middle B).boundedVectors (C.op.vacuum D).sector.firstBimodule)
      (η : (C.op.vacuum E).sector.space),
      (C.expandLeft (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl).hom.toCLM
          ((C.op.leftFusion D (C.op.vacuum E)).iso
            ((C.op.leftFusion D (C.op.vacuum E)).product.tmul ξ η)) =
        (C.presentation D E).iso ((C.presentation D E).product.tmul ξ η) := fun D E ξ η =>
    ((exists_fusionComparison (C.op.leftFusion D (C.op.vacuum E))
      (C.presentation D E)).choose_spec.2.2).apply_id (fun _ => rfl) ξ ξ η fun _ => rfl
  have hint := C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2
    (hC D' E').2 (hC _ _).2 ξ₁ ξ₂ ξ η₁ η₂ hξ
  refine ((congrArg (fun z => (C.op.vacuumComparison _ _).toCLM ((SectorObj.tensorMap
      (C.expandLeft (X := X) (Y := Y) rfl).hom
      (C.expandLeft (X := X') (Y := Y') rfl).hom).toCLM z))
      (C.op.splitWhiskerLeft_apply C.middleSplitting (H := H) (H' := H') (Y := X) (Y' := X')
        rfl rfl hξ η₁ η₂)).trans ?_).trans
    ((congrArg (fun z => (C.op.vacuumFunctor.map
      (C.op.splitTensor (X := X) (Y := Y) (X' := X') (Y' := Y') rfl rfl)).toCLM
        ((C.expandLeft (X := DefectObj.tensor X X') (Y := DefectObj.tensor Y Y') rfl).hom.toCLM z))
      hleft).trans (congrArg _ (hval _ _ ξ _))).symm
  refine ((congrArg (C.op.vacuumComparison _ _).toCLM ((SectorObj.tensorMap_apply _ _ _ _).trans
    (congrArg₂ (fun a b => (SectorObj.space _ _).symm (tensorVector a b))
      (hval D E ξ₁ η₁) (hval D' E' ξ₂ η₂)))).trans
    (C.op.vacuumTensorSpace_symm _ _ _).symm).trans ?_
  exact (LinearIsometryEquiv.symm_apply_eq _).2 hint.symm

end Choices

end FieldTheoryResults.ConformalNets
