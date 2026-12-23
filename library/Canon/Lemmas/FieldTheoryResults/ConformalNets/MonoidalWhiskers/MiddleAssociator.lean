/-
The associator of a left and a right whisker and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightAssociator

/-!
# The associator of a left and a right whisker is monoidal

The associator of a left and a right whisker of a tensor product of sectors by tensor products of
defects is the tensor product of the associators, read through the comparisons of whiskers of
tensor products. No presentation of fused vacuum sectors enters.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocMiddleIso_tensor`: the compatibility.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)

set_option maxHeartbeats 800000 in
-- two nested horizontal fusions of tensor products make the unifications slow
/-- The operators of the monoidality agree: both send `((ξ ⊗ ξ') ⊠ (η ⊗ η')) ⊠ (ζ ⊗ ζ')` to
`(ξ ⊠ (η ⊠ ζ)) ⊗ (ξ' ⊠ (η' ⊠ ζ'))`. -/
theorem toCLM_whiskerAssocMiddleIso_tensor {X X' Z Z' : DefectObj} {H H' : SectorObj}
    (e₁ : X.tgt = H.src) (e₂ : H.tgt = Z.src) (e₁' : X'.tgt = H'.src) (e₂' : H'.tgt = Z'.src)
    (w : (𝟙 (DefectObj.tensor X X') : DefectObj.tensor X X' ⟶ DefectObj.tensor X X').tgt ≫
        eqToHom (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
          (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁') =
      eqToHom (tensor_leftWhiskerable e₁ e₁') ≫ SectorHom.src
        (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Z Z')
          (tensor_whiskerable e₂ e₂'))
        (O.splitWhiskerRight M e₂ e₂'))
    (w' : SectorHom.tgt (O.splitWhiskerLeft M e₁ e₁') ≫
        eqToHom (tensor_whiskerable e₂ e₂') = eqToHom (tensor_whiskerable e₂ e₂') ≫
          (𝟙 (DefectObj.tensor Z Z') : DefectObj.tensor Z Z' ⟶ DefectObj.tensor Z Z').src) :
    ((O.whiskerAssocMiddleIso (DefectObj.tensor X X') (SectorObj.tensor H H')
          (DefectObj.tensor Z Z') (tensor_leftWhiskerable e₁ e₁')
          (tensor_whiskerable e₂ e₂')).hom ≫
        O.whiskerLeftMap
          (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Z Z')
            (tensor_whiskerable e₂ e₂'))
          (H' := SectorObj.tensor (O.whiskerRightObj H Z e₂) (O.whiskerRightObj H' Z' e₂'))
          (tensor_leftWhiskerable e₁ e₁')
          (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
            (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁')
          (𝟙 (DefectObj.tensor X X')) (O.splitWhiskerRight M e₂ e₂') w ≫
          O.splitWhiskerLeft M (H := O.whiskerRightObj H Z e₂)
            (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁').toCLM =
      (O.whiskerRightMap
          (H := O.whiskerLeftObj (DefectObj.tensor X X') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e₁ e₁'))
          (H' := SectorObj.tensor (O.whiskerLeftObj X H e₁) (O.whiskerLeftObj X' H' e₁'))
          (tensor_whiskerable e₂ e₂')
          (tensor_whiskerable (H := O.whiskerLeftObj X H e₁)
            (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂')
          (O.splitWhiskerLeft M e₁ e₁') (𝟙 (DefectObj.tensor Z Z')) w' ≫
        O.splitWhiskerRight M (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁')
            e₂ e₂' ≫
          SectorObj.tensorMap (O.whiskerAssocMiddleIso X H Z e₁ e₂).hom
            (O.whiskerAssocMiddleIso X' H' Z' e₁' e₂').hom).toCLM := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E, E₂, K⟩ := H
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E', E₂', K'⟩ := H'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁; cases e₂; cases e₁'; cases e₂'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let H : SectorObj := ⟨B, C, E, E₂, K⟩
  let H' : SectorObj := ⟨B', C', E', E₂', K'⟩
  let Z : DefectObj := ⟨C, N, G⟩
  let Z' : DefectObj := ⟨C', N', G'⟩
  let X₀ := DefectObj.tensor X X'
  let H₀ := SectorObj.tensor H H'
  let Z₀ := DefectObj.tensor Z Z'
  let L := O.whiskerLeftObj X H rfl
  let L' := O.whiskerLeftObj X' H' rfl
  let L₀ := O.whiskerLeftObj X₀ H₀ rfl
  let R := O.whiskerRightObj H Z rfl
  let R' := O.whiskerRightObj H' Z' rfl
  let R₀ := O.whiskerRightObj H₀ Z₀ rfl
  let V' := O.castVacuumSpace (Y := Z) (Y' := Z') rfl rfl
  have hU := O.isTensor_vacuumTensorSpace X X'
  have hV := SectorObj.isTensor H H'
  obtain ⟨u₁, hu₁⟩ := exists_unitary_isHorizontalInterchange hU hV (M.isTensorSplit B B')
    (SectorObj.space L L') (O.leftFusion D K) (O.leftFusion D' K')
    (O.leftFusion X₀.defect H₀.sector)
  let s₁ := O.splitWhiskerLeft M (Y := X) (Y' := X') (H := H) (H' := H') rfl rfl
  have hs₁ : ∀ x, s₁.toCLM x = u₁ x := DFunLike.congr_fun (IsHorizontalInterchange.eq hU
    (M.isTensorSplit B B') (O.isLeftWhiskerSplit_splitWhiskerLeft M
      (Y := X) (Y' := X') (H := H) (H' := H') rfl rfl) hu₁)
  obtain ⟨u₂, hu₂⟩ := exists_unitary_isHorizontalInterchange hV
    (O.isTensor_castVacuumSpace (Y := Z) (Y' := Z') rfl rfl) (M.isTensorSplit C C')
    (SectorObj.space R R') (O.rightFusion K G) (O.rightFusion K' G')
    (O.rightFusion H₀.sector Z₀.defect)
  let s₂ := O.splitWhiskerRight M (H := H) (H' := H') (Y := Z) (Y' := Z') rfl rfl
  have hs₂ : ∀ x, s₂.toCLM x = u₂ x := DFunLike.congr_fun (IsHorizontalInterchange.eq hV
    (M.isTensorSplit C C') (O.isRightWhiskerSplit_splitWhiskerRight M
      (H := H) (H' := H') (Y := Z) (Y' := Z') rfl rfl) hu₂)
  let k₃ := O.whiskerRightMap (H := L₀) (H' := SectorObj.tensor L L') (Y := Z₀) (Y' := Z₀)
    rfl rfl s₁ (𝟙 Z₀) w'
  let k₄ := O.whiskerLeftMap (Y := X₀) (Y' := X₀) (H := R₀) (H' := SectorObj.tensor R R')
    rfl rfl (𝟙 X₀) s₂ w
  let t₃ := O.splitWhiskerRight M (H := L) (H' := L') (Y := Z) (Y' := Z') rfl rfl
  let t₄ := O.splitWhiskerLeft M (Y := X) (Y' := X') (H := R) (H' := R') rfl rfl
  let J := O.whiskerRightObj L Z rfl
  let J' := O.whiskerRightObj L' Z' rfl
  let Q := O.whiskerLeftObj X R rfl
  let Q' := O.whiskerLeftObj X' R' rfl
  let a := O.whiskerAssocMiddleIso X H Z rfl rfl
  let a' := O.whiskerAssocMiddleIso X' H' Z' rfl rfl
  let a₀ := O.whiskerAssocMiddleIso X₀ H₀ Z₀ rfl rfl
  let g := SectorObj.tensorMap a.hom a'.hom
  have key := IsTripleAssociator.tensor
    (O.exists_whiskerAssociator D K G).choose_spec.2.2
    (O.exists_whiskerAssociator D' K' G').choose_spec.2.2
    (O.exists_whiskerAssociator X₀.defect H₀.sector Z₀.defect).choose_spec.2.2
    (Wi := SectorHom.toCLM a₀.inv)
    (fun x => congrArg (fun k : O.whiskerRightObj L₀ Z₀ rfl ⟶ O.whiskerRightObj L₀ Z₀ rfl =>
      k.toCLM x) a₀.hom_inv_id)
    hU hV (M.isTensorSplit B B') (M.isTensorSplit C C')
    (U₁ := u₁.trans (SectorObj.space L L')) (U₂ := u₂.trans (SectorObj.space R R'))
    (fun ξ ξ' ξ₀ k k' hξ => hu₁ ξ ξ' ξ₀ k k' hξ)
    (fun η η' η₀ z z' hη => hu₂ η η' η₀ z z' hη)
    (SectorObj.space J J') (Θ₃ := (k₃ ≫ t₃).toCLM)
    (fun θ θ' θ₀ z z' hθ => ?_)
    (SectorObj.space Q Q') (Θ₄ := (k₄ ≫ t₄).toCLM)
    (fun ξ ξ' ξ₀ z z' hξ => ?_)
  · refine ContinuousLinearMap.ext fun x => (SectorObj.space Q Q').injective ?_
    show _ = SectorObj.space Q Q' (g.toCLM ((k₃ ≫ t₃).toCLM x))
    refine (key x).trans (Eq.trans ?_ (space_tensorMap_apply a.hom a'.hom
      ((k₃ ≫ t₃).toCLM x)).symm)
    rfl
  · -- a whiskered comparison, then the comparison
    have ht : SectorHom.tgt s₁ = NetIso.id (C.tensor C').net :=
      (congrArg DefectHom.tgt (O.upper_splitWhiskerLeft M (Y := X) (Y' := X') (H := H)
        (H' := H') rfl rfl)).trans (O.splitTensor_tgt _ _)
    obtain ⟨θ₁, hθ₁⟩ := exists_tensor_boundedVector (X₁ := L.sector.sector.firstBimodule)
      (X₂ := L'.sector.sector.firstBimodule)
      (X := (SectorObj.tensor L L').sector.sector.firstBimodule) (U := SectorObj.space L L')
      ((C.tensorProduct C').bijective gluingInterval) (M.isTensorSplit C C')
      (fun q b hq v => ((SectorObj.isTensor L L').2.1 _ _ _ v).1 _
        ((C.tensorProduct C').map_left toGluingBlack q b hq))
      (fun q b hq v => ((SectorObj.isTensor L L').2.1 _ _ _ v).2 _
        ((C.tensorProduct C').map_right toGluingBlack q b hq)) θ θ'
    have hW : IsCanonicalUnitary (O.middle L₀.tgt) (O.middle (SectorObj.tensor L L').tgt)
        ((SectorHom.tgt s₁).hom gluingInterval) (LinearIsometryEquiv.refl ℂ _) := by
      rw [ht]; exact isCanonicalUnitary_id _
    have hθ' : ∀ v, θ₁.1 v = s₁.toCLM (θ₀.1 v) := fun v =>
      (SectorObj.space L L').injective ((hθ₁ v).trans
        ((hθ v).symm.trans (congrArg (SectorObj.space L L') (hs₁ (θ₀.1 v))).symm))
    show SectorObj.space J J' (t₃.toCLM (k₃.toCLM _)) = _
    refine (congrArg (fun y => SectorObj.space J J' (t₃.toCLM y))
      (O.whiskerRightMap_apply rfl rfl s₁ (𝟙 Z₀) w' hW θ₀ θ₁ hθ' _)).trans ?_
    have hη : (O.vacuumFunctor.map (castHom (Y := Z₀) (Y' := Z₀) rfl rfl (SectorHom.tgt s₁)
        (𝟙 Z₀) w')).toCLM (V'.symm (tensorVector z z')) = V'.symm (tensorVector z z') :=
      (congrArg (fun q : Z₀ ⟶ Z₀ => (O.vacuumFunctor.map q).toCLM _)
        (castHom_eq_self _ (𝟙 Z₀) w')).trans (congrArg (fun q : O.vacuumFunctor.obj Z₀ ⟶
          O.vacuumFunctor.obj Z₀ => q.toCLM _) (O.vacuumFunctor.map_id Z₀))
    erw [hη]
    exact O.isRightWhiskerSplit_splitWhiskerRight M (H := L) (H' := L') (Y := Z) (Y' := Z')
      rfl rfl θ θ' θ₁ z z' hθ₁
  · have hW : IsCanonicalUnitary (O.middle X₀.tgt) (O.middle X₀.tgt)
        ((DefectHom.tgt (𝟙 X₀)).hom gluingInterval) (LinearIsometryEquiv.refl ℂ _) :=
      isCanonicalUnitary_id _
    have hξ₀ : ∀ v, ξ₀.1 v = (O.vacuumFunctor.map (𝟙 X₀)).toCLM (ξ₀.1 v) := fun v =>
      (congrArg (fun q : O.vacuumFunctor.obj X₀ ⟶ O.vacuumFunctor.obj X₀ => q.toCLM (ξ₀.1 v))
        (O.vacuumFunctor.map_id X₀)).symm
    show SectorObj.space Q Q' (t₄.toCLM (k₄.toCLM _)) = _
    refine (congrArg (fun y => SectorObj.space Q Q' (t₄.toCLM y))
      (O.whiskerLeftMap_apply rfl rfl (𝟙 X₀) s₂ w hW ξ₀ ξ₀ hξ₀ _)).trans ?_
    have hη : (castSectorHom (H := R₀) (H' := SectorObj.tensor R R') rfl rfl
        (DefectHom.tgt (𝟙 X₀)) s₂ w).toCLM ((u₂.trans (SectorObj.space R R')).symm
          (tensorVector z z')) = (SectorObj.space R R').symm (tensorVector z z') :=
      (congrArg (fun q : R₀ ⟶ SectorObj.tensor R R' => q.toCLM _)
        (castSectorHom_eq_self _ s₂ w)).trans ((hs₂ _).trans (u₂.apply_symm_apply _))
    erw [hη]
    exact O.isLeftWhiskerSplit_splitWhiskerLeft M (Y := X) (Y' := X') (H := R) (H' := R')
      rfl rfl ξ ξ' ξ₀ z z' hξ

/-- **The associator of a left and a right whisker is monoidal**: on tensor products it is the
tensor product of the associators. -/
theorem whiskerAssocMiddleIso_tensor {X X' Z Z' : DefectObj} {H H' : SectorObj}
    (e₁ : X.tgt = H.src) (e₂ : H.tgt = Z.src) (e₁' : X'.tgt = H'.src) (e₂' : H'.tgt = Z'.src)
    (w : (𝟙 (DefectObj.tensor X X') : DefectObj.tensor X X' ⟶ DefectObj.tensor X X').tgt ≫
        eqToHom (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
          (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁') =
      eqToHom (tensor_leftWhiskerable e₁ e₁') ≫ SectorHom.src
        (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Z Z')
          (tensor_whiskerable e₂ e₂'))
        (O.splitWhiskerRight M e₂ e₂'))
    (w' : SectorHom.tgt (O.splitWhiskerLeft M e₁ e₁') ≫
        eqToHom (tensor_whiskerable e₂ e₂') = eqToHom (tensor_whiskerable e₂ e₂') ≫
          (𝟙 (DefectObj.tensor Z Z') : DefectObj.tensor Z Z' ⟶ DefectObj.tensor Z Z').src) :
    (O.whiskerAssocMiddleIso (DefectObj.tensor X X') (SectorObj.tensor H H')
          (DefectObj.tensor Z Z') (tensor_leftWhiskerable e₁ e₁')
          (tensor_whiskerable e₂ e₂')).hom ≫
        O.whiskerLeftMap
          (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Z Z')
            (tensor_whiskerable e₂ e₂'))
          (H' := SectorObj.tensor (O.whiskerRightObj H Z e₂) (O.whiskerRightObj H' Z' e₂'))
          (tensor_leftWhiskerable e₁ e₁')
          (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
            (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁')
          (𝟙 (DefectObj.tensor X X')) (O.splitWhiskerRight M e₂ e₂') w ≫
          O.splitWhiskerLeft M (H := O.whiskerRightObj H Z e₂)
            (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁' =
      O.whiskerRightMap
          (H := O.whiskerLeftObj (DefectObj.tensor X X') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e₁ e₁'))
          (H' := SectorObj.tensor (O.whiskerLeftObj X H e₁) (O.whiskerLeftObj X' H' e₁'))
          (tensor_whiskerable e₂ e₂')
          (tensor_whiskerable (H := O.whiskerLeftObj X H e₁)
            (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂')
          (O.splitWhiskerLeft M e₁ e₁') (𝟙 (DefectObj.tensor Z Z')) w' ≫
        O.splitWhiskerRight M (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁')
            e₂ e₂' ≫
          SectorObj.tensorMap (O.whiskerAssocMiddleIso X H Z e₁ e₂).hom
            (O.whiskerAssocMiddleIso X' H' Z' e₁' e₂').hom := by
  refine SectorObj.hom_ext ?_ ?_
    (O.toCLM_whiskerAssocMiddleIso_tensor M e₁ e₂ e₁' e₂' w w')
  · refine ((map_comp₃_eq upperFunctor (O.whiskerAssocMiddleIso_boundary _ _ _ _ _).1
      (O.upper_whiskerLeftMap _ _ _ _ w) (O.upper_splitWhiskerLeft M
        (H := O.whiskerRightObj H Z e₂) (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁')).trans
        ?_).trans
      (map_comp₃_eq upperFunctor (O.upper_whiskerRightMap _ _ _ _ w')
        (O.upper_splitWhiskerRight M (H := O.whiskerLeftObj X H e₁)
          (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂')
        ((SectorObj.upper_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (O.whiskerAssocMiddleIso_boundary X H Z e₁ e₂).1
            (O.whiskerAssocMiddleIso_boundary X' H' Z' e₁' e₂').1))).symm
    have hw := congrArg DefectHom.src (O.upper_splitWhiskerRight M e₂ e₂')
    have hw' := congrArg DefectHom.tgt (O.upper_splitWhiskerLeft M e₁ e₁')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (Y := upperFunctor.obj H)
      (Y' := upperFunctor.obj H') e₁ e₂ e₁' e₂' (w.trans (congrArg (CategoryStruct.comp _) hw))
      ((congrArg (· ≫ _) hw'.symm).trans w')).trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _)
        (O.compMap_congr rfl (O.upper_splitWhiskerRight M e₂ e₂') _ _)
    · exact congrArg (· ≫ _)
        (O.compMap_congr (O.upper_splitWhiskerLeft M e₁ e₁') rfl _ _).symm
  · refine ((map_comp₃_eq lowerFunctor (O.whiskerAssocMiddleIso_boundary _ _ _ _ _).2
      (O.lower_whiskerLeftMap _ _ _ _ w) (O.lower_splitWhiskerLeft M
        (H := O.whiskerRightObj H Z e₂) (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁')).trans
        ?_).trans
      (map_comp₃_eq lowerFunctor (O.lower_whiskerRightMap _ _ _ _ w')
        (O.lower_splitWhiskerRight M (H := O.whiskerLeftObj X H e₁)
          (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂')
        ((SectorObj.lower_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (O.whiskerAssocMiddleIso_boundary X H Z e₁ e₂).2
            (O.whiskerAssocMiddleIso_boundary X' H' Z' e₁' e₂').2))).symm
    have hw := congrArg DefectHom.src (O.lower_splitWhiskerRight M e₂ e₂')
    have hw' := congrArg DefectHom.tgt (O.lower_splitWhiskerLeft M e₁ e₁')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (Y := lowerFunctor.obj H)
      (Y' := lowerFunctor.obj H') e₁ e₂ e₁' e₂' (w.trans (congrArg (CategoryStruct.comp _) hw))
      ((congrArg (· ≫ _) hw'.symm).trans w')).trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _)
        (O.compMap_congr rfl (O.lower_splitWhiskerRight M e₂ e₂') _ _)
    · exact congrArg (· ≫ _)
        (O.compMap_congr (O.lower_splitWhiskerLeft M e₁ e₁') rfl _ _).symm

end Operations

end FieldTheoryResults.ConformalNets

end
