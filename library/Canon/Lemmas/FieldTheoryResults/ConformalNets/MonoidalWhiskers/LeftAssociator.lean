/-
The associator of two left whiskers and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightAssociator

/-!
# The associator of two left whiskers is monoidal

When presentations of fused vacuum sectors are multiplicative, the associator of two left
whiskers of tensor products is the tensor product of the associators, read through the
comparisons of left whiskers of tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocLeftIso_tensor`: the compatibility.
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
/-- The operators of the monoidality agree: both send `(ξ ⊗ ξ') ⊠ ((η ⊗ η') ⊠ (ζ ⊗ ζ'))` to
`(ξ ⊠ (η ⊠ ζ)) ⊗ (ξ' ⊠ (η' ⊠ ζ'))`. -/
theorem toCLM_whiskerAssocLeftIso_tensor {p : O.PresentationFamily}
    (hp : O.IsMultiplicativeFamily M p) {X X' Y Y' : DefectObj} {H H' : SectorObj}
    (e₁ : X.tgt = Y.src) (e₂ : Y.tgt = H.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = H'.src)
    (w : (𝟙 (DefectObj.tensor X X') : DefectObj.tensor X X' ⟶ DefectObj.tensor X X').tgt ≫
        eqToHom (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
          (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁') =
      eqToHom (tensor_composable e₁ e₁') ≫ SectorHom.src (O.splitWhiskerLeft M e₂ e₂'))
    (w' : (O.splitTensor e₁ e₁').tgt ≫ eqToHom (tensor_leftWhiskerable e₂ e₂') =
      eqToHom (tensor_leftWhiskerable e₂ e₂') ≫ SectorHom.src (𝟙 (SectorObj.tensor H H'))) :
    ((whiskerAssocLeftIso p (DefectObj.tensor X X') (DefectObj.tensor Y Y')
          (SectorObj.tensor H H') (tensor_composable e₁ e₁')
          (tensor_leftWhiskerable e₂ e₂')).hom ≫
        O.whiskerLeftMap
          (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e₂ e₂'))
          (H' := SectorObj.tensor (O.whiskerLeftObj Y H e₂) (O.whiskerLeftObj Y' H' e₂'))
          (tensor_composable e₁ e₁')
          (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
            (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁')
          (𝟙 (DefectObj.tensor X X')) (O.splitWhiskerLeft M e₂ e₂') w ≫
          O.splitWhiskerLeft M (H := O.whiskerLeftObj Y H e₂)
            (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁').toCLM =
      (O.whiskerLeftMap
          (Y := O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y')
            (tensor_composable e₁ e₁'))
          (Y' := DefectObj.tensor (O.compObj X Y e₁) (O.compObj X' Y' e₁'))
          (tensor_leftWhiskerable e₂ e₂')
          (tensor_leftWhiskerable (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂')
          (O.splitTensor e₁ e₁') (𝟙 (SectorObj.tensor H H')) w' ≫
        O.splitWhiskerLeft M (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂' ≫
          SectorObj.tensorMap (whiskerAssocLeftIso p X Y H e₁ e₂).hom
            (whiskerAssocLeftIso p X' Y' H' e₁' e₂').hom).toCLM := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G, G₂, K⟩ := H
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G', G₂', K'⟩ := H'
  cases e₁; cases e₂; cases e₁'; cases e₂'
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let H : SectorObj := ⟨C, N, G, G₂, K⟩
  let H' : SectorObj := ⟨C', N', G', G₂', K'⟩
  let X₀ := DefectObj.tensor X X'
  let Y₀ := DefectObj.tensor Y Y'
  let H₀ := SectorObj.tensor H H'
  let P := O.compObj X Y rfl
  let P' := O.compObj X' Y' rfl
  let P₀ := O.compObj X₀ Y₀ rfl
  let R := O.whiskerLeftObj Y H rfl
  let R' := O.whiskerLeftObj Y' H' rfl
  let R₀ := O.whiskerLeftObj Y₀ H₀ rfl
  let V := O.vacuumTensorSpace Y Y'
  let W₁ := O.vacuumTensorSpace P P'
  have hU := O.isTensor_vacuumTensorSpace X X'
  have hV := O.isTensor_vacuumTensorSpace Y Y'
  have hP := O.isTensor_vacuumTensorSpace P P'
  have hH := SectorObj.isTensor H H'
  obtain ⟨u₁, hu₁⟩ := exists_unitary_isHorizontalInterchange hU hV (M.isTensorSplit B B')
    W₁ (p X Y rfl) (p X' Y' rfl) (p X₀ Y₀ rfl)
  let s₁₂ := O.splitTensor (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl
  have hs₁ : ∀ x, (O.vacuumFunctor.map s₁₂).toCLM x = u₁ x := DFunLike.congr_fun
    (IsHorizontalInterchange.eq hU (M.isTensorSplit B B') (hp D D' E E') hu₁)
  obtain ⟨u₂, hu₂⟩ := exists_unitary_isHorizontalInterchange hV hH (M.isTensorSplit C C')
    (SectorObj.space R R') (O.leftFusion E K) (O.leftFusion E' K')
    (O.leftFusion Y₀.defect H₀.sector)
  let s₂ := O.splitWhiskerLeft M (Y := Y) (Y' := Y') (H := H) (H' := H') rfl rfl
  have hs₂ : ∀ x, s₂.toCLM x = u₂ x := DFunLike.congr_fun (IsHorizontalInterchange.eq hV
    (M.isTensorSplit C C') (O.isLeftWhiskerSplit_splitWhiskerLeft M
      (Y := Y) (Y' := Y') (H := H) (H' := H') rfl rfl) hu₂)
  let k₃ := O.whiskerLeftMap (Y := P₀) (Y' := DefectObj.tensor P P') (H := H₀) (H' := H₀)
    rfl rfl s₁₂ (𝟙 H₀) w'
  let k₄ := O.whiskerLeftMap (Y := X₀) (Y' := X₀) (H := R₀) (H' := SectorObj.tensor R R')
    rfl rfl (𝟙 X₀) s₂ w
  let t₃ := O.splitWhiskerLeft M (Y := P) (Y' := P') (H := H) (H' := H') rfl rfl
  let t₄ := O.splitWhiskerLeft M (Y := X) (Y' := X') (H := R) (H' := R') rfl rfl
  let Z := O.whiskerLeftObj P H rfl
  let Z' := O.whiskerLeftObj P' H' rfl
  let Q := O.whiskerLeftObj X R rfl
  let Q' := O.whiskerLeftObj X' R' rfl
  let a := whiskerAssocLeftIso p X Y H rfl rfl
  let a' := whiskerAssocLeftIso p X' Y' H' rfl rfl
  let a₀ := whiskerAssocLeftIso p X₀ Y₀ H₀ rfl rfl
  let g := SectorObj.tensorMap a.hom a'.hom
  have key := IsTripleAssociator.tensor
    (exists_whiskerCompositeLeft (p X Y rfl) K).choose_spec.2.2
    (exists_whiskerCompositeLeft (p X' Y' rfl) K').choose_spec.2.2
    (exists_whiskerCompositeLeft (p X₀ Y₀ rfl) H₀.sector).choose_spec.2.2
    (Wi := SectorHom.toCLM a₀.inv)
    (fun x => congrArg (fun k : O.whiskerLeftObj P₀ H₀ rfl ⟶ O.whiskerLeftObj P₀ H₀ rfl =>
      k.toCLM x) a₀.hom_inv_id)
    hU hV (M.isTensorSplit B B') (M.isTensorSplit C C')
    (U₁ := u₁.trans W₁) (U₂ := u₂.trans (SectorObj.space R R'))
    (fun ξ ξ' ξ₀ k k' hξ => hu₁ ξ ξ' ξ₀ k k' hξ)
    (fun η η' η₀ z z' hη => hu₂ η η' η₀ z z' hη)
    (SectorObj.space Z Z') (Θ₃ := (k₃ ≫ t₃).toCLM)
    (fun θ θ' θ₀ z z' hθ => ?_)
    (SectorObj.space Q Q') (Θ₄ := (k₄ ≫ t₄).toCLM)
    (fun ξ ξ' ξ₀ z z' hξ => ?_)
  · refine ContinuousLinearMap.ext fun x => (SectorObj.space Q Q').injective ?_
    show _ = SectorObj.space Q Q' (g.toCLM ((k₃ ≫ t₃).toCLM x))
    refine (key x).trans (Eq.trans ?_ (space_tensorMap_apply a.hom a'.hom
      ((k₃ ≫ t₃).toCLM x)).symm)
    rfl
  · obtain ⟨θ₁, hθ₁⟩ := exists_tensor_boundedVector
      (X₁ := (O.vacuumFunctor.obj P).sector.sector.firstBimodule)
      (X₂ := (O.vacuumFunctor.obj P').sector.sector.firstBimodule)
      (X := (O.vacuumFunctor.obj (DefectObj.tensor P P')).sector.sector.firstBimodule) (U := W₁)
      ((C.tensorProduct C').bijective gluingInterval) (M.isTensorSplit C C')
      (fun q b hq v => (hP.2.1 _ _ _ v).1 _
        ((C.tensorProduct C').map_left toGluingBlack q b hq))
      (fun q b hq v => (hP.2.1 _ _ _ v).2 _
        ((C.tensorProduct C').map_right toGluingBlack q b hq)) θ θ'
    have ht : DefectHom.tgt s₁₂ = NetIso.id (C.tensor C').net := O.splitTensor_tgt _ _
    have hW : IsCanonicalUnitary (O.middle P₀.tgt) (O.middle (DefectObj.tensor P P').tgt)
        ((DefectHom.tgt s₁₂).hom gluingInterval) (LinearIsometryEquiv.refl ℂ _) := by
      rw [ht]; exact isCanonicalUnitary_id _
    have hθ' : ∀ v, θ₁.1 v = (O.vacuumFunctor.map s₁₂).toCLM (θ₀.1 v) := fun v =>
      W₁.injective ((hθ₁ v).trans ((hθ v).symm.trans (congrArg W₁ (hs₁ (θ₀.1 v))).symm))
    show SectorObj.space Z Z' (t₃.toCLM (k₃.toCLM _)) = _
    refine (congrArg (fun y => SectorObj.space Z Z' (t₃.toCLM y))
      (O.whiskerLeftMap_apply rfl rfl s₁₂ (𝟙 H₀) w' hW θ₀ θ₁ hθ' _)).trans ?_
    have hη : (castSectorHom (H := H₀) (H' := H₀) rfl rfl (DefectHom.tgt s₁₂) (𝟙 H₀) w').toCLM
        ((SectorObj.space H H').symm (tensorVector z z')) =
        (SectorObj.space H H').symm (tensorVector z z') :=
      congrArg (fun q : H₀ ⟶ H₀ => q.toCLM _) (castSectorHom_eq_self _ (𝟙 H₀) w')
    erw [hη]
    exact O.isLeftWhiskerSplit_splitWhiskerLeft M (Y := P) (Y' := P') (H := H) (H' := H')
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

/-- **The associator of two left whiskers is monoidal**: on tensor products it is the tensor
product of the associators. -/
theorem whiskerAssocLeftIso_tensor {p : O.PresentationFamily}
    (hp : O.IsMultiplicativeFamily M p) {X X' Y Y' : DefectObj} {H H' : SectorObj}
    (e₁ : X.tgt = Y.src) (e₂ : Y.tgt = H.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = H'.src)
    (w : (𝟙 (DefectObj.tensor X X') : DefectObj.tensor X X' ⟶ DefectObj.tensor X X').tgt ≫
        eqToHom (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
          (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁') =
      eqToHom (tensor_composable e₁ e₁') ≫ SectorHom.src (O.splitWhiskerLeft M e₂ e₂'))
    (w' : (O.splitTensor e₁ e₁').tgt ≫ eqToHom (tensor_leftWhiskerable e₂ e₂') =
      eqToHom (tensor_leftWhiskerable e₂ e₂') ≫ SectorHom.src (𝟙 (SectorObj.tensor H H'))) :
    (whiskerAssocLeftIso p (DefectObj.tensor X X') (DefectObj.tensor Y Y')
          (SectorObj.tensor H H') (tensor_composable e₁ e₁')
          (tensor_leftWhiskerable e₂ e₂')).hom ≫
        O.whiskerLeftMap
          (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e₂ e₂'))
          (H' := SectorObj.tensor (O.whiskerLeftObj Y H e₂) (O.whiskerLeftObj Y' H' e₂'))
          (tensor_composable e₁ e₁')
          (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
            (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁')
          (𝟙 (DefectObj.tensor X X')) (O.splitWhiskerLeft M e₂ e₂') w ≫
          O.splitWhiskerLeft M (H := O.whiskerLeftObj Y H e₂)
            (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁' =
      O.whiskerLeftMap
          (Y := O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y')
            (tensor_composable e₁ e₁'))
          (Y' := DefectObj.tensor (O.compObj X Y e₁) (O.compObj X' Y' e₁'))
          (tensor_leftWhiskerable e₂ e₂')
          (tensor_leftWhiskerable (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂')
          (O.splitTensor e₁ e₁') (𝟙 (SectorObj.tensor H H')) w' ≫
        O.splitWhiskerLeft M (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂' ≫
          SectorObj.tensorMap (whiskerAssocLeftIso p X Y H e₁ e₂).hom
            (whiskerAssocLeftIso p X' Y' H' e₁' e₂').hom := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_whiskerAssocLeftIso_tensor M hp e₁ e₂ e₁' e₂' w w')
  · refine ((map_comp₃_eq upperFunctor (whiskerAssocLeftIso_boundary p _ _ _ _ _).1
      (O.upper_whiskerLeftMap _ _ _ _ w) (O.upper_splitWhiskerLeft M
        (H := O.whiskerLeftObj Y H e₂) (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁')).trans ?_).trans
      (map_comp₃_eq upperFunctor (O.upper_whiskerLeftMap _ _ _ _ w')
        (O.upper_splitWhiskerLeft M (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂')
        ((SectorObj.upper_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (whiskerAssocLeftIso_boundary p X Y H e₁ e₂).1
            (whiskerAssocLeftIso_boundary p X' Y' H' e₁' e₂').1))).symm
    have hw := congrArg DefectHom.src (O.upper_splitWhiskerLeft M e₂ e₂')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (Z := upperFunctor.obj H)
      (Z' := upperFunctor.obj H') e₁ e₂ e₁' e₂' (w.trans (congrArg (CategoryStruct.comp _) hw))
      w').trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _)
        (O.compMap_congr rfl (O.upper_splitWhiskerLeft M e₂ e₂') _ _)
    · exact congrArg (· ≫ _) (O.compMap_congr rfl
        (upperFunctor.map_id (SectorObj.tensor H H')) _ _).symm
  · refine ((map_comp₃_eq lowerFunctor (whiskerAssocLeftIso_boundary p _ _ _ _ _).2
      (O.lower_whiskerLeftMap _ _ _ _ w) (O.lower_splitWhiskerLeft M
        (H := O.whiskerLeftObj Y H e₂) (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁')).trans ?_).trans
      (map_comp₃_eq lowerFunctor (O.lower_whiskerLeftMap _ _ _ _ w')
        (O.lower_splitWhiskerLeft M (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂')
        ((SectorObj.lower_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (whiskerAssocLeftIso_boundary p X Y H e₁ e₂).2
            (whiskerAssocLeftIso_boundary p X' Y' H' e₁' e₂').2))).symm
    have hw := congrArg DefectHom.src (O.lower_splitWhiskerLeft M e₂ e₂')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (Z := lowerFunctor.obj H)
      (Z' := lowerFunctor.obj H') e₁ e₂ e₁' e₂' (w.trans (congrArg (CategoryStruct.comp _) hw))
      w').trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _)
        (O.compMap_congr rfl (O.lower_splitWhiskerLeft M e₂ e₂') _ _)
    · exact congrArg (· ≫ _) (O.compMap_congr rfl
        (lowerFunctor.map_id (SectorObj.tensor H H')) _ _).symm

end Operations

end FieldTheoryResults.ConformalNets

end
