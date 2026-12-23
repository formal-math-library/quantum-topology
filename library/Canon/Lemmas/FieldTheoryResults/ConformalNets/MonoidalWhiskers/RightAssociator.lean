/-
The associator of two right whiskers and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.TripleInterchange

/-!
# The associator of two right whiskers is monoidal

When presentations of fused vacuum sectors are multiplicative, the associator of two right
whiskers of tensor products is the tensor product of the associators, read through the
comparisons of whiskers of tensor products.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsMultiplicativeFamily`: presentations that send tensor
  products of fused vectors to tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocRightIso_tensor`: the compatibility.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The tensor product of two morphisms of sectors on tensor products of spaces. -/
theorem space_tensorMap_apply {H H' K K' : SectorObj} (a : H ⟶ H') (b : K ⟶ K')
    (x : (SectorObj.tensor H K).sector.sector.space) :
    SectorObj.space H' K' ((SectorObj.tensorMap a b).toCLM x) =
      map a.toCLM b.toCLM (SectorObj.space H K x) := by
  obtain ⟨v, rfl⟩ := (SectorObj.space H K).symm.surjective x
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine DFunLike.congr_fun (f := (SectorObj.space H' K').toLinearIsometry.toContinuousLinearMap ∘L
      (SectorObj.tensorMap a b).toCLM ∘L
        (SectorObj.space H K).symm.toLinearIsometry.toContinuousLinearMap)
    (g := map a.toCLM b.toCLM) (HilbertTensor.ext fun h k => ?_) v
  show SectorObj.space H' K' ((SectorObj.tensorMap a b).toCLM
    ((SectorObj.space H K).symm (tensorVector h k))) = map a.toCLM b.toCLM (tensorVector h k)
  rw [SectorObj.tensorMap_apply, LinearIsometryEquiv.apply_symm_apply, map_tensorVector]

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)

/-- The presentation of two tensor products sends `(ξ ⊗ ξ') ⊠ (k ⊗ k')` to the tensor product of
the values at `ξ ⊠ k` and `ξ' ⊠ k'`. -/
abbrev IsMultiplicativeFamily (p : O.PresentationFamily) : Prop :=
  ∀ {A A' B B' C C' : FiniteNet} (D : Defect A B) (D' : Defect A' B') (E : Defect B C)
    (E' : Defect B' C'),
    IsHorizontalInterchange (p ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) (p ⟨A', B', D'⟩ ⟨B', C', E'⟩ rfl)
      (p (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩) (DefectObj.tensor ⟨B, C, E⟩ ⟨B', C', E'⟩) rfl)
      (M.iso B B') (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩)
      (O.vacuumTensorSpace ⟨A, C, O.comp D E⟩ ⟨A', C', O.comp D' E'⟩)
      (O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩)
        (X' := ⟨A', B', D'⟩) (Y' := ⟨B', C', E'⟩) rfl rfl)).toCLM

set_option maxHeartbeats 600000 in
-- two nested horizontal fusions of tensor products make the unifications slow
/-- The operators of the monoidality agree: both send `(ξ ⊗ ξ') ⊠ ((η ⊗ η') ⊠ (ζ ⊗ ζ'))` to
`(ξ ⊠ (η ⊠ ζ)) ⊗ (ξ' ⊠ (η' ⊠ ζ'))`. -/
theorem toCLM_whiskerAssocRightIso_tensor {p : O.PresentationFamily}
    (hp : O.IsMultiplicativeFamily M p) {H H' : SectorObj} {Y Y' Z Z' : DefectObj}
    (e₁ : H.tgt = Y.src) (e₂ : Y.tgt = Z.src) (e₁' : H'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src)
    (w : SectorHom.tgt (𝟙 (SectorObj.tensor H H')) ≫ eqToHom (tensor_whiskerable
        (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁') =
      eqToHom (tensor_whiskerable e₁ e₁') ≫ (O.splitTensor e₂ e₂').src)
    (w' : SectorHom.tgt (O.splitWhiskerRight M e₁ e₁') ≫
        eqToHom (tensor_composable e₂ e₂') = eqToHom (tensor_composable e₂ e₂') ≫
          (𝟙 (DefectObj.tensor Z Z') : DefectObj.tensor Z Z' ⟶ DefectObj.tensor Z Z').src) :
    ((whiskerAssocRightIso p (SectorObj.tensor H H') (DefectObj.tensor Y Y')
          (DefectObj.tensor Z Z') (tensor_whiskerable e₁ e₁') (tensor_composable e₂ e₂')).hom ≫
        O.whiskerRightMap
          (Y := O.compObj (DefectObj.tensor Y Y') (DefectObj.tensor Z Z')
            (tensor_composable e₂ e₂'))
          (Y' := DefectObj.tensor (O.compObj Y Z e₂) (O.compObj Y' Z' e₂'))
          (tensor_whiskerable e₁ e₁')
          (tensor_whiskerable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁')
          (𝟙 (SectorObj.tensor H H')) (O.splitTensor e₂ e₂') w ≫
          O.splitWhiskerRight M (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁').toCLM =
      (O.whiskerRightMap
          (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (tensor_whiskerable e₁ e₁'))
          (H' := SectorObj.tensor (O.whiskerRightObj H Y e₁) (O.whiskerRightObj H' Y' e₁'))
          (tensor_composable e₂ e₂')
          (tensor_whiskerable (H := O.whiskerRightObj H Y e₁)
            (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂')
          (O.splitWhiskerRight M e₁ e₁') (𝟙 (DefectObj.tensor Z Z')) w' ≫
        O.splitWhiskerRight M (H := O.whiskerRightObj H Y e₁) (H' := O.whiskerRightObj H' Y' e₁')
            e₂ e₂' ≫
          SectorObj.tensorMap (whiskerAssocRightIso p H Y Z e₁ e₂).hom
            (whiskerAssocRightIso p H' Y' Z' e₁' e₂').hom).toCLM := by
  obtain ⟨A, B, D, D₂, K⟩ := H
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D', D₂', K'⟩ := H'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁; cases e₂; cases e₁'; cases e₂'
  let H : SectorObj := ⟨A, B, D, D₂, K⟩
  let H' : SectorObj := ⟨A', B', D', D₂', K'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let Z : DefectObj := ⟨C, N, G⟩
  let Z' : DefectObj := ⟨C', N', G'⟩
  let H₀ := SectorObj.tensor H H'
  let Y₀ := DefectObj.tensor Y Y'
  let Z₀ := DefectObj.tensor Z Z'
  let P := O.compObj Y Z rfl
  let P' := O.compObj Y' Z' rfl
  let P₀ := O.compObj Y₀ Z₀ rfl
  let R := O.whiskerRightObj H Y rfl
  let R' := O.whiskerRightObj H' Y' rfl
  let R₀ := O.whiskerRightObj H₀ Y₀ rfl
  let c₁ := O.rightFusion H.sector Y.defect
  let c₁' := O.rightFusion H'.sector Y'.defect
  let d₁ := O.rightFusion H₀.sector Y₀.defect
  let V := O.castVacuumSpace (Y := Y) (Y' := Y') rfl rfl
  let V' := O.castVacuumSpace (Y := Z) (Y' := Z') rfl rfl
  let V₄ := O.castVacuumSpace (Y := P) (Y' := P') rfl rfl
  have hU := SectorObj.isTensor H H'
  have hV := O.isTensor_castVacuumSpace (Y := Y) (Y' := Y') rfl rfl
  obtain ⟨u₁, hu₁⟩ := exists_unitary_isHorizontalInterchange hU hV (M.isTensorSplit B B')
    (SectorObj.space R R') c₁ c₁' d₁
  let s₁ := O.splitWhiskerRight M (H := H) (H' := H') (Y := Y) (Y' := Y') rfl rfl
  have hs₁ : ∀ x, s₁.toCLM x = u₁ x := DFunLike.congr_fun (IsHorizontalInterchange.eq hU
    (M.isTensorSplit B B') (O.isRightWhiskerSplit_splitWhiskerRight M
      (H := H) (H' := H') (Y := Y) (Y' := Y') rfl rfl) hu₁)
  obtain ⟨u₂, hu₂⟩ := exists_unitary_isHorizontalInterchange hV
    (O.isTensor_castVacuumSpace (Y := Z) (Y' := Z') rfl rfl) (M.isTensorSplit C C')
    V₄ (p Y Z rfl) (p Y' Z' rfl) (p Y₀ Z₀ rfl)
  let s₂₃ := O.splitTensor (X := Y) (X' := Y') (Y := Z) (Y' := Z') rfl rfl
  have hs₂ : ∀ x, (O.vacuumFunctor.map s₂₃).toCLM x = u₂ x := DFunLike.congr_fun
    (IsHorizontalInterchange.eq hV (M.isTensorSplit C C') (hp E E' G G') hu₂)
  let k₃ := O.whiskerRightMap (H := R₀) (H' := SectorObj.tensor R R') (Y := Z₀) (Y' := Z₀)
    rfl rfl s₁ (𝟙 Z₀) w'
  let k₄ := O.whiskerRightMap (H := H₀) (H' := H₀) (Y := P₀) (Y' := DefectObj.tensor P P')
    rfl rfl (𝟙 H₀) s₂₃ w
  let t₃ := O.splitWhiskerRight M (H := R) (H' := R') (Y := Z) (Y' := Z') rfl rfl
  let t₄ := O.splitWhiskerRight M (H := H) (H' := H') (Y := P) (Y' := P') rfl rfl
  let X₁ := O.whiskerRightObj R Z rfl
  let X₁' := O.whiskerRightObj R' Z' rfl
  let Q := O.whiskerRightObj H P rfl
  let Q' := O.whiskerRightObj H' P' rfl
  let a := whiskerAssocRightIso p H Y Z rfl rfl
  let a' := whiskerAssocRightIso p H' Y' Z' rfl rfl
  let a₀ := whiskerAssocRightIso p H₀ Y₀ Z₀ rfl rfl
  let g := SectorObj.tensorMap a.hom a'.hom
  have key := IsTripleAssociator.tensor
    (exists_whiskerCompositeRight K (p Y Z rfl)).choose_spec.2.2
    (exists_whiskerCompositeRight K' (p Y' Z' rfl)).choose_spec.2.2
    (exists_whiskerCompositeRight H₀.sector (p Y₀ Z₀ rfl)).choose_spec.2.2
    (Wi := SectorHom.toCLM a₀.inv)
    (fun x => congrArg (fun k : O.whiskerRightObj R₀ Z₀ rfl ⟶ O.whiskerRightObj R₀ Z₀ rfl =>
      k.toCLM x) a₀.hom_inv_id)
    hU hV (M.isTensorSplit B B') (M.isTensorSplit C C')
    (U₁ := u₁.trans (SectorObj.space R R')) (U₂ := u₂.trans V₄)
    (fun ξ ξ' ξ₀ k k' hξ => hu₁ ξ ξ' ξ₀ k k' hξ)
    (fun η η' η₀ z z' hη => hu₂ η η' η₀ z z' hη)
    (SectorObj.space X₁ X₁') (Θ₃ := (k₃ ≫ t₃).toCLM)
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
      (congrArg DefectHom.tgt (O.upper_splitWhiskerRight M (H := H) (H' := H') (Y := Y)
        (Y' := Y') rfl rfl)).trans (O.splitTensor_tgt _ _)
    obtain ⟨θ₁, hθ₁⟩ := exists_tensor_boundedVector (X₁ := R.sector.sector.firstBimodule)
      (X₂ := R'.sector.sector.firstBimodule)
      (X := (SectorObj.tensor R R').sector.sector.firstBimodule) (U := SectorObj.space R R')
      ((C.tensorProduct C').bijective gluingInterval) (M.isTensorSplit C C')
      (fun q b hq v => ((SectorObj.isTensor R R').2.1 _ _ _ v).1 _
        ((C.tensorProduct C').map_left toGluingBlack q b hq))
      (fun q b hq v => ((SectorObj.isTensor R R').2.1 _ _ _ v).2 _
        ((C.tensorProduct C').map_right toGluingBlack q b hq)) θ θ'
    have hW : IsCanonicalUnitary (O.middle R₀.tgt) (O.middle (SectorObj.tensor R R').tgt)
        ((SectorHom.tgt s₁).hom gluingInterval) (LinearIsometryEquiv.refl ℂ _) := by
      rw [ht]; exact isCanonicalUnitary_id _
    have hθ' : ∀ v, θ₁.1 v = s₁.toCLM (θ₀.1 v) := fun v =>
      (SectorObj.space R R').injective ((hθ₁ v).trans
        ((hθ v).symm.trans (congrArg (SectorObj.space R R') (hs₁ (θ₀.1 v))).symm))
    show SectorObj.space X₁ X₁' (t₃.toCLM (k₃.toCLM _)) = _
    refine (congrArg (fun y => SectorObj.space X₁ X₁' (t₃.toCLM y))
      (O.whiskerRightMap_apply rfl rfl s₁ (𝟙 Z₀) w' hW θ₀ θ₁ hθ' _)).trans ?_
    have hη : (O.vacuumFunctor.map (castHom (Y := Z₀) (Y' := Z₀) rfl rfl (SectorHom.tgt s₁)
        (𝟙 Z₀) w')).toCLM (V'.symm (tensorVector z z')) = V'.symm (tensorVector z z') :=
      (congrArg (fun q : Z₀ ⟶ Z₀ => (O.vacuumFunctor.map q).toCLM _)
        (castHom_eq_self _ (𝟙 Z₀) w')).trans (congrArg (fun q : O.vacuumFunctor.obj Z₀ ⟶
          O.vacuumFunctor.obj Z₀ => q.toCLM _) (O.vacuumFunctor.map_id Z₀))
    erw [hη]
    exact O.isRightWhiskerSplit_splitWhiskerRight M (H := R) (H' := R') (Y := Z) (Y' := Z')
      rfl rfl θ θ' θ₁ z z' hθ₁
  · have hW : IsCanonicalUnitary (O.middle H₀.tgt) (O.middle H₀.tgt)
        ((SectorHom.tgt (𝟙 H₀)).hom gluingInterval) (LinearIsometryEquiv.refl ℂ _) :=
      isCanonicalUnitary_id _
    show SectorObj.space Q Q' (t₄.toCLM (k₄.toCLM _)) = _
    refine (congrArg (fun y => SectorObj.space Q Q' (t₄.toCLM y))
      (O.whiskerRightMap_apply rfl rfl (𝟙 H₀) s₂₃ w hW ξ₀ ξ₀ (fun _ => rfl) _)).trans ?_
    have hη : (O.vacuumFunctor.map (castHom (Y := P₀) (Y' := DefectObj.tensor P P') rfl rfl
        (SectorHom.tgt (𝟙 H₀)) s₂₃ w)).toCLM ((u₂.trans V₄).symm (tensorVector z z')) =
        V₄.symm (tensorVector z z') :=
      (congrArg (fun q : P₀ ⟶ DefectObj.tensor P P' => (O.vacuumFunctor.map q).toCLM _)
        (castHom_eq_self _ s₂₃ w)).trans ((hs₂ _).trans (u₂.apply_symm_apply _))
    erw [hη]
    exact O.isRightWhiskerSplit_splitWhiskerRight M (H := H) (H' := H') (Y := P) (Y' := P')
      rfl rfl ξ ξ' ξ₀ z z' hξ

/-- **The associator of two right whiskers is monoidal**: on tensor products it is the tensor
product of the associators. -/
theorem whiskerAssocRightIso_tensor {p : O.PresentationFamily}
    (hp : O.IsMultiplicativeFamily M p) {H H' : SectorObj} {Y Y' Z Z' : DefectObj}
    (e₁ : H.tgt = Y.src) (e₂ : Y.tgt = Z.src) (e₁' : H'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src)
    (w : SectorHom.tgt (𝟙 (SectorObj.tensor H H')) ≫ eqToHom (tensor_whiskerable
        (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁') =
      eqToHom (tensor_whiskerable e₁ e₁') ≫ (O.splitTensor e₂ e₂').src)
    (w' : SectorHom.tgt (O.splitWhiskerRight M e₁ e₁') ≫
        eqToHom (tensor_composable e₂ e₂') = eqToHom (tensor_composable e₂ e₂') ≫
          (𝟙 (DefectObj.tensor Z Z') : DefectObj.tensor Z Z' ⟶ DefectObj.tensor Z Z').src) :
    (whiskerAssocRightIso p (SectorObj.tensor H H') (DefectObj.tensor Y Y')
          (DefectObj.tensor Z Z') (tensor_whiskerable e₁ e₁') (tensor_composable e₂ e₂')).hom ≫
        O.whiskerRightMap
          (Y := O.compObj (DefectObj.tensor Y Y') (DefectObj.tensor Z Z')
            (tensor_composable e₂ e₂'))
          (Y' := DefectObj.tensor (O.compObj Y Z e₂) (O.compObj Y' Z' e₂'))
          (tensor_whiskerable e₁ e₁')
          (tensor_whiskerable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁')
          (𝟙 (SectorObj.tensor H H')) (O.splitTensor e₂ e₂') w ≫
          O.splitWhiskerRight M (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' =
      O.whiskerRightMap
          (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (tensor_whiskerable e₁ e₁'))
          (H' := SectorObj.tensor (O.whiskerRightObj H Y e₁) (O.whiskerRightObj H' Y' e₁'))
          (tensor_composable e₂ e₂')
          (tensor_whiskerable (H := O.whiskerRightObj H Y e₁)
            (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂')
          (O.splitWhiskerRight M e₁ e₁') (𝟙 (DefectObj.tensor Z Z')) w' ≫
        O.splitWhiskerRight M (H := O.whiskerRightObj H Y e₁) (H' := O.whiskerRightObj H' Y' e₁')
            e₂ e₂' ≫
          SectorObj.tensorMap (whiskerAssocRightIso p H Y Z e₁ e₂).hom
            (whiskerAssocRightIso p H' Y' Z' e₁' e₂').hom := by
  refine SectorObj.hom_ext ?_ ?_ ?_
  · refine ((map_comp₃_eq upperFunctor (whiskerAssocRightIso_boundary p _ _ _ _ _).1
      (O.upper_whiskerRightMap _ _ _ _ w) (O.upper_splitWhiskerRight M
        (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁')).trans ?_).trans
      (map_comp₃_eq upperFunctor (O.upper_whiskerRightMap _ _ _ _ w')
        (O.upper_splitWhiskerRight M (H := O.whiskerRightObj H Y e₁)
          (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂') ((SectorObj.upper_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (whiskerAssocRightIso_boundary p H Y Z e₁ e₂).1
            (whiskerAssocRightIso_boundary p H' Y' Z' e₁' e₂').1))).symm
    have hw := congrArg DefectHom.tgt (O.upper_splitWhiskerRight M e₁ e₁')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H')
      e₁ e₂ e₁' e₂'
      w ((congrArg (· ≫ _) hw.symm).trans w')).trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _) (O.compMap_congr (upperFunctor.map_id _) rfl _ _)
    · exact congrArg (· ≫ _) (O.compMap_congr (O.upper_splitWhiskerRight M e₁ e₁') rfl _ _).symm
  · refine ((map_comp₃_eq lowerFunctor (whiskerAssocRightIso_boundary p _ _ _ _ _).2
      (O.lower_whiskerRightMap _ _ _ _ w) (O.lower_splitWhiskerRight M
        (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁')).trans ?_).trans
      (map_comp₃_eq lowerFunctor (O.lower_whiskerRightMap _ _ _ _ w')
        (O.lower_splitWhiskerRight M (H := O.whiskerRightObj H Y e₁)
          (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂') ((SectorObj.lower_tensorMap _ _).trans
          (congrArg₂ DefectObj.tensorMap (whiskerAssocRightIso_boundary p H Y Z e₁ e₂).2
            (whiskerAssocRightIso_boundary p H' Y' Z' e₁' e₂').2))).symm
    have hw := congrArg DefectHom.tgt (O.lower_splitWhiskerRight M e₁ e₁')
    refine Eq.trans ?_ ((O.compAssocIso_tensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H')
      e₁ e₂ e₁' e₂'
      w ((congrArg (· ≫ _) hw.symm).trans w')).trans ?_)
    · exact congrArg (fun q => _ ≫ q ≫ _) (O.compMap_congr (lowerFunctor.map_id _) rfl _ _)
    · exact congrArg (· ≫ _) (O.compMap_congr (O.lower_splitWhiskerRight M e₁ e₁') rfl _ _).symm
  · exact O.toCLM_whiskerAssocRightIso_tensor M hp e₁ e₂ e₁' e₂' w w'

end Operations

end FieldTheoryResults.ConformalNets

end
