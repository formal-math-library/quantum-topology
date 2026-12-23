/-
Transfers of horizontal fusions and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Whiskers
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# Transfers and tensor products

Let presentations of fused vacuum sectors respect tensor products, and let a morphism carry the
tensor product of two twisted vacuum sectors to the twisted vacuum sector of the tensor product.
Then the transfer to the fused vacuum sector of the tensor product, read on the whisker of a
tensor product, is the tensor product of the two transfers.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsTensorPresentation`: presentations respect tensor
  products.

## Main results

* `FieldTheoryResults.ConformalNets.IsFusionTransfer.tensor_right`,
  `FieldTheoryResults.ConformalNets.IsFusionTransfer.tensor_left`: transfers out of whiskers.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} (M : O.MiddleSplitting) {A B N A' B' N' : FiniteNet}
  {D : Defect A B} {E : Defect B N} {D' : Defect A' B'} {E' : Defect B' N'}

/-- The presentation `pT` of a tensor product carries fused products of tensor products to tensor
products of those of `p` and `p'`. -/
abbrev Operations.IsTensorPresentation (p : O.VacuumPresentation D E)
    (p' : O.VacuumPresentation D' E')
    (pT : O.VacuumPresentation (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect) : Prop :=
  IsHorizontalInterchange p p' pT (M.iso B B') (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (O.vacuumTensorSpace ⟨B, N, E⟩ ⟨B', N', E'⟩)
    (O.vacuumTensorSpace ⟨A, N, O.comp D E⟩ ⟨A', N', O.comp D' E'⟩)
    (O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
      (Y' := ⟨B', N', E'⟩) rfl rfl)).toCLM

/-- The identification of the vacuum sector of a composite of tensor products with the tensor
product of those of the composites. -/
abbrev Operations.vacuumSplit (D : Defect A B) (E : Defect B N) (D' : Defect A' B')
    (E' : Defect B' N') :
    (O.vacuum (O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
      (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)).sector.space →L[ℂ]
      HilbertTensor (O.vacuum (O.comp D E)).sector.space (O.vacuum (O.comp D' E')).sector.space :=
  (O.vacuumTensorSpace ⟨A, N, O.comp D E⟩
      ⟨A', N', O.comp D' E'⟩).toLinearIsometry.toContinuousLinearMap ∘L
    (O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
      (Y' := ⟨B', N', E'⟩) rfl rfl)).toCLM

variable {M} {p : O.VacuumPresentation D E} {p' : O.VacuumPresentation D' E'}
  {pT : O.VacuumPresentation (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
    (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect}

/-- **A transfer out of a right whisker of a tensor product is the tensor product of the
transfers.** -/
theorem IsFusionTransfer.tensor_right (hp : O.IsTensorPresentation M p p' pT)
    {U U₂ : Defect A B} {U' U₂' : Defect A' B'} {H : DefectSector U U₂}
    {H' : DefectSector U' U₂'} {V V₂ : Defect (A.tensor A') (B.tensor B')}
    {G : DefectSector V V₂}
    {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    {a' : (O.vacuum D').sector.space ≃ₗᵢ[ℂ] H'.sector.space}
    {aT : (O.vacuum (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).sector.space ≃ₗᵢ[ℂ]
      G.sector.space}
    (ha : ∀ n v, a (((O.vacuum D).sector.firstBimodule.right n).unop v) =
      (H.sector.firstBimodule.right n).unop (a v))
    (ha' : ∀ n v, a' (((O.vacuum D').sector.firstBimodule.right n).unop v) =
      (H'.sector.firstBimodule.right n).unop (a' v))
    (haT : ∀ n v, aT (((O.vacuum
        (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).sector.firstBimodule.right n).unop v) =
      (G.sector.firstBimodule.right n).unop (aT v))
    {μ : (SectorObj.tensor ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).sector.sector.space →L[ℂ]
      G.sector.space}
    (hμ : ∀ x x', μ ((SectorObj.space ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).symm
        (tensorVector (a x) (a' x'))) =
      aT ((O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩).symm (tensorVector x x')))
    {T : (O.whiskerRight H E).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space}
    (hT : IsFusionTransfer (O.rightFusion H E) p a (LinearIsometryEquiv.refl ℂ _) T)
    {T' : (O.whiskerRight H' E').sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D' E')).sector.space}
    (hT' : IsFusionTransfer (O.rightFusion H' E') p' a' (LinearIsometryEquiv.refl ℂ _) T')
    {TT : (O.whiskerRight G (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)).sector.space}
    (hTT : IsFusionTransfer (O.rightFusion G (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect) pT
      aT (LinearIsometryEquiv.refl ℂ _) TT)
    {k : (O.whiskerRight (SectorObj.tensor ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).sector
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).sector.space →L[ℂ]
      (O.whiskerRight G (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).sector.space}
    (hk : ∀ (ξ : (O.middle (B.tensor B')).boundedVectors
        (SectorObj.tensor ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).sector.sector.firstBimodule)
      (ξ' : (O.middle (B.tensor B')).boundedVectors G.sector.firstBimodule) η,
      (∀ v, ξ'.1 v = μ (ξ.1 v)) →
        k ((O.rightFusion (SectorObj.tensor ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).sector
            (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).iso
          ((O.rightFusion (SectorObj.tensor ⟨A, B, U, U₂, H⟩ ⟨A', B', U', U₂', H'⟩).sector
            (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).product.tmul ξ η)) =
        (O.rightFusion G (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).iso
          ((O.rightFusion G (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).product.tmul ξ' η))
    (v) :
    O.vacuumSplit D E D' E' (TT (k v)) =
      map (T.toContinuousLinearEquiv : (O.whiskerRight H E).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv : (O.whiskerRight H' E').sector.space →L[ℂ] _)
        (SectorObj.space (O.whiskerRightObj ⟨A, B, U, U₂, H⟩ ⟨B, N, E⟩ rfl)
          (O.whiskerRightObj ⟨A', B', U', U₂', H'⟩ ⟨B', N', E'⟩ rfl)
          ((O.splitWhiskerRight M (H := ⟨A, B, U, U₂, H⟩) (H' := ⟨A', B', U', U₂', H'⟩)
            (Y := ⟨B, N, E⟩) (Y' := ⟨B', N', E'⟩) rfl rfl).toCLM v)) := by
  let Ho : SectorObj := ⟨A, B, U, U₂, H⟩
  let Ho' : SectorObj := ⟨A', B', U', U₂', H'⟩
  let X₁ : DefectObj := ⟨A, B, D⟩
  let X₂ : DefectObj := ⟨A', B', D'⟩
  let VD := O.vacuumTensorSpace X₁ X₂
  let m : HilbertTensor (O.middle B).space (O.middle B').space →L[ℂ]
      (O.middle (B.tensor B')).space := (M.iso B B').symm.toLinearIsometry.toContinuousLinearMap
  let ET := (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect
  let c := O.rightFusion (SectorObj.tensor Ho Ho').sector ET
  let Φ : (O.whiskerRight (SectorObj.tensor Ho Ho').sector ET).sector.space →L[ℂ]
      HilbertTensor (O.vacuum (O.comp D E)).sector.space (O.vacuum (O.comp D' E')).sector.space :=
    O.vacuumSplit D E D' E' ∘L TT.toLinearIsometry.toContinuousLinearMap ∘L k
  let Ψ : (O.whiskerRight (SectorObj.tensor Ho Ho').sector ET).sector.space →L[ℂ]
      HilbertTensor (O.vacuum (O.comp D E)).sector.space (O.vacuum (O.comp D' E')).sector.space :=
    map (T.toContinuousLinearEquiv : (O.whiskerRight H E).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv : (O.whiskerRight H' E').sector.space →L[ℂ] _) ∘L
      (SectorObj.space (O.whiskerRightObj Ho ⟨B, N, E⟩ rfl)
          (O.whiskerRightObj Ho' ⟨B', N', E'⟩ rfl)).toLinearIsometry.toContinuousLinearMap ∘L
        (O.splitWhiskerRight M (H := Ho) (H' := Ho')
          (Y := ⟨B, N, E⟩) (Y' := ⟨B', N', E'⟩) rfl rfl).toCLM
  refine DFunLike.congr_fun (show Φ = Ψ from ext_horizontalFusion_tensor
    (V := O.vacuumTensorSpace ⟨B, N, E⟩ ⟨B', N', E'⟩)
    (SectorObj.isTensor Ho Ho') (M.isTensorSplit B B') c fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) v
  let z₁ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule :=
    (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
      (X' := (O.vacuum D).sector.firstBimodule)
      (a.symm.toContinuousLinearEquiv : H.sector.space →L[ℂ] (O.vacuum D).sector.space)
      (fun n => ContinuousLinearMap.ext fun v => a.injective <| (a.apply_symm_apply _).trans
        ((congrArg (H.sector.firstBimodule.right n).unop (a.apply_symm_apply v)).symm.trans
          (ha n (a.symm v)).symm)) ξ₁
  let z₂ : (O.middle B').boundedVectors (O.vacuum D').sector.firstBimodule :=
    (O.middle B').boundedVectorsComp (X := H'.sector.firstBimodule)
      (X' := (O.vacuum D').sector.firstBimodule)
      (a'.symm.toContinuousLinearEquiv : H'.sector.space →L[ℂ] (O.vacuum D').sector.space)
      (fun n => ContinuousLinearMap.ext fun v => a'.injective <| (a'.apply_symm_apply _).trans
        ((congrArg (H'.sector.firstBimodule.right n).unop (a'.apply_symm_apply v)).symm.trans
          (ha' n (a'.symm v)).symm)) ξ₂
  obtain ⟨z, hz⟩ := exists_tensor_boundedVector (U := VD)
    (X₁ := (O.vacuum D).sector.firstBimodule) (X₂ := (O.vacuum D').sector.firstBimodule)
    (X := (O.vacuum (DefectObj.tensor X₁ X₂).defect).sector.firstBimodule)
    ((B.tensorProduct B').bijective gluingInterval) (M.isTensorSplit B B')
    (fun n x hn v => ((O.isTensor_vacuumTensorSpace X₁ X₂).2.1 _ _ _ v).1 _
      ((B.tensorProduct B').map_left toGluingBlack n x hn))
    (fun n y hn v => ((O.isTensor_vacuumTensorSpace X₁ X₂).2.1 _ _ _ v).2 _
      ((B.tensorProduct B').map_right toGluingBlack n y hn)) z₁ z₂
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_transfer haT z
  have key : μ ∘L (SectorObj.space Ho Ho').symm.toLinearIsometry.toContinuousLinearMap ∘L
      map (a.toContinuousLinearEquiv : (O.vacuum D).sector.space →L[ℂ] H.sector.space)
        (a'.toContinuousLinearEquiv : (O.vacuum D').sector.space →L[ℂ] H'.sector.space) =
      aT.toLinearIsometry.toContinuousLinearMap ∘L
        VD.symm.toLinearIsometry.toContinuousLinearMap :=
    HilbertTensor.ext fun x x' =>
      (congrArg (fun t => μ ((SectorObj.space Ho Ho').symm t)) (map_tensorVector _ _ _ _)).trans
        (hμ x x')
  have h₁ : ∀ v, ξ'.1 v = μ (ξ.1 v) := fun v => by
    refine (hξ' v).trans ((congrArg aT ((VD.symm_apply_apply (z.1 v)).symm.trans
        (congrArg VD.symm (hz v)))).trans
      ((DFunLike.congr_fun key _).symm.trans ?_))
    refine congrArg μ ((LinearIsometryEquiv.symm_apply_eq _).2 (Eq.trans ?_ (hξ v).symm))
    refine (DFunLike.congr_fun (HilbertTensor.map_comp _ z₁.1 _ z₂.1) (M.iso B B' v)).symm.trans ?_
    exact congrArg₂ (fun s t => map s t (M.iso B B' v))
      (ContinuousLinearMap.ext fun x => a.apply_symm_apply (ξ₁.1 x))
      (ContinuousLinearMap.ext fun x => a'.apply_symm_apply (ξ₂.1 x))
  refine ((congrArg (fun t => O.vacuumSplit D E D' E' (TT t)) (hk ξ ξ' _ h₁)).trans
    ((congrArg (O.vacuumSplit D E D' E') (hTT z ξ' _ hξ')).trans
      (hp z₁ z₂ z η₁ η₂ hz))).trans ?_
  refine Eq.trans ?_ (congrArg (map _ _) (O.isRightWhiskerSplit_splitWhiskerRight M (H := Ho)
    (H' := Ho') (Y := ⟨B, N, E⟩) (Y' := ⟨B', N', E'⟩) rfl rfl ξ₁ ξ₂ ξ η₁ η₂ hξ)).symm
  exact ((map_tensorVector _ _ _ _).trans (congrArg₂ tensorVector
    (hT z₁ ξ₁ η₁ fun _ => (a.apply_symm_apply _).symm)
    (hT' z₂ ξ₂ η₂ fun _ => (a'.apply_symm_apply _).symm))).symm

/-- **A transfer out of a left whisker of a tensor product is the tensor product of the
transfers.** -/
theorem IsFusionTransfer.tensor_left (hp : O.IsTensorPresentation M p p' pT)
    {U U₂ : Defect B N} {U' U₂' : Defect B' N'} {H : DefectSector U U₂}
    {H' : DefectSector U' U₂'} {V V₂ : Defect (B.tensor B') (N.tensor N')}
    {G : DefectSector V V₂}
    {b : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    {b' : (O.vacuum E').sector.space ≃ₗᵢ[ℂ] H'.sector.space}
    {bT : (O.vacuum (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect).sector.space ≃ₗᵢ[ℂ]
      G.sector.space}
    {μ : (SectorObj.tensor ⟨B, N, U, U₂, H⟩ ⟨B', N', U', U₂', H'⟩).sector.sector.space →L[ℂ]
      G.sector.space}
    (hμ : ∀ x x', μ ((SectorObj.space ⟨B, N, U, U₂, H⟩ ⟨B', N', U', U₂', H'⟩).symm
        (tensorVector (b x) (b' x'))) =
      bT ((O.vacuumTensorSpace ⟨B, N, E⟩ ⟨B', N', E'⟩).symm (tensorVector x x')))
    {T : (O.whiskerLeft D H).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space}
    (hT : IsFusionTransfer (O.leftFusion D H) p (LinearIsometryEquiv.refl ℂ _) b T)
    {T' : (O.whiskerLeft D' H').sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D' E')).sector.space}
    (hT' : IsFusionTransfer (O.leftFusion D' H') p' (LinearIsometryEquiv.refl ℂ _) b' T')
    {TT : (O.whiskerLeft (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect G).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩).defect)).sector.space}
    (hTT : IsFusionTransfer (O.leftFusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect G) pT
      (LinearIsometryEquiv.refl ℂ _) bT TT)
    {k : (O.whiskerLeft (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
        (SectorObj.tensor ⟨B, N, U, U₂, H⟩ ⟨B', N', U', U₂', H'⟩).sector).sector.space →L[ℂ]
      (O.whiskerLeft (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect G).sector.space}
    (hk : ∀ (ξ : (O.middle (B.tensor B')).boundedVectors
        (O.vacuum (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect).sector.firstBimodule) η,
      k ((O.leftFusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
            (SectorObj.tensor ⟨B, N, U, U₂, H⟩ ⟨B', N', U', U₂', H'⟩).sector).iso
          ((O.leftFusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
            (SectorObj.tensor ⟨B, N, U, U₂, H⟩ ⟨B', N', U', U₂', H'⟩).sector).product.tmul ξ η)) =
        (O.leftFusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect G).iso
          ((O.leftFusion (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect G).product.tmul ξ
            (μ η)))
    (v) :
    O.vacuumSplit D E D' E' (TT (k v)) =
      map (T.toContinuousLinearEquiv : (O.whiskerLeft D H).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv : (O.whiskerLeft D' H').sector.space →L[ℂ] _)
        (SectorObj.space (O.whiskerLeftObj ⟨A, B, D⟩ ⟨B, N, U, U₂, H⟩ rfl)
          (O.whiskerLeftObj ⟨A', B', D'⟩ ⟨B', N', U', U₂', H'⟩ rfl)
          ((O.splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩)
            (H := ⟨B, N, U, U₂, H⟩) (H' := ⟨B', N', U', U₂', H'⟩) rfl rfl).toCLM v)) := by
  let Ho : SectorObj := ⟨B, N, U, U₂, H⟩
  let Ho' : SectorObj := ⟨B', N', U', U₂', H'⟩
  let X₁ : DefectObj := ⟨A, B, D⟩
  let X₂ : DefectObj := ⟨A', B', D'⟩
  let DT := (DefectObj.tensor X₁ X₂).defect
  let c := O.leftFusion DT (SectorObj.tensor Ho Ho').sector
  let Φ : (O.whiskerLeft DT (SectorObj.tensor Ho Ho').sector).sector.space →L[ℂ]
      HilbertTensor (O.vacuum (O.comp D E)).sector.space (O.vacuum (O.comp D' E')).sector.space :=
    O.vacuumSplit D E D' E' ∘L TT.toLinearIsometry.toContinuousLinearMap ∘L k
  let Ψ : (O.whiskerLeft DT (SectorObj.tensor Ho Ho').sector).sector.space →L[ℂ]
      HilbertTensor (O.vacuum (O.comp D E)).sector.space (O.vacuum (O.comp D' E')).sector.space :=
    map (T.toContinuousLinearEquiv : (O.whiskerLeft D H).sector.space →L[ℂ] _)
        (T'.toContinuousLinearEquiv : (O.whiskerLeft D' H').sector.space →L[ℂ] _) ∘L
      (SectorObj.space (O.whiskerLeftObj X₁ Ho rfl)
          (O.whiskerLeftObj X₂ Ho' rfl)).toLinearIsometry.toContinuousLinearMap ∘L
        (O.splitWhiskerLeft M (Y := X₁) (Y' := X₂) (H := Ho) (H' := Ho') rfl rfl).toCLM
  refine DFunLike.congr_fun (show Φ = Ψ from ext_horizontalFusion_tensor
    (V := SectorObj.space Ho Ho')
    (O.isTensor_vacuumTensorSpace X₁ X₂) (M.isTensorSplit B B') c
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) v
  have hη : μ ((SectorObj.space Ho Ho').symm (tensorVector η₁ η₂)) =
      bT ((O.vacuumTensorSpace ⟨B, N, E⟩ ⟨B', N', E'⟩).symm
        (tensorVector (b.symm η₁) (b'.symm η₂))) :=
    (congrArg₂ (fun s t => μ ((SectorObj.space Ho Ho').symm (tensorVector s t)))
      (b.apply_symm_apply η₁).symm (b'.apply_symm_apply η₂).symm).trans (hμ _ _)
  refine ((congrArg (fun t => O.vacuumSplit D E D' E' (TT t)) ((hk ξ _).trans
    (congrArg (fun t => (O.leftFusion DT G).iso ((O.leftFusion DT G).product.tmul ξ t)) hη))).trans
    ((congrArg (O.vacuumSplit D E D' E') (hTT ξ ξ _ fun _ => rfl)).trans
      (hp ξ₁ ξ₂ ξ _ _ hξ))).trans ?_
  let Tm := map
    (T.toContinuousLinearEquiv :
      (O.whiskerLeft D H).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space)
    (T'.toContinuousLinearEquiv :
      (O.whiskerLeft D' H').sector.space →L[ℂ] (O.vacuum (O.comp D' E')).sector.space)
  have hs := O.isLeftWhiskerSplit_splitWhiskerLeft M (Y := X₁) (Y' := X₂) (H := Ho) (H' := Ho')
    rfl rfl ξ₁ ξ₂ ξ η₁ η₂ hξ
  refine Eq.trans ?_ (congrArg Tm hs).symm
  refine Eq.trans ?_ (map_tensorVector _ _ _ _).symm
  refine congrArg₂ tensorVector ?_ ?_
  · exact ((congrArg (fun t => T ((O.leftFusion D H).iso ((O.leftFusion D H).product.tmul ξ₁ t)))
      (b.apply_symm_apply η₁).symm).trans (hT ξ₁ ξ₁ _ fun _ => rfl)).symm
  · exact ((congrArg (fun t => T' ((O.leftFusion D' H').iso
      ((O.leftFusion D' H').product.tmul ξ₂ t))) (b'.apply_symm_apply η₂).symm).trans
        (hT' ξ₂ ξ₂ _ fun _ => rfl)).symm

end FieldTheoryResults.ConformalNets
