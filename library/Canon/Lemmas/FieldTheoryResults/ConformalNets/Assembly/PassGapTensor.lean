/-
Gap units, whiskers over identities and presentations of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.TensorUnits
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs

/-!
# Identifications for the left pass of a tensor product

The vacuum sector of the identity defect of a tensor product of nets is the tensor product of
those of the factors, so that gap units are tensor products of gap units. The left whisker with
that identity, and the presentation of its composite, are compared with tensor products by the
comparisons of composites with identities.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_vacuumEquiv`: maps of vacuum sectors are unitaries.
* `FieldTheoryResults.ConformalNets.Choices.exists_identityVacuumSplit`: gap units of tensor products.
* `FieldTheoryResults.ConformalNets.Operations.exists_boundedVector_identityComparison`: bounded vectors of
  the vacuum sector of the identity defect of a tensor product of nets.
* `FieldTheoryResults.ConformalNets.Choices.whiskerIdentity_interchange`: whiskers over identities.
* `FieldTheoryResults.ConformalNets.Choices.exists_presentation_split`: presentations over identities.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open Functor.LaxMonoidal (μ)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided identityBraided
  Operations.compBraided instHomCoe ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- A map of vacuum sectors is a unitary, the canonical one of standard forms. -/
theorem exists_vacuumEquiv {X Y : DefectObj} (f : X ⟶ Y) :
    ∃ (W : (O.standard X.defect).space ≃ₗᵢ[ℂ] (O.standard Y.defect).space)
      (e : (O.vacuum X.defect).sector.space ≃ₗᵢ[ℂ] (O.vacuum Y.defect).sector.space),
      IsCanonicalUnitary (O.standard X.defect) (O.standard Y.defect)
          (f.iso.hom BiInterval.standard) W ∧
        (∀ v, e v = (O.vacuumFunctor.map f).toCLM v) ∧
        ∀ v, e (O.vacuumIso X.defect v) = O.vacuumIso Y.defect (W v) := by
  obtain ⟨W, hW, hT⟩ := (O.isVacuumMap_vacuumFunctor f).exists_isCanonicalUnitary
  refine ⟨W, ((O.vacuumIso X.defect).symm.trans W).trans (O.vacuumIso Y.defect), hW, fun v => ?_,
    fun v => congrArg (fun t => O.vacuumIso Y.defect (W t))
      ((O.vacuumIso X.defect).symm_apply_apply v)⟩
  obtain ⟨v, rfl⟩ := (O.vacuumIso X.defect).surjective v
  exact (congrArg (fun t => O.vacuumIso Y.defect (W t))
    ((O.vacuumIso X.defect).symm_apply_apply v)).trans (hT v).symm

/-- A bounded vector of the vacuum sector of the identity defect of a tensor product of nets is
the image of one of that of the tensor product of the identity defects. -/
theorem exists_boundedVector_identityComparison (A A' : FiniteNet)
    (ξ : (O.middle (A.tensor A')).boundedVectors
      (O.vacuum (Defect.identity (A.tensor A'))).sector.firstBimodule) :
    ∃ ξ₀ : (O.middle (A.tensor A')).boundedVectors (O.vacuumFunctor.obj
        (DefectObj.tensor (identityFunctor.obj A)
          (identityFunctor.obj A'))).sector.sector.firstBimodule,
      IsCanonicalUnitary (O.middle (A.tensor A')) (O.middle (A.tensor A'))
          ((DefectHom.tgt (identityComparison A A')).hom gluingInterval)
          (LinearIsometryEquiv.refl ℂ _) ∧
        ∀ v, ξ.1 v = (O.vacuumFunctor.map (identityComparison A A')).toCLM (ξ₀.1 v) := by
  let ι := identityComparison A A'
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.middle (A.tensor A'))
    (O.middle (A.tensor A')) ((DefectHom.tgt ι).hom gluingInterval)
    ((DefectHom.tgt ι).bijective _)
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ := hW.eq_refl
    (NormalStarAlgHom.ext fun y => congrArg (fun α : NetIso _ _ => α.hom gluingInterval y)
      (tgt_identityComparison A A'))
  obtain ⟨Wι, e, -, he, -⟩ := O.exists_vacuumEquiv ι
  have hbij : Function.Bijective (O.vacuumFunctor.map ι).toCLM := by
    rw [show ((O.vacuumFunctor.map ι).toCLM : _ → _) = e from (funext he).symm]
    exact e.bijective
  obtain ⟨ξ₀, hξ₀⟩ := exists_boundedVector_comap
    (X := (O.vacuumFunctor.obj (DefectObj.tensor (identityFunctor.obj A)
      (identityFunctor.obj A'))).sector.sector.firstBimodule)
    (X' := (O.vacuumFunctor.obj (identityFunctor.obj (A.tensor A'))).sector.sector.firstBimodule)
    (f := (O.vacuumFunctor.map ι).toCLM) hW.right hbij
    (fun n => SectorHom.comm_first (H := (O.vacuumFunctor.obj (DefectObj.tensor
        (identityFunctor.obj A) (identityFunctor.obj A'))).sector)
      (H' := (O.vacuumFunctor.obj (identityFunctor.obj (A.tensor A'))).sector)
      (O.vacuumFunctor.map ι) _ (congrArg DefectHom.tgt (O.vacuumFunctor_map_boundary ι).1) n) ξ
  exact ⟨ξ₀, hW, hξ₀⟩

end Operations

namespace Choices

variable (C : Choices)

/-- The vacuum sector of the identity defect of a tensor product of nets splits, carrying the gap
unit to the tensor product of the gap units. -/
theorem exists_identityVacuumSplit (A A' : FiniteNet) :
    ∃ U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity A)).sector.space
        (C.op.vacuum (Defect.identity A')).sector.space,
      (∀ y, U ((C.op.vacuumFunctor.map (identityComparison A A')).toCLM y) =
        C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A') y) ∧
      ∀ z, U (C.leftGapUnit (A.tensor A') z) = map
        ((C.leftGapUnit A).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
        ((C.leftGapUnit A').toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space)
        (C.middleSplitting.iso A A' z) := by
  let X := identityFunctor.obj A
  let Y := identityFunctor.obj A'
  obtain ⟨W, e, -, he, -⟩ := C.op.exists_vacuumEquiv (identityComparison A A')
  let U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (C.op.vacuum (Defect.identity A)).sector.space
      (C.op.vacuum (Defect.identity A')).sector.space :=
    e.symm.trans (C.op.vacuumTensorSpace X Y)
  have hU : ∀ y, U ((C.op.vacuumFunctor.map (identityComparison A A')).toCLM y) =
      C.op.vacuumTensorSpace X Y y := fun y =>
    congrArg (C.op.vacuumTensorSpace X Y)
      ((congrArg e.symm (he y).symm).trans (e.symm_apply_apply y))
  refine ⟨U, hU, fun z => ?_⟩
  refine DFunLike.congr_fun (SectorObj.operator_ext (C.middleSplitting.iso A A')
    (S := U.toLinearIsometry.toContinuousLinearMap ∘L
      ((C.leftGapUnit (A.tensor A')).toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space))
    (T := map ((C.leftGapUnit A).toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
      ((C.leftGapUnit A').toContinuousLinearEquiv :
        _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space) ∘L
      (C.middleSplitting.iso A A').toLinearIsometry.toContinuousLinearMap) fun a b => ?_) z
  refine (congrArg U (C.leftGapUnit_tensor A A' a b)).trans ((hU _).trans ?_)
  refine (congrArg (C.op.vacuumTensorSpace X Y) (C.op.vacuumTensorSpace_symm X Y
    (tensorVector (C.leftGapUnit A a) (C.leftGapUnit A' b))).symm).trans ?_
  refine ((C.op.vacuumTensorSpace X Y).apply_symm_apply _).trans ?_
  exact ((congrArg (map ((C.leftGapUnit A).toContinuousLinearEquiv :
      _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
    ((C.leftGapUnit A').toContinuousLinearEquiv :
      _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space))
    ((C.middleSplitting.iso A A').apply_symm_apply _)).trans (map_tensorVector _ _ _ _)).symm

/-- The comparison of a left whisker over the identity of a tensor product of nets. -/
abbrev whiskerIdentitySplit (H H' : SectorObj) :
    C.op.whiskerLeftObj (DefectObj.tensor (identityFunctor.obj H.src) (identityFunctor.obj H'.src))
        (SectorObj.tensor H H') (Operations.tensor_leftWhiskerable rfl rfl) ⟶
      C.op.whiskerLeftObj (identityFunctor.obj (H.src.tensor H'.src)) (SectorObj.tensor H H')
        rfl :=
  C.op.whiskerLeftMap (Y := DefectObj.tensor (identityFunctor.obj H.src)
    (identityFunctor.obj H'.src)) (Y' := identityFunctor.obj (H.src.tensor H'.src))
    (Operations.tensor_leftWhiskerable rfl rfl) rfl (identityComparison H.src H'.src) (𝟙 _)
    (comp_eqToHom_of_id (tgt_identityComparison H.src H'.src) rfl)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **A left whisker over the identity of a tensor product of nets is compared with the tensor
product of the whiskers by an interchange**: every operator that undoes the comparison of identity
defects and then splits is one. -/
theorem whiskerIdentity_interchange {A B A' B' : FiniteNet} {D E : Defect A B}
    {D' E' : Defect A' B'} (H : DefectSector D E) (H' : DefectSector D' E')
    {U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity A)).sector.space
        (C.op.vacuum (Defect.identity A')).sector.space}
    (hU : ∀ y, U ((C.op.vacuumFunctor.map (identityComparison A A')).toCLM y) =
      C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A') y)
    {m : (C.op.whiskerLeft (Defect.identity (A.tensor A'))
        (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector).sector.space →L[ℂ]
      (SectorObj.tensor (C.op.whiskerLeftObj (identityFunctor.obj A) ⟨A, B, D, E, H⟩ rfl)
        (C.op.whiskerLeftObj (identityFunctor.obj A')
          ⟨A', B', D', E', H'⟩ rfl)).sector.sector.space}
    (hm : ∀ x, m ((C.whiskerIdentitySplit ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).toCLM x) =
      (C.op.splitWhiskerLeft C.middleSplitting (Y := identityFunctor.obj A)
        (Y' := identityFunctor.obj A') (H := ⟨A, B, D, E, H⟩) (H' := ⟨A', B', D', E', H'⟩)
        rfl rfl).toCLM x) :
    IsHorizontalInterchange (C.op.leftFusion (Defect.identity A) H)
      (C.op.leftFusion (Defect.identity A') H')
      (C.op.leftFusion (Defect.identity (A.tensor A'))
        (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector)
      (C.middleSplitting.iso A A') U
      (SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
      (SectorObj.space (C.op.whiskerLeftObj (identityFunctor.obj A) ⟨A, B, D, E, H⟩ rfl)
        (C.op.whiskerLeftObj (identityFunctor.obj A') ⟨A', B', D', E', H'⟩ rfl)) m := by
  intro ξ₁ ξ₂ ξ η₁ η₂ hξ
  let h : SectorObj := ⟨A, B, D, E, H⟩
  let h' : SectorObj := ⟨A', B', D', E', H'⟩
  let X := DefectObj.tensor (identityFunctor.obj A) (identityFunctor.obj A')
  let Z := identityFunctor.obj (A.tensor A')
  let ι := identityComparison A A'
  obtain ⟨ξ₀, hW, hξ₀⟩ := C.op.exists_boundedVector_identityComparison A A' ξ
  have hξX : ∀ v, C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A')
      (ξ₀.1 v) = map ξ₁.1 ξ₂.1 (C.middleSplitting.iso A A' v) := fun v =>
    ((hU _).symm.trans (congrArg U (hξ₀ v).symm)).trans (hξ v)
  let η := (SectorObj.space h h').symm (tensorVector η₁ η₂)
  have w : ι.tgt ≫ eqToHom (rfl : A.tensor A' = A.tensor A') =
      eqToHom (Operations.tensor_leftWhiskerable (Y := identityFunctor.obj A)
        (Y' := identityFunctor.obj A') (H := h) (H' := h') rfl rfl) ≫
          SectorHom.src (𝟙 (SectorObj.tensor h h')) :=
    comp_eqToHom_of_id (tgt_identityComparison A A') rfl
  have hc : (castSectorHom _ rfl ι.tgt (𝟙 (SectorObj.tensor h h')) w).toCLM η = η :=
    congrArg (fun f : SectorHom _ _ => f.toCLM η)
      (castSectorHom_eq_self (H := SectorObj.tensor h h') (H' := SectorObj.tensor h h') ι.tgt _ w)
  have hl : (C.whiskerIdentitySplit h h').toCLM ((C.op.leftFusion X.defect
        (SectorObj.tensor h h').sector).iso
        ((C.op.leftFusion X.defect (SectorObj.tensor h h').sector).product.tmul ξ₀ η)) =
      (C.op.leftFusion (Defect.identity (A.tensor A')) (SectorObj.tensor h h').sector).iso
        ((C.op.leftFusion (Defect.identity (A.tensor A'))
          (SectorObj.tensor h h').sector).product.tmul ξ η) :=
    (C.op.whiskerLeftMap_apply (Y := X) (Y₂ := Z) _ rfl ι (𝟙 (SectorObj.tensor h h')) w hW ξ₀ ξ
      hξ₀ η).trans (congrArg (fun z => (C.op.leftFusion Z.defect
        (SectorObj.tensor h h').sector).iso ((C.op.leftFusion Z.defect
          (SectorObj.tensor h h').sector).product.tmul ξ z)) hc)
  refine ((congrArg (fun z => SectorObj.space _ _ (m z)) hl.symm).trans
    (congrArg (SectorObj.space _ _) (hm _))).trans ?_
  exact (congrArg (SectorObj.space _ _) (C.op.splitWhiskerLeft_apply C.middleSplitting
    (Y := identityFunctor.obj A) (Y' := identityFunctor.obj A') (H := h) (H' := h') rfl rfl hξX
      η₁ η₂)).trans ((SectorObj.space _ _).apply_symm_apply _)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The presentation over the identity of a tensor product of nets is the tensor product of the
presentations**, through every comparison of composites that splits the tensor product. -/
theorem exists_presentation_split
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {A B A' B' : FiniteNet} (E : Defect A B) (E' : Defect A' B')
    {U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity A)).sector.space
        (C.op.vacuum (Defect.identity A')).sector.space}
    (hU : ∀ y, U ((C.op.vacuumFunctor.map (identityComparison A A')).toCLM y) =
      C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A') y)
    (w : (identityComparison A A').tgt ≫ eqToHom (rfl : A.tensor A' = A.tensor A') =
      eqToHom (rfl : A.tensor A' = A.tensor A') ≫
        DefectHom.src (𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)))
    (κ : C.op.compObj (identityFunctor.obj (A.tensor A'))
        (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩) rfl ⟶
      DefectObj.tensor ⟨A, B, C.op.comp (Defect.identity A) E⟩
        ⟨A', B', C.op.comp (Defect.identity A') E'⟩)
    (hκ : C.op.compMap (X := DefectObj.tensor (identityFunctor.obj A) (identityFunctor.obj A'))
          (X' := identityFunctor.obj (A.tensor A')) (Y := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
          (Y' := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩) rfl rfl (identityComparison A A') (𝟙 _)
          w ≫ κ =
        C.op.splitTensor (X := identityFunctor.obj A) (Y := ⟨A, B, E⟩)
          (X' := identityFunctor.obj A') (Y' := ⟨A', B', E'⟩) rfl rfl) :
    ∃ (Wc : (C.op.vacuum (C.op.comp (Defect.identity (A.tensor A'))
          (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (C.op.comp (Defect.identity A) E)).sector.space
        (C.op.vacuum (C.op.comp (Defect.identity A') E')).sector.space)
      (W : (C.op.standard (C.op.comp (Defect.identity (A.tensor A'))
          (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)).space ≃ₗᵢ[ℂ]
        (C.op.standard (DefectObj.tensor ⟨A, B, C.op.comp (Defect.identity A) E⟩
          ⟨A', B', C.op.comp (Defect.identity A') E'⟩).defect).space),
      IsCanonicalUnitary _ _ (κ.iso.hom BiInterval.standard) W ∧
      (∀ z, Wc (C.op.vacuumIso (C.op.comp (Defect.identity (A.tensor A'))
          (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect) z) = map
        ((C.op.vacuumIso (C.op.comp (Defect.identity A) E)).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (C.op.comp (Defect.identity A) E)).sector.space)
        ((C.op.vacuumIso (C.op.comp (Defect.identity A') E')).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (C.op.comp (Defect.identity A') E')).sector.space)
        (C.op.tensorStandardIso ⟨A, B, C.op.comp (Defect.identity A) E⟩
          ⟨A', B', C.op.comp (Defect.identity A') E'⟩ (W z))) ∧
      IsHorizontalInterchange (C.presentation (Defect.identity A) E)
        (C.presentation (Defect.identity A') E')
        (C.presentation (Defect.identity (A.tensor A'))
          (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect)
        (C.middleSplitting.iso A A') U (C.op.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩) Wc
        (ContinuousLinearMap.id ℂ _) := by
  let X := DefectObj.tensor (identityFunctor.obj A) (identityFunctor.obj A')
  let Z := identityFunctor.obj (A.tensor A')
  let T := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩
  let ι := identityComparison A A'
  let V := C.op.vacuumTensorSpace ⟨A, B, C.op.comp (Defect.identity A) E⟩
    ⟨A', B', C.op.comp (Defect.identity A') E'⟩
  let k := C.op.compMap (X := X) (X' := Z) (Y := T) (Y' := T) rfl rfl ι (𝟙 T) w
  obtain ⟨W, e, hW, he, hev⟩ := C.op.exists_vacuumEquiv κ
  refine ⟨e.trans V, W, hW, fun z => (congrArg V (hev z)).trans
    (Operations.vacuumTensorSpace_apply _ _ _), fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_⟩
  obtain ⟨ξ₀, -, hξ₀⟩ := C.op.exists_boundedVector_identityComparison A A' ξ
  have hξX : ∀ v, C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A')
      (ξ₀.1 v) = map ξ₁.1 ξ₂.1 (C.middleSplitting.iso A A' v) := fun v =>
    ((hU _).symm.trans (congrArg U (hξ₀ v).symm)).trans (hξ v)
  have hp : Operations.RespectsVacuumMaps (C.presentation X.defect T.defect)
      (C.presentation Z.defect T.defect) ι (𝟙 T) k := by
    have h := C.respectsVacuumMaps (D := X.defect) (D' := Z.defect) (E := T.defect)
      (E' := T.defect) ι (DefectHom.tgt (𝟙 T))
      (castSrcIso (Y := T) (Y' := T) rfl rfl ι.tgt (𝟙 T) w) k.iso
      (C.op.isFusedIso_compMap (X := X) (X' := Z) (Y := T) (Y' := T) rfl rfl ι (𝟙 T) w)
    rw [← castHom_eq_self (Y := T) (Y' := T) ι.tgt (𝟙 T) w]
    exact h
  obtain ⟨W₀, hT⟩ := hp
  obtain rfl : W₀ = LinearIsometryEquiv.refl ℂ _ := hT.isCanonicalUnitary.eq_refl
    (NormalStarAlgHom.ext fun y => congrArg (fun α : NetIso _ _ => α.hom gluingInterval y)
      (congrArg DefectHom.src (C.op.vacuumFunctor_map_boundary (𝟙 T)).1))
  let η := (C.op.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩).symm (tensorVector η₁ η₂)
  have hη : (C.op.vacuumFunctor.map (𝟙 T)).toCLM η = η :=
    congrArg (fun f : SectorHom _ _ => f.toCLM η) (C.op.vacuumFunctor.map_id T)
  have hk : (C.op.vacuumFunctor.map k).toCLM ((C.presentation X.defect T.defect).iso
        ((C.presentation X.defect T.defect).product.tmul ξ₀ η)) =
      (C.presentation Z.defect T.defect).iso
        ((C.presentation Z.defect T.defect).product.tmul ξ η) := by
    refine ((C.presentation Z.defect T.defect).iso.symm_apply_eq.1
      (hT.map_tmul ξ₀ ξ η fun v => hξ₀ v)).trans ?_
    exact congrArg (fun z => (C.presentation Z.defect T.defect).iso
      ((C.presentation Z.defect T.defect).product.tmul ξ z)) hη
  refine ((congrArg (fun z => V (e z)) hk.symm).trans (congrArg V (he _))).trans ?_
  refine (congrArg (fun f : SectorHom _ _ => V (f.toCLM _))
    ((C.op.vacuumFunctor.map_comp k κ).symm.trans (congrArg C.op.vacuumFunctor.map hκ))).trans ?_
  exact C.isHorizontalInterchange_presentation (D := Defect.identity A) (D' := Defect.identity A')
    (hC (Defect.identity A) E).1 (hC (Defect.identity A') E').1 (hC (Defect.identity A) E).2
    (hC (Defect.identity A') E').2 (hC _ _).2 ξ₁ ξ₂ ξ₀ η₁ η₂ hξX

end Choices

end FieldTheoryResults.ConformalNets

end
