/-
Gap units, whiskers over identities and presentations of tensor products, on the right.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassUnitaries
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightExchange

/-!
# Identifications for the right pass of a tensor product

One identification of the vacuum sector of the identity defect of a tensor product of nets makes
both gap units tensor products. With it the right whisker with that identity is a tensor product of
whiskers through a unitary, the presentation of its composite is a tensor product of presentations,
and tensor products of bounded vectors for the gluing interval are bounded vectors.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.exists_identityVacuumSplitRight`: right gap units.
* `FieldTheoryResults.ConformalNets.exists_boundedVector_firstTensor`: bounded vectors for gluing intervals.
* `FieldTheoryResults.ConformalNets.Choices.exists_whiskerRightIdentityTensor`: the unitary of whiskers.
* `FieldTheoryResults.ConformalNets.Choices.whiskerRightIdentity_interchange`: whiskers over identities.
* `FieldTheoryResults.ConformalNets.Choices.exists_presentation_splitRight`: presentations over identities.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- A tensor product of bounded vectors for the gluing intervals of two sectors is one of their
tensor product. -/
theorem exists_boundedVector_firstTensor {O : Operations} (M : O.MiddleSplitting)
    (H H' : SectorObj) (ξ₁ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule)
    (ξ₂ : (O.middle H'.tgt).boundedVectors H'.sector.sector.firstBimodule) :
    ∃ ξ : (O.middle (H.tgt.tensor H'.tgt)).boundedVectors
        (SectorObj.tensor H H').sector.sector.firstBimodule,
      ∀ v, SectorObj.space H H' (ξ.1 v) = map ξ₁.1 ξ₂.1 (M.iso H.tgt H'.tgt v) := by
  have hU := SectorObj.isTensor H H'
  exact exists_tensor_boundedVector ((H.tgt.tensorProduct H'.tgt).bijective gluingInterval)
    (M.isTensorSplit H.tgt H'.tgt) (X₁ := H.sector.sector.firstBimodule)
    (X₂ := H'.sector.sector.firstBimodule)
    (X := (SectorObj.tensor H H').sector.sector.firstBimodule) (U := SectorObj.space H H')
    (fun z x hz v => (hU.2.1 _ _ _ v).1 _
      ((H.tgt.tensorProduct H'.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => (hU.2.1 _ _ _ v).2 _
      ((H.tgt.tensorProduct H'.tgt).map_right toGluingBlack z y hz)) ξ₁ ξ₂

namespace Choices

variable (C : Choices)

/-- The vacuum sector of the identity defect of a tensor product of nets splits, carrying the
right gap unit to the tensor product of the right gap units. -/
theorem exists_identityVacuumSplitRight (A A' : FiniteNet) :
    ∃ U : (C.op.vacuum (Defect.identity (A.tensor A'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity A)).sector.space
        (C.op.vacuum (Defect.identity A')).sector.space,
      (∀ y, U ((C.op.vacuumFunctor.map (identityComparison A A')).toCLM y) =
        C.op.vacuumTensorSpace (identityFunctor.obj A) (identityFunctor.obj A') y) ∧
      ∀ z, U (C.rightGapUnit (A.tensor A') z) = map
        ((C.rightGapUnit A).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (Defect.identity A)).sector.space)
        ((C.rightGapUnit A').toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (Defect.identity A')).sector.space)
        (C.middleSplitting.iso A A' z) := by
  obtain ⟨U, hU, hgap⟩ := C.exists_identityVacuumSplit A A'
  exact ⟨U, hU, C.rightGapUnit_tensor hgap⟩

/-- The comparison of a right whisker over the identity of a tensor product of nets. -/
abbrev whiskerRightIdentitySplit (H H' : SectorObj) :
    C.op.whiskerRightObj (SectorObj.tensor H H')
        (DefectObj.tensor (identityFunctor.obj H.tgt) (identityFunctor.obj H'.tgt))
        (Operations.tensor_whiskerable rfl rfl) ⟶
      C.op.whiskerRightObj (SectorObj.tensor H H') (identityFunctor.obj (H.tgt.tensor H'.tgt))
        rfl :=
  C.op.whiskerRightMap (Y := DefectObj.tensor (identityFunctor.obj H.tgt)
    (identityFunctor.obj H'.tgt)) (Y' := identityFunctor.obj (H.tgt.tensor H'.tgt))
    (Operations.tensor_whiskerable rfl rfl) rfl (𝟙 _) (identityComparison H.tgt H'.tgt)
    (comp_eqToHom_of_id rfl (src_identityComparison H.tgt H'.tgt))

/-- The comparison of a right whisker over an identity is an isomorphism. -/
theorem isIso_whiskerRightIdentitySplit (H H' : SectorObj) :
    IsIso (C.whiskerRightIdentitySplit H H') := by
  let X := DefectObj.tensor (identityFunctor.obj H.tgt) (identityFunctor.obj H'.tgt)
  let Z := identityFunctor.obj (H.tgt.tensor H'.tgt)
  let ι := identityComparison H.tgt H'.tgt
  let T := SectorObj.tensor H H'
  have e : T.tgt = X.src := Operations.tensor_whiskerable rfl rfl
  have h₀ : DefectObj.srcFunctor.map ι = 𝟙 _ := src_identityComparison _ _
  have h₁ : DefectHom.src (inv ι) = NetIso.id _ := by
    refine ((Category.comp_id _).symm.trans (congrArg (DefectObj.srcFunctor.map (inv ι) ≫ ·)
      h₀.symm)).trans ?_
    exact ((DefectObj.srcFunctor.map_comp _ _).symm.trans
      (congrArg DefectObj.srcFunctor.map (IsIso.inv_hom_id ι))).trans
      (DefectObj.srcFunctor.map_id _)
  have w : SectorHom.tgt (𝟙 T) ≫ eqToHom (rfl : T.tgt = Z.src) = eqToHom e ≫ ι.src :=
    comp_eqToHom_of_id rfl (src_identityComparison _ _)
  have w' : SectorHom.tgt (𝟙 T) ≫ eqToHom e = eqToHom (rfl : T.tgt = Z.src) ≫ (inv ι).src :=
    comp_eqToHom_of_id rfl h₁
  refine ⟨⟨C.op.whiskerRightMap (Y := Z) (Y' := X) rfl e (𝟙 T) (inv ι) w', ?_, ?_⟩⟩
  · refine (C.op.whiskerRightMap_comp (Y := X) (Y' := Z) (Y'' := X) e rfl e (𝟙 T) ι (𝟙 T) (inv ι)
      w w' ?_).symm.trans ?_
    · rw [IsIso.hom_inv_id, Category.id_comp]
      exact comp_eqToHom_of_id rfl rfl
    · simp only [IsIso.hom_inv_id, Category.id_comp]
      exact C.op.whiskerRightMap_id e _
  · refine (C.op.whiskerRightMap_comp (Y := Z) (Y' := X) (Y'' := Z) rfl e rfl (𝟙 T) (inv ι) (𝟙 T) ι
      w' w ?_).symm.trans ?_
    · rw [IsIso.inv_hom_id, Category.id_comp]
      exact comp_eqToHom_of_id rfl rfl
    · simp only [IsIso.inv_hom_id, Category.id_comp]
      exact C.op.whiskerRightMap_id (Y := Z) rfl _

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- The comparison of a right whisker over an identity is an isometry. -/
theorem norm_whiskerRightIdentitySplit (H H' : SectorObj) (x) :
    ‖(C.whiskerRightIdentitySplit H H').toCLM x‖ = ‖x‖ := by
  let X := DefectObj.tensor (identityFunctor.obj H.tgt) (identityFunctor.obj H'.tgt)
  let Z := identityFunctor.obj (H.tgt.tensor H'.tgt)
  let ι := identityComparison H.tgt H'.tgt
  let T := SectorObj.tensor H H'
  have e : T.tgt = X.src := Operations.tensor_whiskerable rfl rfl
  have w : SectorHom.tgt (𝟙 T) ≫ eqToHom (rfl : T.tgt = Z.src) = eqToHom e ≫ ι.src :=
    comp_eqToHom_of_id rfl (src_identityComparison _ _)
  obtain ⟨W, hT⟩ := C.op.isConnesFusionMap_whiskerRightMap (Y := X) (Y₂ := Z) e rfl (𝟙 T) ι w
  obtain ⟨Wι, u, -, hu, -⟩ := C.op.exists_vacuumEquiv ι
  have hc : castHom (Y := X) (Y' := Z) e rfl (SectorHom.tgt (𝟙 T)) ι w = ι :=
    castHom_eq_self (Y := X) (Y' := Z) _ ι w
  have hv : ∀ y, (C.op.vacuumFunctor.map
      (castHom (Y := X) (Y' := Z) e rfl (SectorHom.tgt (𝟙 T)) ι w)).toCLM y =
        (C.op.vacuumFunctor.map ι).toCLM y := fun y =>
    congrArg (fun c => (C.op.vacuumFunctor.map c).toCLM y) hc
  obtain ⟨r, rfl⟩ := (C.op.rightFusion T.sector (castSrc e)).iso.surjective x
  refine (((C.op.rightFusion T.sector (castSrc (rfl : T.tgt = Z.src))).iso.symm.norm_map
    _).symm.trans ?_).trans ((C.op.rightFusion T.sector (castSrc e)).iso.norm_map r).symm
  refine IsFusedOperator.norm_apply (fun a b => rfl) (fun a b => ?_) hT r
  exact ((congrArg₂ (inner ℂ) (hv a) (hv b)).trans
    (congrArg₂ (inner ℂ) (hu a).symm (hu b).symm)).trans (u.inner_map_map a b)

/-- **The right whisker with the identity of a tensor product of nets is, through a unitary, the
tensor product of the whiskers.** -/
theorem exists_whiskerRightIdentityTensor (H H' : SectorObj) :
    ∃ V : (C.op.whiskerRightObj (SectorObj.tensor H H')
          (identityFunctor.obj (H.tgt.tensor H'.tgt)) rfl).sector.sector.space ≃ₗᵢ[ℂ]
        (SectorObj.tensor (C.op.whiskerRightObj H (identityFunctor.obj H.tgt) rfl)
          (C.op.whiskerRightObj H' (identityFunctor.obj H'.tgt) rfl)).sector.sector.space,
      ∀ x, V ((C.whiskerRightIdentitySplit H H').toCLM x) =
        (C.op.splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj H.tgt)
          (Y' := identityFunctor.obj H'.tgt) (H := H) (H' := H') rfl rfl).toCLM x := by
  have := C.isIso_whiskerRightIdentitySplit H H'
  let k := LinearIsometryEquiv.ofSurjective
    ⟨(C.whiskerRightIdentitySplit H H').toCLM.toLinearMap, C.norm_whiskerRightIdentitySplit H H'⟩
    (SectorObj.surjective_toCLM (C.whiskerRightIdentitySplit H H'))
  let Y := identityFunctor.obj H.tgt
  let Y' := identityFunctor.obj H'.tgt
  have hU := SectorObj.isTensor H H'
  have hw := C.middleSplitting.isTensorSplit H.tgt H'.tgt
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU
    (C.op.isTensor_vacuumTensorSpace Y Y') hw
    (SectorObj.space (C.op.whiskerRightObj H Y rfl) (C.op.whiskerRightObj H' Y' rfl))
    (C.op.rightFusion H.sector Y.defect) (C.op.rightFusion H'.sector Y'.defect)
    (C.op.rightFusion (SectorObj.tensor H H').sector (DefectObj.tensor Y Y').defect)
  exact ⟨k.symm.trans u, fun x => (congrArg u (k.symm_apply_apply x)).trans
    (DFunLike.congr_fun (hu.eq hU hw (C.op.isRightWhiskerSplit_splitWhiskerRight
      C.middleSplitting (H := H) (H' := H') (Y := Y) (Y' := Y') rfl rfl)) x)⟩

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **A right whisker over the identity of a tensor product of nets is compared with the tensor
product of the whiskers by an interchange**: every operator that undoes the comparison of identity
defects and then splits is one. -/
theorem whiskerRightIdentity_interchange {A B A' B' : FiniteNet} {D E : Defect A B}
    {D' E' : Defect A' B'} (H : DefectSector D E) (H' : DefectSector D' E')
    {U : (C.op.vacuum (Defect.identity (B.tensor B'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity B)).sector.space
        (C.op.vacuum (Defect.identity B')).sector.space}
    (hU : ∀ y, U ((C.op.vacuumFunctor.map (identityComparison B B')).toCLM y) =
      C.op.vacuumTensorSpace (identityFunctor.obj B) (identityFunctor.obj B') y)
    {m : (C.op.whiskerRight (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
        (Defect.identity (B.tensor B'))).sector.space →L[ℂ]
      (SectorObj.tensor (C.op.whiskerRightObj ⟨A, B, D, E, H⟩ (identityFunctor.obj B) rfl)
        (C.op.whiskerRightObj ⟨A', B', D', E', H'⟩
          (identityFunctor.obj B') rfl)).sector.sector.space}
    (hm : ∀ x, m ((C.whiskerRightIdentitySplit ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).toCLM x) =
      (C.op.splitWhiskerRight C.middleSplitting (Y := identityFunctor.obj B)
        (Y' := identityFunctor.obj B') (H := ⟨A, B, D, E, H⟩) (H' := ⟨A', B', D', E', H'⟩)
        rfl rfl).toCLM x) :
    IsHorizontalInterchange (C.op.rightFusion H (Defect.identity B))
      (C.op.rightFusion H' (Defect.identity B'))
      (C.op.rightFusion (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
        (Defect.identity (B.tensor B')))
      (C.middleSplitting.iso B B') (SectorObj.space ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩) U
      (SectorObj.space (C.op.whiskerRightObj ⟨A, B, D, E, H⟩ (identityFunctor.obj B) rfl)
        (C.op.whiskerRightObj ⟨A', B', D', E', H'⟩ (identityFunctor.obj B') rfl)) m := by
  intro ξ₁ ξ₂ ξ η₁ η₂ hξ
  let h : SectorObj := ⟨A, B, D, E, H⟩
  let h' : SectorObj := ⟨A', B', D', E', H'⟩
  let X := DefectObj.tensor (identityFunctor.obj B) (identityFunctor.obj B')
  let Z := identityFunctor.obj (B.tensor B')
  let ι := identityComparison B B'
  let η := (C.op.vacuumTensorSpace (identityFunctor.obj B) (identityFunctor.obj B')).symm
    (tensorVector η₁ η₂)
  have w : SectorHom.tgt (𝟙 (SectorObj.tensor h h')) ≫ eqToHom (rfl : B.tensor B' = B.tensor B') =
      eqToHom (Operations.tensor_whiskerable (Y := identityFunctor.obj B)
        (Y' := identityFunctor.obj B') (H := h) (H' := h') rfl rfl) ≫ ι.src :=
    comp_eqToHom_of_id rfl (src_identityComparison B B')
  have hc : (C.op.vacuumFunctor.map (castHom (Y := X) (Y' := Z) _ rfl
      (SectorHom.tgt (𝟙 (SectorObj.tensor h h'))) ι w)).toCLM η =
        U.symm (tensorVector η₁ η₂) := by
    rw [show castHom (Y := X) (Y' := Z) _ rfl (SectorHom.tgt (𝟙 (SectorObj.tensor h h'))) ι w = ι
      from castHom_eq_self (Y := X) (Y' := Z) _ ι w]
    exact U.injective (((hU η).trans ((C.op.vacuumTensorSpace _ _).apply_symm_apply _)).trans
      (U.apply_symm_apply _).symm)
  have hl : (C.whiskerRightIdentitySplit h h').toCLM ((C.op.rightFusion
        (SectorObj.tensor h h').sector X.defect).iso
        ((C.op.rightFusion (SectorObj.tensor h h').sector X.defect).product.tmul ξ η)) =
      (C.op.rightFusion (SectorObj.tensor h h').sector (Defect.identity (B.tensor B'))).iso
        ((C.op.rightFusion (SectorObj.tensor h h').sector
          (Defect.identity (B.tensor B'))).product.tmul ξ (U.symm (tensorVector η₁ η₂))) :=
    (C.op.whiskerRightMap_apply (Y := X) (Y₂ := Z) _ rfl (𝟙 (SectorObj.tensor h h')) ι w
      (W := LinearIsometryEquiv.refl ℂ _) (isCanonicalUnitary_id _) ξ ξ (fun _ => rfl) η).trans
      (congrArg (fun z => (C.op.rightFusion (SectorObj.tensor h h').sector Z.defect).iso
        ((C.op.rightFusion (SectorObj.tensor h h').sector Z.defect).product.tmul ξ z)) hc)
  refine ((congrArg (fun z => SectorObj.space _ _ (m z)) hl.symm).trans
    (congrArg (SectorObj.space _ _) (hm _))).trans ?_
  exact (congrArg (SectorObj.space _ _) (C.op.splitWhiskerRight_apply C.middleSplitting
    (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B') (H := h) (H' := h') rfl rfl hξ
      η₁ η₂)).trans ((SectorObj.space _ _).apply_symm_apply _)

set_option maxHeartbeats 800000 in
-- the Connes fusion makes the unification of instances slow
/-- **The presentation over the identity of a tensor product of nets on the right is the tensor
product of the presentations**, through every comparison of composites that splits the tensor
product. -/
theorem exists_presentation_splitRight
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    {A B A' B' : FiniteNet} (E : Defect A B) (E' : Defect A' B')
    {U : (C.op.vacuum (Defect.identity (B.tensor B'))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (Defect.identity B)).sector.space
        (C.op.vacuum (Defect.identity B')).sector.space}
    (hU : ∀ y, U ((C.op.vacuumFunctor.map (identityComparison B B')).toCLM y) =
      C.op.vacuumTensorSpace (identityFunctor.obj B) (identityFunctor.obj B') y)
    (w : DefectHom.tgt (𝟙 (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)) ≫
        eqToHom (rfl : B.tensor B' = B.tensor B') =
      eqToHom (rfl : B.tensor B' = B.tensor B') ≫ (identityComparison B B').src)
    (κ : C.op.compObj (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
        (identityFunctor.obj (B.tensor B')) rfl ⟶
      DefectObj.tensor ⟨A, B, C.op.comp E (Defect.identity B)⟩
        ⟨A', B', C.op.comp E' (Defect.identity B')⟩)
    (hκ : C.op.compMap (X := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
          (X' := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩)
          (Y := DefectObj.tensor (identityFunctor.obj B) (identityFunctor.obj B'))
          (Y' := identityFunctor.obj (B.tensor B')) rfl rfl (𝟙 _) (identityComparison B B') w ≫ κ =
        C.op.splitTensor (X := ⟨A, B, E⟩) (Y := identityFunctor.obj B)
          (X' := ⟨A', B', E'⟩) (Y' := identityFunctor.obj B') rfl rfl) :
    ∃ (Wc : (C.op.vacuum (C.op.comp (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect
          (Defect.identity (B.tensor B')))).sector.space ≃ₗᵢ[ℂ] HilbertTensor
        (C.op.vacuum (C.op.comp E (Defect.identity B))).sector.space
        (C.op.vacuum (C.op.comp E' (Defect.identity B'))).sector.space)
      (W : (C.op.standard (C.op.comp (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect
          (Defect.identity (B.tensor B')))).space ≃ₗᵢ[ℂ]
        (C.op.standard (DefectObj.tensor ⟨A, B, C.op.comp E (Defect.identity B)⟩
          ⟨A', B', C.op.comp E' (Defect.identity B')⟩).defect).space),
      IsCanonicalUnitary _ _ (κ.iso.hom BiInterval.standard) W ∧
      (∀ z, Wc (C.op.vacuumIso (C.op.comp (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect
          (Defect.identity (B.tensor B'))) z) = map
        ((C.op.vacuumIso (C.op.comp E (Defect.identity B))).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (C.op.comp E (Defect.identity B))).sector.space)
        ((C.op.vacuumIso (C.op.comp E' (Defect.identity B'))).toContinuousLinearEquiv :
          _ →L[ℂ] (C.op.vacuum (C.op.comp E' (Defect.identity B'))).sector.space)
        (C.op.tensorStandardIso ⟨A, B, C.op.comp E (Defect.identity B)⟩
          ⟨A', B', C.op.comp E' (Defect.identity B')⟩ (W z))) ∧
      IsHorizontalInterchange (C.presentation E (Defect.identity B))
        (C.presentation E' (Defect.identity B'))
        (C.presentation (DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩).defect
          (Defect.identity (B.tensor B')))
        (C.middleSplitting.iso B B') (C.op.vacuumTensorSpace ⟨A, B, E⟩ ⟨A', B', E'⟩) U Wc
        (ContinuousLinearMap.id ℂ _) := by
  let X := DefectObj.tensor (identityFunctor.obj B) (identityFunctor.obj B')
  let Z := identityFunctor.obj (B.tensor B')
  let T := DefectObj.tensor ⟨A, B, E⟩ ⟨A', B', E'⟩
  let ι := identityComparison B B'
  let V := C.op.vacuumTensorSpace ⟨A, B, C.op.comp E (Defect.identity B)⟩
    ⟨A', B', C.op.comp E' (Defect.identity B')⟩
  let k := C.op.compMap (X := T) (X' := T) (Y := X) (Y' := Z) rfl rfl (𝟙 T) ι w
  obtain ⟨W, e, hW, he, hev⟩ := C.op.exists_vacuumEquiv κ
  refine ⟨e.trans V, W, hW, fun z => (congrArg V (hev z)).trans
    (Operations.vacuumTensorSpace_apply _ _ _), fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_⟩
  have hp : Operations.RespectsVacuumMaps (C.presentation T.defect X.defect)
      (C.presentation T.defect Z.defect) (𝟙 T) ι k := by
    have h := C.respectsVacuumMaps (D := T.defect) (D' := T.defect) (E := X.defect)
      (E' := Z.defect) (𝟙 T) ι.tgt
      (castSrcIso (Y := X) (Y' := Z) rfl rfl (DefectHom.tgt (𝟙 T)) ι w) k.iso
      (C.op.isFusedIso_compMap (X := T) (X' := T) (Y := X) (Y' := Z) rfl rfl (𝟙 T) ι w)
    exact (congrArg (fun q : X ⟶ Z => Operations.RespectsVacuumMaps
      (C.presentation T.defect X.defect) (C.presentation T.defect Z.defect) (𝟙 T) q k)
      (castHom_eq_self (Y := X) (Y' := Z) (DefectHom.tgt (𝟙 T)) ι w)).mp h
  obtain ⟨W₀, hT⟩ := hp
  obtain rfl : W₀ = LinearIsometryEquiv.refl ℂ _ := hT.isCanonicalUnitary.eq_refl
    (NormalStarAlgHom.ext fun y => congrArg (fun α : NetIso _ _ => α.hom gluingInterval y)
      ((congrArg DefectHom.src (C.op.vacuumFunctor_map_boundary ι).1).trans
        (src_identityComparison B B')))
  let η := (C.op.vacuumTensorSpace (identityFunctor.obj B) (identityFunctor.obj B')).symm
    (tensorVector η₁ η₂)
  have hη : (C.op.vacuumFunctor.map ι).toCLM η = U.symm (tensorVector η₁ η₂) :=
    U.injective (((hU η).trans ((C.op.vacuumTensorSpace _ _).apply_symm_apply _)).trans
      (U.apply_symm_apply _).symm)
  have hξ₀ : ∀ v, ξ.1 v = (C.op.vacuumFunctor.map (𝟙 T)).toCLM (ξ.1 v) := fun v =>
    (congrArg (fun f : SectorHom _ _ => f.toCLM (ξ.1 v)) (C.op.vacuumFunctor.map_id T)).symm
  have hk : (C.op.vacuumFunctor.map k).toCLM ((C.presentation T.defect X.defect).iso
        ((C.presentation T.defect X.defect).product.tmul ξ η)) =
      (C.presentation T.defect Z.defect).iso
        ((C.presentation T.defect Z.defect).product.tmul ξ (U.symm (tensorVector η₁ η₂))) := by
    refine ((C.presentation T.defect Z.defect).iso.symm_apply_eq.1
      (hT.map_tmul ξ ξ η fun v => hξ₀ v)).trans ?_
    exact congrArg (fun z => (C.presentation T.defect Z.defect).iso
      ((C.presentation T.defect Z.defect).product.tmul ξ z)) hη
  refine ((congrArg (fun z => V (e z)) hk.symm).trans (congrArg V (he _))).trans ?_
  refine (congrArg (fun f : SectorHom _ _ => V (f.toCLM _))
    ((C.op.vacuumFunctor.map_comp k κ).symm.trans (congrArg C.op.vacuumFunctor.map hκ))).trans ?_
  exact C.isHorizontalInterchange_presentation (E := Defect.identity B) (E' := Defect.identity B')
    (hC E (Defect.identity B)).1 (hC E' (Defect.identity B')).1 (hC E (Defect.identity B)).2
    (hC E' (Defect.identity B')).2 (hC _ _).2 ξ₁ ξ₂ ξ η₁ η₂ hξ

end Choices

end FieldTheoryResults.ConformalNets

end
