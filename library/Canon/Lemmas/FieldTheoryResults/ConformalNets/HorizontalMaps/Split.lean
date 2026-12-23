/-
The comparison of composites of tensor products of defects with tensor products of composites.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Factors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.FusionTensor

/-!
# Composites of tensor products of defects

The composite of two tensor products of defects is the tensor product of the composites, by the
only isomorphism over identities of nets that carries the two maps of the one fusion to the
tensor products of the maps of the other two. It is natural in morphisms of composable defects
and commutes with moving brackets, with exchanging factors and with removing the unit.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.splitTensor`: the comparison.
* `FieldTheoryResults.ConformalNets.Operations.compUnit`: the composite of the unit with itself is the unit.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open DefectObj (tensor tensorProduct tensorMap reassociation exchange removal unit)

namespace Operations

variable (op : Operations) {X X' X'' X₂ X₂' Y Y' Y'' Y₂ Y₂' Z : DefectObj}

/-- Morphisms out of a composite are determined on the images of the two defects. -/
theorem compObj_hom_ext {e : X.tgt = Y.src} {k k' : op.compObj X Y e ⟶ Z} (hs : k.src = k'.src)
    (ht : k.tgt = k'.tgt)
    (hl : ∀ I x, k.iso.hom I ((op.compFusion X Y e).left I x) =
      k'.iso.hom I ((op.compFusion X Y e).left I x))
    (hr : ∀ I y, k.iso.hom I ((op.compFusion X Y e).right I y) =
      k'.iso.hom I ((op.compFusion X Y e).right I y)) : k = k' :=
  DefectHom.ext hs ht fun I z =>
    congr_elements z ((op.compFusion X Y e).hom_ext (hl I) (hr I))

/-- The tensor products of two composable pairs are composable. -/
theorem tensor_composable (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    (tensor X X').tgt = (tensor Y Y').src :=
  congrArg₂ FiniteNet.tensor e e'

/-- A composite of tensor products has one comparison with the tensor product of composites. -/
theorem exists_split (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    ∃ κ : op.compObj (tensor X X') (tensor Y Y') (tensor_composable e e') ⟶
        tensor (op.compObj X Y e) (op.compObj X' Y' e'),
      κ.src = NetIso.id _ ∧ κ.tgt = NetIso.id _ ∧ ∀ I,
        IsTensorMap ((tensorProduct X X').iso I.leftPart)
          ((tensorProduct (op.compObj X Y e) (op.compObj X' Y' e')).iso I)
          ((op.compFusion X Y e).left I) ((op.compFusion X' Y' e').left I)
          ((κ.iso.hom I).comp ((op.compFusion _ _ (tensor_composable e e')).left I)) ∧
        IsTensorMap ((castTensorProduct e e').iso I.rightPart)
          ((tensorProduct (op.compObj X Y e) (op.compObj X' Y' e')).iso I)
          ((op.compFusion X Y e).right I) ((op.compFusion X' Y' e').right I)
          ((κ.iso.hom I).comp ((op.compFusion _ _ (tensor_composable e e')).right I)) := by
  have := X.defect.separable BiInterval.standard
  have := X'.defect.separable BiInterval.standard
  have := (castSrc e).separable BiInterval.standard
  have := (castSrc e').separable BiInterval.standard
  obtain ⟨κ, hκ, -⟩ := existsUnique_iso_fusion_tensor X.tgt.isConformal X'.tgt.isConformal
    (tensor X X').tgt.isConformal (tensorProduct X X') (castTensorProduct e e')
    (tensorProduct (op.compObj X Y e) (op.compObj X' Y' e')) (op.compFusion X Y e)
    (op.compFusion X' Y' e') (op.compFusion _ _ (tensor_composable e e'))
  exact ⟨⟨NetIso.id _, NetIso.id _,
    ⟨κ.hom, κ.bijective, κ.natural, κ.natural_white, κ.natural_black⟩⟩, rfl, rfl, hκ⟩

/-- The comparison of a composite of tensor products with the tensor product of composites. -/
def splitTensor (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    op.compObj (tensor X X') (tensor Y Y') (tensor_composable e e') ⟶
      tensor (op.compObj X Y e) (op.compObj X' Y' e') :=
  (op.exists_split e e').choose

/-- It lies over the identity of the white nets. -/
theorem splitTensor_src (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    (op.splitTensor e e').src = NetIso.id _ :=
  (op.exists_split e e').choose_spec.1

/-- It lies over the identity of the black nets. -/
theorem splitTensor_tgt (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) :
    (op.splitTensor e e').tgt = NetIso.id _ :=
  (op.exists_split e e').choose_spec.2.1

/-- It is the tensor product of the maps of the two fusions. -/
theorem isTensorMap_splitTensor (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (I : BiInterval) :
    IsTensorMap ((tensorProduct X X').iso I.leftPart)
        ((tensorProduct (op.compObj X Y e) (op.compObj X' Y' e')).iso I)
        ((op.compFusion X Y e).left I) ((op.compFusion X' Y' e').left I)
        (((op.splitTensor e e').iso.hom I).comp
          ((op.compFusion _ _ (tensor_composable e e')).left I)) ∧
      IsTensorMap ((castTensorProduct e e').iso I.rightPart)
        ((tensorProduct (op.compObj X Y e) (op.compObj X' Y' e')).iso I)
        ((op.compFusion X Y e).right I) ((op.compFusion X' Y' e').right I)
        (((op.splitTensor e e').iso.hom I).comp
          ((op.compFusion _ _ (tensor_composable e e')).right I)) :=
  (op.exists_split e e').choose_spec.2.2 I

/-- **The comparison is natural.** -/
theorem splitTensor_natural (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (e₂ : X₂.tgt = Y₂.src)
    (e₂' : X₂'.tgt = Y₂'.src) (f : X ⟶ X₂) (g : Y ⟶ Y₂) (f' : X' ⟶ X₂') (g' : Y' ⟶ Y₂')
    (w : f.tgt ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : (tensorMap f f').tgt ≫ eqToHom (tensor_composable e₂ e₂') =
      eqToHom (tensor_composable e e') ≫ (tensorMap g g').src) :
    op.splitTensor e e' ≫ tensorMap (op.compMap e e₂ f g w) (op.compMap e' e₂' f' g' w') =
      op.compMap _ _ (tensorMap f f') (tensorMap g g') w'' ≫ op.splitTensor e₂ e₂' := by
  refine op.compObj_hom_ext ?_ ?_ (fun I x => ?_) (fun I y => ?_)
  · show (op.splitTensor e e').src.comp _ = NetIso.comp _ (op.splitTensor e₂ e₂').src
    rw [op.splitTensor_src, op.splitTensor_src]
    exact NetIso.ext fun _ _ => rfl
  · show (op.splitTensor e e').tgt.comp _ = NetIso.comp _ (op.splitTensor e₂ e₂').tgt
    rw [op.splitTensor_tgt, op.splitTensor_tgt]
    exact NetIso.ext fun _ _ => rfl
  · exact split_natural ((tensorProduct _ _).bijective I.leftPart)
      ((tensorProduct _ _).bijective I) (op.isTensorMap_splitTensor e e' I).1
      (op.isTensorMap_splitTensor e₂ e₂' I).1 (DefectObj.isTensorMap_tensorMap _ _ I)
      (DefectObj.isTensorMap_tensorMap f f' I.leftPart) (op.isFusedIso_compMap e e₂ f g w I).1
      (op.isFusedIso_compMap e' e₂' f' g' w' I).1 (op.isFusedIso_compMap _ _ _ _ w'' I).1 x
  · exact split_natural ((castTensorProduct e e').bijective I.rightPart)
      ((tensorProduct _ _).bijective I) (op.isTensorMap_splitTensor e e' I).2
      (op.isTensorMap_splitTensor e₂ e₂' I).2 (DefectObj.isTensorMap_tensorMap _ _ I)
      (isTensorMap_castSrcIso e e' e₂ e₂' f.tgt f'.tgt (tensorMap f f').tgt g g' w w' w''
        I.rightPart) (op.isFusedIso_compMap e e₂ f g w I).2
      (op.isFusedIso_compMap e' e₂' f' g' w' I).2 (op.isFusedIso_compMap _ _ _ _ w'' I).2 y

/-- **The comparison commutes with moving brackets.** -/
theorem splitTensor_reassociation (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (e'' : X''.tgt = Y''.src)
    (w : (reassociation X X' X'').tgt ≫
        eqToHom (tensor_composable e (tensor_composable e' e'')) =
      eqToHom (tensor_composable (tensor_composable e e') e'') ≫ (reassociation Y Y' Y'').src) :
    op.splitTensor (tensor_composable e e') e'' ≫
        tensorMap (op.splitTensor e e') (𝟙 (op.compObj X'' Y'' e'')) ≫ reassociation _ _ _ =
      op.compMap _ _ (reassociation X X' X'') (reassociation Y Y' Y'') w ≫
        op.splitTensor e (tensor_composable e' e'') ≫
          tensorMap (𝟙 (op.compObj X Y e)) (op.splitTensor e' e'') := by
  refine op.compObj_hom_ext ?_ ?_ (fun I x => ?_) (fun I y => ?_)
  · show (op.splitTensor _ _).src.comp (NetIso.comp (FiniteNet.tensorMap
        (op.splitTensor e e').src _) _) = NetIso.comp _ (NetIso.comp (op.splitTensor _ _).src
        (FiniteNet.tensorMap _ (op.splitTensor e' e'').src))
    simp only [op.splitTensor_src]
    erw [FiniteNet.tensorMap_id, FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  · show (op.splitTensor _ _).tgt.comp (NetIso.comp (FiniteNet.tensorMap
        (op.splitTensor e e').tgt _) _) = NetIso.comp _ (NetIso.comp (op.splitTensor _ _).tgt
        (FiniteNet.tensorMap _ (op.splitTensor e' e'').tgt))
    simp only [op.splitTensor_tgt]
    erw [FiniteNet.tensorMap_id, FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  · exact split_reassociation ((tensorProduct X X').bijective I.leftPart)
      ((tensorProduct (tensor X X') X'').bijective I.leftPart)
      ((tensorProduct X' X'').bijective I.leftPart)
      ((tensorProduct (op.compObj X Y e)
        (tensor (op.compObj X' Y' e') (op.compObj X'' Y'' e''))).bijective I)
      (op.isTensorMap_splitTensor e e' I).1
      (op.isTensorMap_splitTensor e' e'' I).1
      (op.isTensorMap_splitTensor (tensor_composable e e') e'' I).1
      (op.isTensorMap_splitTensor e (tensor_composable e' e'') I).1
      (DefectObj.isTensorMap_tensorMap (op.splitTensor e e') (𝟙 (op.compObj X'' Y'' e'')) I)
      (DefectObj.isTensorMap_tensorMap (𝟙 (op.compObj X Y e)) (op.splitTensor e' e'') I)
      (DefectObj.isReassociationMap_reassociation X X' X'' I.leftPart)
      (DefectObj.isReassociationMap_reassociation (op.compObj X Y e) (op.compObj X' Y' e')
        (op.compObj X'' Y'' e'') I)
      (op.isFusedIso_compMap _ _ _ _ w I).1 x
  · obtain ⟨_, b, D⟩ := Y
    obtain ⟨_, b', D'⟩ := Y'
    obtain ⟨_, b'', D''⟩ := Y''
    cases e; cases e'; cases e''
    let P : DefectObj := ⟨X.tgt, b, D⟩
    let P' : DefectObj := ⟨X'.tgt, b', D'⟩
    let P'' : DefectObj := ⟨X''.tgt, b'', D''⟩
    exact split_reassociation (ι := (tensorProduct P P').iso I.rightPart)
      (π := (tensorProduct (tensor P P') P'').iso I.rightPart)
      (ι₂ := (tensorProduct P' P'').iso I.rightPart)
      (π' := (tensorProduct P (tensor P' P'')).iso I.rightPart)
      ((tensorProduct P P').bijective _) ((tensorProduct (tensor P P') P'').bijective _)
      ((tensorProduct P' P'').bijective _) ((tensorProduct _ _).bijective I)
      (op.isTensorMap_splitTensor (X := X) (X' := X') (Y := P) (Y' := P') rfl rfl I).2
      (op.isTensorMap_splitTensor (X := X') (X' := X'') (Y := P') (Y' := P'') rfl rfl I).2
      (op.isTensorMap_splitTensor (X := tensor X X') (X' := X'') (Y := tensor P P') (Y' := P'')
        rfl rfl I).2
      (op.isTensorMap_splitTensor (X := X) (X' := tensor X' X'') (Y := P) (Y' := tensor P' P'')
        rfl rfl I).2
      (DefectObj.isTensorMap_tensorMap
        (op.splitTensor (X := X) (X' := X') (Y := P) (Y' := P') rfl rfl)
        (𝟙 (op.compObj X'' P'' rfl)) I)
      (DefectObj.isTensorMap_tensorMap (𝟙 (op.compObj X P rfl))
        (op.splitTensor (X := X') (X' := X'') (Y := P') (Y' := P'') rfl rfl) I)
      (DefectObj.isReassociationMap_reassociation P P' P'' I.rightPart)
      (DefectObj.isReassociationMap_reassociation (op.compObj X P rfl) (op.compObj X' P' rfl)
        (op.compObj X'' P'' rfl) I)
      (op.isFusedIso_compMap _ _ (reassociation X X' X'') (reassociation P P' P'') w I).2 y

/-- **The comparison commutes with exchanging factors.** -/
theorem splitTensor_exchange (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (w : (exchange X X').tgt ≫ eqToHom (tensor_composable e' e) =
      eqToHom (tensor_composable e e') ≫ (exchange Y Y').src) :
    op.splitTensor e e' ≫ exchange _ _ =
      op.compMap _ _ (exchange X X') (exchange Y Y') w ≫ op.splitTensor e' e := by
  refine op.compObj_hom_ext ?_ ?_ (fun I x => ?_) (fun I y => ?_)
  · show (op.splitTensor e e').src.comp _ = NetIso.comp _ (op.splitTensor e' e).src
    rw [op.splitTensor_src, op.splitTensor_src]
    exact NetIso.ext fun _ _ => rfl
  · show (op.splitTensor e e').tgt.comp _ = NetIso.comp _ (op.splitTensor e' e).tgt
    rw [op.splitTensor_tgt, op.splitTensor_tgt]
    exact NetIso.ext fun _ _ => rfl
  · exact split_exchange ((tensorProduct _ _).bijective I.leftPart)
      ((tensorProduct _ _).bijective I) (op.isTensorMap_splitTensor e e' I).1
      (op.isTensorMap_splitTensor e' e I).1
      (DefectObj.isExchangeMap_exchange X X' I.leftPart)
      (DefectObj.isExchangeMap_exchange _ _ I) (op.isFusedIso_compMap _ _ _ _ w I).1 x
  · exact split_exchange ((castTensorProduct e e').bijective I.rightPart)
      ((tensorProduct _ _).bijective I) (op.isTensorMap_splitTensor e e' I).2
      (op.isTensorMap_splitTensor e' e I).2 (isExchangeMap_castSrcIso e e' _ w I.rightPart)
      (DefectObj.isExchangeMap_exchange _ _ I) (op.isFusedIso_compMap _ _ _ _ w I).2 y

/-- The composite of the unit with itself, compared with the unit. -/
def compUnit : op.compObj unit unit rfl ⟶ unit :=
  op.exists_compUnit.choose

/-- It lies over the identity of the white net. -/
theorem compUnit_src : op.compUnit.src = NetIso.id _ :=
  op.exists_compUnit.choose_spec.1

/-- It lies over the identity of the black net. -/
theorem compUnit_tgt : op.compUnit.tgt = NetIso.id _ :=
  op.exists_compUnit.choose_spec.2

/-- **The comparison commutes with removing the unit.** -/
theorem splitTensor_removal (e : X.tgt = Y.src)
    (w : (removal X).tgt ≫ eqToHom e =
      eqToHom (tensor_composable (X' := unit) (Y' := unit) e rfl) ≫ (removal Y).src) :
    op.splitTensor (X' := unit) (Y' := unit) e rfl ≫
        tensorMap (𝟙 (op.compObj X Y e)) op.compUnit ≫ removal _ =
      op.compMap _ _ (removal X) (removal Y) w := by
  refine op.compObj_hom_ext ?_ ?_ (fun I x => ?_) (fun I y => ?_)
  · show (op.splitTensor (X' := unit) (Y' := unit) e rfl).src.comp
      (NetIso.comp (FiniteNet.tensorMap _ op.compUnit.src) _) = _
    rw [op.compUnit_src]
    erw [op.splitTensor_src, FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  · show (op.splitTensor (X' := unit) (Y' := unit) e rfl).tgt.comp
      (NetIso.comp (FiniteNet.tensorMap _ op.compUnit.tgt) _) = _
    rw [op.compUnit_tgt]
    erw [op.splitTensor_tgt, FiniteNet.tensorMap_id]
    exact NetIso.ext fun _ _ => rfl
  · exact split_removal
      (op.isTensorMap_splitTensor (X' := unit) (Y' := unit) e rfl I).1
      (DefectObj.isTensorMap_tensorMap (𝟙 (op.compObj X Y e)) op.compUnit I)
      (DefectObj.isRightUnitMap_removal X I.leftPart)
      (DefectObj.isRightUnitMap_removal _ I) (op.isFusedIso_compMap _ _ _ _ w I).1 x
  · exact split_removal
      (op.isTensorMap_splitTensor (X' := unit) (Y' := unit) e rfl I).2
      (DefectObj.isTensorMap_tensorMap (𝟙 (op.compObj X Y e)) op.compUnit I)
      (isRightUnitMap_castSrcIso e _ w I.rightPart)
      (DefectObj.isRightUnitMap_removal _ I) (op.isFusedIso_compMap _ _ _ _ w I).2 y

end Operations

end FieldTheoryResults.ConformalNets
