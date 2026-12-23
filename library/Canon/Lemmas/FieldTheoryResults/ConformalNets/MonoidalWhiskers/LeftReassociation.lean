/-
The comparison of left whiskers with tensor products respects moving brackets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison

/-!
# The comparison of left whiskers and the reassociation

The left whisker of the two reassociations moves the brackets of a fused product of threefold
tensor products: the canonical unitary over the reassociation of the middle algebras moves the
brackets of the standard forms, and the two maps of sectors those of vectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerLeft_reassociation`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H H' H'' : SectorObj} {Y Y' Y'' : DefectObj}

/-- The map of vacuum sectors of a reassociation moves the brackets of vectors. -/
theorem vacuumFunctor_reassociation_apply (a : (O.vacuumFunctor.obj Y).sector.sector.space)
    (b : (O.vacuumFunctor.obj Y').sector.sector.space)
    (c : (O.vacuumFunctor.obj Y'').sector.sector.space) :
    (O.vacuumFunctor.map (DefectObj.reassociation Y Y' Y'')).toCLM
        ((O.vacuumTensorSpace (DefectObj.tensor Y Y') Y'').symm
          (tensorVector ((O.vacuumTensorSpace Y Y').symm (tensorVector a b)) c)) =
      (O.vacuumTensorSpace Y (DefectObj.tensor Y' Y'')).symm
        (tensorVector a ((O.vacuumTensorSpace Y' Y'').symm (tensorVector b c))) := by
  rw [O.vacuumTensorSpace_symm Y Y', O.vacuumTensorSpace_symm Y' Y'']
  have h := congrArg (fun k : SectorObj.tensor (SectorObj.tensor (O.vacuumFunctor.obj Y)
      (O.vacuumFunctor.obj Y')) (O.vacuumFunctor.obj Y'') ⟶
        O.vacuumFunctor.obj (DefectObj.tensor Y (DefectObj.tensor Y' Y'')) =>
      k.toCLM ((SectorObj.space _ _).symm (tensorVector
        ((SectorObj.space _ _).symm (tensorVector a b)) c)))
    (O.vacuumComparison_reassociation Y Y' Y'')
  simp only [SectorObj.comp_apply, SectorObj.tensorMap_apply, SectorObj.reassociation_apply,
    SectorObj.id_apply] at h
  exact (congrArg _ (O.vacuumTensorSpace_symm (DefectObj.tensor Y Y') Y'' _)).trans
    (h.trans (O.vacuumTensorSpace_symm Y (DefectObj.tensor Y' Y'') _).symm)

/-- The left side of the law on a fused product of threefold tensor products. -/
theorem splitWhiskerLeft_reassociation_left (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    {ξ₁ : (O.middle Y.tgt).boundedVectors (O.vacuumFunctor.obj Y).sector.sector.firstBimodule}
    {ξ₂ : (O.middle Y'.tgt).boundedVectors (O.vacuumFunctor.obj Y').sector.sector.firstBimodule}
    {ξ₃ : (O.middle Y''.tgt).boundedVectors (O.vacuumFunctor.obj Y'').sector.sector.firstBimodule}
    {ξ₁₂ : (O.middle (Y.tgt.tensor Y'.tgt)).boundedVectors
      (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule}
    {ξ : (O.middle ((Y.tgt.tensor Y'.tgt).tensor Y''.tgt)).boundedVectors
      (O.vacuumFunctor.obj
        (DefectObj.tensor (DefectObj.tensor Y Y') Y'')).sector.sector.firstBimodule}
    (h₁₂ : ∀ v, O.vacuumTensorSpace Y Y' (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso Y.tgt Y'.tgt v))
    (h : ∀ v, O.vacuumTensorSpace (DefectObj.tensor Y Y') Y'' (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (M.iso (Y.tgt.tensor Y'.tgt) Y''.tgt v))
    (η₁ : (castSectorObj e).sector.sector.space)
    (η₂ : (castSectorObj e').sector.sector.space)
    (η₃ : (castSectorObj e'').sector.sector.space) :
    (SectorObj.reassociation (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')
        (O.whiskerLeftObj Y'' H'' e'')).toCLM
      ((SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 (O.whiskerLeftObj Y'' H'' e''))).toCLM
        ((O.splitWhiskerLeft M (tensor_leftWhiskerable e e') e'').toCLM
          ((O.leftFusion (DefectObj.tensor (DefectObj.tensor Y Y') Y'').defect
            (castSector (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e''))).iso
          ((O.leftFusion (DefectObj.tensor (DefectObj.tensor Y Y') Y'').defect
            (castSector (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e''))).product.tmul ξ
            ((castSectorSpace (tensor_leftWhiskerable e e') e'').symm
              (tensorVector ((castSectorSpace e e').symm (tensorVector η₁ η₂)) η₃)))))) =
      (SectorObj.space (O.whiskerLeftObj Y H e)
          (SectorObj.tensor (O.whiskerLeftObj Y' H' e') (O.whiskerLeftObj Y'' H'' e''))).symm
        (tensorVector ((O.leftFusion Y.defect (castSector e)).iso
            ((O.leftFusion Y.defect (castSector e)).product.tmul ξ₁ η₁))
          ((SectorObj.space (O.whiskerLeftObj Y' H' e') (O.whiskerLeftObj Y'' H'' e'')).symm
            (tensorVector ((O.leftFusion Y'.defect (castSector e')).iso
                ((O.leftFusion Y'.defect (castSector e')).product.tmul ξ₂ η₂))
              ((O.leftFusion Y''.defect (castSector e'')).iso
                ((O.leftFusion Y''.defect (castSector e'')).product.tmul ξ₃ η₃))))) := by
  rw [O.splitWhiskerLeft_apply M (tensor_leftWhiskerable e e') e'' h
    ((castSectorSpace e e').symm (tensorVector η₁ η₂)) η₃]
  erw [SectorObj.tensorMap_apply, O.splitWhiskerLeft_apply M e e' h₁₂ η₁ η₂]
  exact SectorObj.reassociation_apply _ _ _

/-- The right side of the law on a fused product of threefold tensor products. -/
theorem splitWhiskerLeft_reassociation_right (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    (w : (DefectObj.reassociation Y Y' Y'').tgt ≫
        eqToHom (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src)
    {ξ₁ : (O.middle Y.tgt).boundedVectors (O.vacuumFunctor.obj Y).sector.sector.firstBimodule}
    {ξ₂ : (O.middle Y'.tgt).boundedVectors (O.vacuumFunctor.obj Y').sector.sector.firstBimodule}
    {ξ₃ : (O.middle Y''.tgt).boundedVectors (O.vacuumFunctor.obj Y'').sector.sector.firstBimodule}
    {ξ₁₂ : (O.middle (Y.tgt.tensor Y'.tgt)).boundedVectors
      (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule}
    {ξ : (O.middle ((Y.tgt.tensor Y'.tgt).tensor Y''.tgt)).boundedVectors
      (O.vacuumFunctor.obj
        (DefectObj.tensor (DefectObj.tensor Y Y') Y'')).sector.sector.firstBimodule}
    (h₁₂ : ∀ v, O.vacuumTensorSpace Y Y' (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso Y.tgt Y'.tgt v))
    (h : ∀ v, O.vacuumTensorSpace (DefectObj.tensor Y Y') Y'' (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (M.iso (Y.tgt.tensor Y'.tgt) Y''.tgt v))
    (η₁ : (castSectorObj e).sector.sector.space)
    (η₂ : (castSectorObj e').sector.sector.space)
    (η₃ : (castSectorObj e'').sector.sector.space) :
    (SectorObj.tensorMap (𝟙 (O.whiskerLeftObj Y H e)) (O.splitWhiskerLeft M e' e'')).toCLM
      ((O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'')).toCLM
        ((O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
          (SectorObj.reassociation H H' H'') w).toCLM
          ((O.leftFusion (DefectObj.tensor (DefectObj.tensor Y Y') Y'').defect
            (castSector (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e''))).iso
          ((O.leftFusion (DefectObj.tensor (DefectObj.tensor Y Y') Y'').defect
            (castSector (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e''))).product.tmul ξ
            ((castSectorSpace (tensor_leftWhiskerable e e') e'').symm
              (tensorVector ((castSectorSpace e e').symm (tensorVector η₁ η₂)) η₃)))))) =
      (SectorObj.space (O.whiskerLeftObj Y H e)
          (SectorObj.tensor (O.whiskerLeftObj Y' H' e') (O.whiskerLeftObj Y'' H'' e''))).symm
        (tensorVector ((O.leftFusion Y.defect (castSector e)).iso
            ((O.leftFusion Y.defect (castSector e)).product.tmul ξ₁ η₁))
          ((SectorObj.space (O.whiskerLeftObj Y' H' e') (O.whiskerLeftObj Y'' H'' e'')).symm
            (tensorVector ((O.leftFusion Y'.defect (castSector e')).iso
                ((O.leftFusion Y'.defect (castSector e')).product.tmul ξ₂ η₂))
              ((O.leftFusion Y''.defect (castSector e'')).iso
                ((O.leftFusion Y''.defect (castSector e'')).product.tmul ξ₃ η₃))))) := by
  obtain ⟨ξ₂₃, h₂₃⟩ := exists_tensor_boundedVector
    (X₁ := (O.vacuumFunctor.obj Y').sector.sector.firstBimodule)
    (X₂ := (O.vacuumFunctor.obj Y'').sector.sector.firstBimodule)
    (X := (O.vacuumFunctor.obj (DefectObj.tensor Y' Y'')).sector.sector.firstBimodule)
    (U := O.vacuumTensorSpace Y' Y'')
    ((Y'.tgt.tensorProduct Y''.tgt).bijective gluingInterval)
    (M.isTensorSplit Y'.tgt Y''.tgt)
    (fun z x hz v => ((O.isTensor_vacuumTensorSpace Y' Y'').2.1 _ _ _ v).1 _
      ((Y'.tgt.tensorProduct Y''.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => ((O.isTensor_vacuumTensorSpace Y' Y'').2.1 _ _ _ v).2 _
      ((Y'.tgt.tensorProduct Y''.tgt).map_right toGluingBlack z y hz)) ξ₂ ξ₃
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.middle (DefectObj.tensor (DefectObj.tensor Y Y') Y'').tgt)
    (O.middle (DefectObj.tensor Y (DefectObj.tensor Y' Y'')).tgt)
    ((DefectHom.tgt (DefectObj.reassociation Y Y' Y'')).hom gluingInterval)
    ((DefectHom.tgt (DefectObj.reassociation Y Y' Y'')).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (O.vacuumFunctor.obj
      (DefectObj.tensor (DefectObj.tensor Y Y') Y'')).sector.sector.firstBimodule)
    (X' := (O.vacuumFunctor.obj
      (DefectObj.tensor Y (DefectObj.tensor Y' Y''))).sector.sector.firstBimodule)
    (f := (O.vacuumFunctor.map (DefectObj.reassociation Y Y' Y'')).toCLM)
    ((DefectHom.tgt _).bijective gluingInterval) hW.right
    (SectorHom.comm_first
      (H := (O.vacuumFunctor.obj (DefectObj.tensor (DefectObj.tensor Y Y') Y'')).sector)
      (H' := (O.vacuumFunctor.obj (DefectObj.tensor Y (DefectObj.tensor Y' Y''))).sector)
      (O.vacuumFunctor.map (DefectObj.reassociation Y Y' Y'')) _ (O.tgt_vacuumFunctor_map _)) ξ
  have h' := map_reassociated
    (M.reassociation (χ := DefectHom.tgt (DefectObj.reassociation Y Y' Y'')) rfl hW)
    (O.vacuumFunctor_reassociation_apply (Y := Y) (Y' := Y') (Y'' := Y'')) h₁₂ h₂₃ h hξ'
  refine (congrArg (fun v => (SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')).toCLM
    ((O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'')).toCLM v))
      ((O.whiskerLeftMap_apply _ _ _ _ w hW ξ ξ' hξ' _).trans
        (congrArg (fun η => (O.leftFusion (DefectObj.tensor Y (DefectObj.tensor Y' Y'')).defect
          (castSector (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')))).iso
          ((O.leftFusion (DefectObj.tensor Y (DefectObj.tensor Y' Y'')).defect
        (castSector (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')))).product.tmul ξ' η))
          (castSectorHom_reassociation_apply e e' e'' _ w η₁ η₂ η₃)))).trans ?_
  exact (congrArg (SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')).toCLM
    (O.splitWhiskerLeft_apply M e (tensor_leftWhiskerable e' e'') h' η₁ _)).trans
      ((SectorObj.tensorMap_apply _ _ _ _).trans
        (congrArg (fun t => (SectorObj.space (O.whiskerLeftObj Y H e) _).symm (tensorVector
            ((O.leftFusion Y.defect (castSector e)).iso
              ((O.leftFusion Y.defect (castSector e)).product.tmul ξ₁ η₁)) t))
          (O.splitWhiskerLeft_apply M e' e'' h₂₃ η₂ η₃)))

/-- Operators out of a tensor product of a whisker of tensor products with a whisker are determined
on the products of their generating vectors. -/
theorem ext_whiskerLeft_tensor (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S T : (SectorObj.tensor (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
      (tensor_leftWhiskerable e e')) (O.whiskerLeftObj Y'' H'' e'')).sector.sector.space →L[ℂ] E}
    (h : ∀ (ξ₁ : (O.middle Y.tgt).boundedVectors
        (O.vacuumFunctor.obj Y).sector.sector.firstBimodule)
      (ξ₂ : (O.middle Y'.tgt).boundedVectors (O.vacuumFunctor.obj Y').sector.sector.firstBimodule)
      (ξ₁₂ : (O.middle (Y.tgt.tensor Y'.tgt)).boundedVectors
        (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule) η₁ η₂
      (ξ₃ : (O.middle Y''.tgt).boundedVectors
        (O.vacuumFunctor.obj Y'').sector.sector.firstBimodule) η₃,
      (∀ v, O.vacuumTensorSpace Y Y' (ξ₁₂.1 v) =
        map ξ₁.1 ξ₂.1 (M.iso Y.tgt Y'.tgt v)) →
      S ((SectorObj.space (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e e')) (O.whiskerLeftObj Y'' H'' e'')).symm (tensorVector
          ((O.leftFusion (DefectObj.tensor Y Y').defect
              (castSector (tensor_leftWhiskerable e e'))).iso
            ((O.leftFusion (DefectObj.tensor Y Y').defect
              (castSector (tensor_leftWhiskerable e e'))).product.tmul ξ₁₂
              ((castSectorSpace e e').symm (tensorVector η₁ η₂))))
          ((O.leftFusion Y''.defect (castSector e'')).iso
            ((O.leftFusion Y''.defect (castSector e'')).product.tmul ξ₃ η₃)))) =
        T ((SectorObj.space (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
            (tensor_leftWhiskerable e e')) (O.whiskerLeftObj Y'' H'' e'')).symm (tensorVector
          ((O.leftFusion (DefectObj.tensor Y Y').defect
              (castSector (tensor_leftWhiskerable e e'))).iso
            ((O.leftFusion (DefectObj.tensor Y Y').defect
              (castSector (tensor_leftWhiskerable e e'))).product.tmul ξ₁₂
              ((castSectorSpace e e').symm (tensorVector η₁ η₂))))
          ((O.leftFusion Y''.defect (castSector e'')).iso
            ((O.leftFusion Y''.defect (castSector e'')).product.tmul ξ₃ η₃))))) : S = T := by
  let A := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
    (tensor_leftWhiskerable e e')
  let B := O.whiskerLeftObj Y'' H'' e''
  let u := SectorObj.space A B
  refine SectorObj.operator_ext_left u fun z => ?_
  refine ext_horizontalFusion_tensor (V := castSectorSpace e e') (O.isTensor_vacuumTensorSpace Y Y')
    (M.isTensorSplit Y.tgt Y'.tgt)
    (O.leftFusion (DefectObj.tensor Y Y').defect (castSector (tensor_leftWhiskerable e e')))
    fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ hξ => ?_
  let c := O.leftFusion Y''.defect (castSector e'')
  obtain ⟨t, rfl⟩ := c.iso.surjective z
  let ι : c.product.toBimodule.space →L[ℂ] (SectorObj.tensor A B).sector.sector.space :=
    u.symm.toLinearIsometry.toContinuousLinearMap ∘L
      tensorCLM ((O.leftFusion (DefectObj.tensor Y Y').defect
        (castSector (tensor_leftWhiskerable e e'))).iso
          ((O.leftFusion (DefectObj.tensor Y Y').defect
            (castSector (tensor_leftWhiskerable e e'))).product.tmul ξ₁₂
            ((castSectorSpace e e').symm (tensorVector η₁ η₂)))) ∘L
        c.iso.toLinearIsometry.toContinuousLinearMap
  exact DFunLike.congr_fun (c.product.ext_tmul (A := S ∘L ι) (B := T ∘L ι)
    fun ξ₃ η₃ => h ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ hξ) t

/-- The operators of the law agree. -/
theorem toCLM_splitWhiskerLeft_reassociation (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    (w : (DefectObj.reassociation Y Y' Y'').tgt ≫
        eqToHom (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src) :
    (O.splitWhiskerLeft M (tensor_leftWhiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 _) ≫
          SectorObj.reassociation _ _ _).toCLM =
      (O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
          (SectorObj.reassociation H H' H'') w ≫
        O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')).toCLM := by
  let k := O.splitWhiskerLeft M (H := SectorObj.tensor H H') (Y := DefectObj.tensor Y Y')
    (tensor_leftWhiskerable e e') e''
  have := O.isIso_splitWhiskerLeft M (H := SectorObj.tensor H H') (Y := DefectObj.tensor Y Y')
    (tensor_leftWhiskerable e e') e''
  let R := O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
      (SectorObj.reassociation H H' H'') w ≫
    O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'') ≫
      SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')
  let L := SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 (O.whiskerLeftObj Y'' H'' e'')) ≫
    SectorObj.reassociation _ _ _
  have hk : ∀ x, (inv k).toCLM (k.toCLM x) = x := fun x =>
    congrArg (fun q : O.whiskerLeftObj (DefectObj.tensor (DefectObj.tensor Y Y') Y'')
      (SectorObj.tensor (SectorObj.tensor H H') H'')
      (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ⟶ _ => q.toCLM x)
        (IsIso.hom_inv_id k)
  have key : L.toCLM = R.toCLM ∘L (inv k).toCLM := by
    refine O.ext_whiskerLeft_tensor M e e' e'' fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ h₁₂ => ?_
    obtain ⟨ξ, h⟩ := exists_tensor_boundedVector
      (X₁ := (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule)
      (X₂ := (O.vacuumFunctor.obj Y'').sector.sector.firstBimodule)
      (X := (O.vacuumFunctor.obj
        (DefectObj.tensor (DefectObj.tensor Y Y') Y'')).sector.sector.firstBimodule)
      (U := O.vacuumTensorSpace (DefectObj.tensor Y Y') Y'')
      (((Y.tgt.tensor Y'.tgt).tensorProduct Y''.tgt).bijective gluingInterval)
      (M.isTensorSplit (Y.tgt.tensor Y'.tgt) Y''.tgt)
      (fun z x hz v => ((O.isTensor_vacuumTensorSpace (DefectObj.tensor Y Y') Y'').2.1 _ _ _ v).1 _
        (((Y.tgt.tensor Y'.tgt).tensorProduct Y''.tgt).map_left toGluingBlack z x hz))
      (fun z y hz v => ((O.isTensor_vacuumTensorSpace (DefectObj.tensor Y Y') Y'').2.1 _ _ _ v).2 _
        (((Y.tgt.tensor Y'.tgt).tensorProduct Y''.tgt).map_right toGluingBlack z y hz)) ξ₁₂ ξ₃
    have hx := O.splitWhiskerLeft_apply M (tensor_leftWhiskerable e e') e'' h
      ((castSectorSpace e e').symm (tensorVector η₁ η₂)) η₃
    exact ((congrArg L.toCLM hx).symm.trans
      ((O.splitWhiskerLeft_reassociation_left M e e' e'' h₁₂ h η₁ η₂ η₃).trans
        (O.splitWhiskerLeft_reassociation_right M e e' e'' w h₁₂ h η₁ η₂ η₃).symm)).trans
      ((congrArg R.toCLM (hk _)).symm.trans
        (congrArg (fun v => R.toCLM ((inv k).toCLM v)) hx))
  exact ContinuousLinearMap.ext fun x =>
    (DFunLike.congr_fun key (k.toCLM x)).trans (congrArg R.toCLM (hk x))

/-- The upper defects of the law agree. -/
theorem upper_splitWhiskerLeft_reassociation (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    (w : (DefectObj.reassociation Y Y' Y'').tgt ≫
        eqToHom (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src) :
    upperFunctor.map (O.splitWhiskerLeft M (tensor_leftWhiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _) =
      upperFunctor.map (O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
          (SectorObj.reassociation H H' H'') w ≫
        O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')) := by
  have hr := SectorObj.upper_reassociation H H' H''
  have w' : (DefectObj.reassociation Y Y' Y'').tgt ≫
      eqToHom (tensor_composable (Y := upperFunctor.obj H)
        (Y' := DefectObj.tensor (upperFunctor.obj H') (upperFunctor.obj H'')) e
        (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_composable
        (Y := DefectObj.tensor (upperFunctor.obj H) (upperFunctor.obj H'))
        (Y' := upperFunctor.obj H'') (tensor_leftWhiskerable e e') e'') ≫
          (DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj H')
            (upperFunctor.obj H'')).src := by
    rw [← hr]; exact w
  have hW : upperFunctor.map (O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
      (SectorObj.reassociation H H' H'') w) = O.compMap
        (Y := DefectObj.tensor (DefectObj.tensor (upperFunctor.obj H) (upperFunctor.obj H'))
          (upperFunctor.obj H''))
        (Y' := DefectObj.tensor (upperFunctor.obj H)
          (DefectObj.tensor (upperFunctor.obj H') (upperFunctor.obj H'')))
        _ _ (DefectObj.reassociation Y Y' Y'')
        (DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj H')
          (upperFunctor.obj H'')) w' := by
    refine (O.upper_whiskerLeftMap _ _ _ _ w).trans ?_
    simp only [hr]
    rfl
  exact ((map_comp₃_eq upperFunctor (O.upper_splitWhiskerLeft M (tensor_leftWhiskerable e e') e'')
    ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
      (O.upper_splitWhiskerLeft M e e') (upperFunctor.map_id _)))
    (SectorObj.upper_reassociation _ _ _)).trans
    (O.splitTensor_reassociation (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H')
      (Y'' := upperFunctor.obj H'')
      e e' e'' w')).trans
    (map_comp₃_eq upperFunctor hW (O.upper_splitWhiskerLeft M e (tensor_leftWhiskerable e' e''))
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id _) (O.upper_splitWhiskerLeft M e' e'')))).symm

/-- The lower defects of the law agree. -/
theorem lower_splitWhiskerLeft_reassociation (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    (w : (DefectObj.reassociation Y Y' Y'').tgt ≫
        eqToHom (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src) :
    lowerFunctor.map (O.splitWhiskerLeft M (tensor_leftWhiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _) =
      lowerFunctor.map (O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
          (SectorObj.reassociation H H' H'') w ≫
        O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'')) := by
  have hr := SectorObj.lower_reassociation H H' H''
  have w' : (DefectObj.reassociation Y Y' Y'').tgt ≫
      eqToHom (tensor_composable (Y := lowerFunctor.obj H)
        (Y' := DefectObj.tensor (lowerFunctor.obj H') (lowerFunctor.obj H'')) e
        (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_composable
        (Y := DefectObj.tensor (lowerFunctor.obj H) (lowerFunctor.obj H'))
        (Y' := lowerFunctor.obj H'') (tensor_leftWhiskerable e e') e'') ≫
          (DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj H')
            (lowerFunctor.obj H'')).src := by
    rw [← hr]; exact w
  have hW : lowerFunctor.map (O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
      (SectorObj.reassociation H H' H'') w) = O.compMap
        (Y := DefectObj.tensor (DefectObj.tensor (lowerFunctor.obj H) (lowerFunctor.obj H'))
          (lowerFunctor.obj H''))
        (Y' := DefectObj.tensor (lowerFunctor.obj H)
          (DefectObj.tensor (lowerFunctor.obj H') (lowerFunctor.obj H'')))
        _ _ (DefectObj.reassociation Y Y' Y'')
        (DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj H')
          (lowerFunctor.obj H'')) w' := by
    refine (O.lower_whiskerLeftMap _ _ _ _ w).trans ?_
    simp only [hr]
    rfl
  exact ((map_comp₃_eq lowerFunctor (O.lower_splitWhiskerLeft M (tensor_leftWhiskerable e e') e'')
    ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
      (O.lower_splitWhiskerLeft M e e') (lowerFunctor.map_id _)))
    (SectorObj.lower_reassociation _ _ _)).trans
    (O.splitTensor_reassociation (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H')
      (Y'' := lowerFunctor.obj H'')
      e e' e'' w')).trans
    (map_comp₃_eq lowerFunctor hW (O.lower_splitWhiskerLeft M e (tensor_leftWhiskerable e' e''))
      ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id _) (O.lower_splitWhiskerLeft M e' e'')))).symm

/-- **The comparison commutes with moving brackets.** -/
theorem splitWhiskerLeft_reassociation (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e'' : Y''.tgt = H''.src)
    (w : (DefectObj.reassociation Y Y' Y'').tgt ≫
        eqToHom (tensor_leftWhiskerable e (tensor_leftWhiskerable e' e'')) =
      eqToHom (tensor_leftWhiskerable (tensor_leftWhiskerable e e') e'') ≫
        (SectorObj.reassociation H H' H'').src) :
    O.splitWhiskerLeft M (tensor_leftWhiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerLeft M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _ =
      O.whiskerLeftMap _ _ (DefectObj.reassociation Y Y' Y'')
          (SectorObj.reassociation H H' H'') w ≫
        O.splitWhiskerLeft M e (tensor_leftWhiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerLeft M e' e'') :=
  SectorObj.hom_ext (O.upper_splitWhiskerLeft_reassociation M e e' e'' w)
    (O.lower_splitWhiskerLeft_reassociation M e e' e'' w)
    (O.toCLM_splitWhiskerLeft_reassociation M e e' e'' w)

end Operations

end FieldTheoryResults.ConformalNets
