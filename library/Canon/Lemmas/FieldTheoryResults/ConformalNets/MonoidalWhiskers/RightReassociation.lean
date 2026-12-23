/-
The comparison of whiskers with tensor products respects moving brackets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightExchange

/-!
# The comparison of whiskers and the reassociation

The whisker of the two reassociations moves the brackets of a fused product of threefold tensor
products: the canonical unitary over the reassociation of the middle algebras moves the brackets of
the standard forms, and the map of vacuum sectors those of vectors of vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerRight_reassociation`: the statement.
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
  {H H' H'' : SectorObj} {Y Y' Y'' : DefectObj} {P P' P'' : FiniteNet}

/-- The comparison of vacuum sectors seen from equal nets respects moving brackets. -/
theorem castVacuumComparison_reassociation (e : P = Y.src) (e' : P' = Y'.src) (e'' : P'' = Y''.src)
    (χ : (P.tensor P').tensor P'' ⟶ P.tensor (P'.tensor P''))
    (w : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e (congrArg₂ FiniteNet.tensor e' e'') :
        P.tensor (P'.tensor P'') = (DefectObj.tensor Y (DefectObj.tensor Y' Y'')).src) =
      eqToHom (congrArg₂ FiniteNet.tensor (congrArg₂ FiniteNet.tensor e e') e'' :
        (P.tensor P').tensor P'' = (DefectObj.tensor (DefectObj.tensor Y Y') Y'').src) ≫
        (DefectObj.reassociation Y Y' Y'').src) :
    SectorObj.tensorMap (O.castVacuumComparison e e') (𝟙 (O.vacuumFunctor.obj (castObj e''))) ≫
        O.castVacuumComparison (Y := DefectObj.tensor Y Y') (congrArg₂ FiniteNet.tensor e e') e'' ≫
          O.vacuumFunctor.map (castHom _ _ χ (DefectObj.reassociation Y Y' Y'') w) =
      SectorObj.reassociation _ _ _ ≫
        SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj (castObj e)))
            (O.castVacuumComparison e' e'') ≫
          O.castVacuumComparison (Y' := DefectObj.tensor Y' Y'') e
            (congrArg₂ FiniteNet.tensor e' e'') := by
  subst e e' e''
  obtain rfl : χ = (DefectObj.reassociation Y Y' Y'').src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  exact O.vacuumComparison_reassociation Y Y' Y''

/-- The map of vacuum sectors of a reassociation moves the brackets of vectors. -/
theorem vacuumFunctor_castHom_reassociation_apply (e : P = Y.src) (e' : P' = Y'.src)
    (e'' : P'' = Y''.src) (χ : (P.tensor P').tensor P'' ⟶ P.tensor (P'.tensor P''))
    (w : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e (congrArg₂ FiniteNet.tensor e' e'') :
        P.tensor (P'.tensor P'') = (DefectObj.tensor Y (DefectObj.tensor Y' Y'')).src) =
      eqToHom (congrArg₂ FiniteNet.tensor (congrArg₂ FiniteNet.tensor e e') e'' :
        (P.tensor P').tensor P'' = (DefectObj.tensor (DefectObj.tensor Y Y') Y'').src) ≫
        (DefectObj.reassociation Y Y' Y'').src)
    (η₁ : (O.vacuumFunctor.obj (castObj e)).sector.sector.space)
    (η₂ : (O.vacuumFunctor.obj (castObj e')).sector.sector.space)
    (η₃ : (O.vacuumFunctor.obj (castObj e'')).sector.sector.space) :
    (O.vacuumFunctor.map (castHom _ _ χ (DefectObj.reassociation Y Y' Y'') w)).toCLM
        ((O.castVacuumSpace (Y := DefectObj.tensor Y Y') (congrArg₂ FiniteNet.tensor e e') e'').symm
          (tensorVector ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) η₃)) =
      (O.castVacuumSpace (Y' := DefectObj.tensor Y' Y'') e
          (congrArg₂ FiniteNet.tensor e' e'')).symm
        (tensorVector η₁ ((O.castVacuumSpace e' e'').symm (tensorVector η₂ η₃))) := by
  rw [O.castVacuumSpace_symm e e', O.castVacuumSpace_symm e' e'']
  have h := congrArg (fun k : SectorObj.tensor (SectorObj.tensor (O.vacuumFunctor.obj (castObj e))
      (O.vacuumFunctor.obj (castObj e'))) (O.vacuumFunctor.obj (castObj e'')) ⟶
        O.vacuumFunctor.obj (castTensorObj (Y' := DefectObj.tensor Y' Y'') e
          (congrArg₂ FiniteNet.tensor e' e'')) =>
      k.toCLM ((SectorObj.space _ _).symm (tensorVector
        ((SectorObj.space _ _).symm (tensorVector η₁ η₂)) η₃)))
    (O.castVacuumComparison_reassociation e e' e'' χ w)
  simp only [SectorObj.comp_apply, SectorObj.tensorMap_apply, SectorObj.reassociation_apply,
    SectorObj.id_apply] at h
  exact (congrArg _ (O.castVacuumSpace_symm (Y := DefectObj.tensor Y Y')
    (congrArg₂ FiniteNet.tensor e e') e'' _)).trans
      (h.trans (O.castVacuumSpace_symm (Y' := DefectObj.tensor Y' Y'') e
        (congrArg₂ FiniteNet.tensor e' e'') _).symm)

/-- The left side of the law on a fused product of threefold tensor products. -/
theorem splitWhiskerRight_reassociation_left (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    {ξ₁ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule}
    {ξ₂ : (O.middle H'.tgt).boundedVectors H'.sector.sector.firstBimodule}
    {ξ₃ : (O.middle H''.tgt).boundedVectors H''.sector.sector.firstBimodule}
    {ξ₁₂ : (O.middle (H.tgt.tensor H'.tgt)).boundedVectors
      (SectorObj.tensor H H').sector.sector.firstBimodule}
    {ξ : (O.middle ((H.tgt.tensor H'.tgt).tensor H''.tgt)).boundedVectors
      (SectorObj.tensor (SectorObj.tensor H H') H'').sector.sector.firstBimodule}
    (h₁₂ : ∀ v, SectorObj.space H H' (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso H.tgt H'.tgt v))
    (h : ∀ v, SectorObj.space (SectorObj.tensor H H') H'' (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (M.iso (H.tgt.tensor H'.tgt) H''.tgt v))
    (η₁ : (O.vacuumFunctor.obj (castObj e)).sector.sector.space)
    (η₂ : (O.vacuumFunctor.obj (castObj e')).sector.sector.space)
    (η₃ : (O.vacuumFunctor.obj (castObj e'')).sector.sector.space) :
    (SectorObj.reassociation (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')
        (O.whiskerRightObj H'' Y'' e'')).toCLM
      ((SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 (O.whiskerRightObj H'' Y'' e''))).toCLM
        ((O.splitWhiskerRight M (tensor_whiskerable e e') e'').toCLM
          ((O.rightFusion (SectorObj.tensor (SectorObj.tensor H H') H'').sector
            (castSrc (tensor_whiskerable (tensor_whiskerable e e') e''))).iso
          ((O.rightFusion (SectorObj.tensor (SectorObj.tensor H H') H'').sector
              (castSrc (tensor_whiskerable (tensor_whiskerable e e') e''))).product.tmul ξ
            ((O.castVacuumSpace (Y := DefectObj.tensor Y Y') (tensor_whiskerable e e') e'').symm
              (tensorVector ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) η₃)))))) =
      (SectorObj.space (O.whiskerRightObj H Y e)
          (SectorObj.tensor (O.whiskerRightObj H' Y' e') (O.whiskerRightObj H'' Y'' e''))).symm
        (tensorVector ((O.rightFusion H.sector (castSrc e)).iso
            ((O.rightFusion H.sector (castSrc e)).product.tmul ξ₁ η₁))
          ((SectorObj.space (O.whiskerRightObj H' Y' e') (O.whiskerRightObj H'' Y'' e'')).symm
            (tensorVector ((O.rightFusion H'.sector (castSrc e')).iso
                ((O.rightFusion H'.sector (castSrc e')).product.tmul ξ₂ η₂))
              ((O.rightFusion H''.sector (castSrc e'')).iso
                ((O.rightFusion H''.sector (castSrc e'')).product.tmul ξ₃ η₃))))) := by
  rw [O.splitWhiskerRight_apply M (tensor_whiskerable e e') e'' h
    ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) η₃]
  erw [SectorObj.tensorMap_apply, O.splitWhiskerRight_apply M e e' h₁₂ η₁ η₂]
  exact SectorObj.reassociation_apply _ _ _

/-- The right side of the law on a fused product of threefold tensor products. -/
theorem splitWhiskerRight_reassociation_right (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    (w : (SectorObj.reassociation H H' H'').tgt ≫
        eqToHom (tensor_whiskerable e (tensor_whiskerable e' e'')) =
      eqToHom (tensor_whiskerable (tensor_whiskerable e e') e'') ≫
        (DefectObj.reassociation Y Y' Y'').src)
    {ξ₁ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule}
    {ξ₂ : (O.middle H'.tgt).boundedVectors H'.sector.sector.firstBimodule}
    {ξ₃ : (O.middle H''.tgt).boundedVectors H''.sector.sector.firstBimodule}
    {ξ₁₂ : (O.middle (H.tgt.tensor H'.tgt)).boundedVectors
      (SectorObj.tensor H H').sector.sector.firstBimodule}
    {ξ : (O.middle ((H.tgt.tensor H'.tgt).tensor H''.tgt)).boundedVectors
      (SectorObj.tensor (SectorObj.tensor H H') H'').sector.sector.firstBimodule}
    (h₁₂ : ∀ v, SectorObj.space H H' (ξ₁₂.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso H.tgt H'.tgt v))
    (h : ∀ v, SectorObj.space (SectorObj.tensor H H') H'' (ξ.1 v) =
      map ξ₁₂.1 ξ₃.1 (M.iso (H.tgt.tensor H'.tgt) H''.tgt v))
    (η₁ : (O.vacuumFunctor.obj (castObj e)).sector.sector.space)
    (η₂ : (O.vacuumFunctor.obj (castObj e')).sector.sector.space)
    (η₃ : (O.vacuumFunctor.obj (castObj e'')).sector.sector.space) :
    (SectorObj.tensorMap (𝟙 (O.whiskerRightObj H Y e)) (O.splitWhiskerRight M e' e'')).toCLM
      ((O.splitWhiskerRight M e (tensor_whiskerable e' e'')).toCLM
        ((O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
          (DefectObj.reassociation Y Y' Y'') w).toCLM
          ((O.rightFusion (SectorObj.tensor (SectorObj.tensor H H') H'').sector
            (castSrc (tensor_whiskerable (tensor_whiskerable e e') e''))).iso
          ((O.rightFusion (SectorObj.tensor (SectorObj.tensor H H') H'').sector
              (castSrc (tensor_whiskerable (tensor_whiskerable e e') e''))).product.tmul ξ
            ((O.castVacuumSpace (Y := DefectObj.tensor Y Y') (tensor_whiskerable e e') e'').symm
              (tensorVector ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) η₃)))))) =
      (SectorObj.space (O.whiskerRightObj H Y e)
          (SectorObj.tensor (O.whiskerRightObj H' Y' e') (O.whiskerRightObj H'' Y'' e''))).symm
        (tensorVector ((O.rightFusion H.sector (castSrc e)).iso
            ((O.rightFusion H.sector (castSrc e)).product.tmul ξ₁ η₁))
          ((SectorObj.space (O.whiskerRightObj H' Y' e') (O.whiskerRightObj H'' Y'' e'')).symm
            (tensorVector ((O.rightFusion H'.sector (castSrc e')).iso
                ((O.rightFusion H'.sector (castSrc e')).product.tmul ξ₂ η₂))
              ((O.rightFusion H''.sector (castSrc e'')).iso
                ((O.rightFusion H''.sector (castSrc e'')).product.tmul ξ₃ η₃))))) := by
  obtain ⟨ξ₂₃, h₂₃⟩ := exists_tensor_boundedVector
    (X₁ := H'.sector.sector.firstBimodule) (X₂ := H''.sector.sector.firstBimodule)
    (X := (SectorObj.tensor H' H'').sector.sector.firstBimodule) (U := SectorObj.space H' H'')
    ((H'.tgt.tensorProduct H''.tgt).bijective gluingInterval)
    (M.isTensorSplit H'.tgt H''.tgt)
    (fun z x hz v => ((SectorObj.isTensor H' H'').2.1 _ _ _ v).1 _
      ((H'.tgt.tensorProduct H''.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => ((SectorObj.isTensor H' H'').2.1 _ _ _ v).2 _
      ((H'.tgt.tensorProduct H''.tgt).map_right toGluingBlack z y hz)) ξ₂ ξ₃
  have ht : SectorHom.tgt (SectorObj.reassociation H H' H'') =
      FiniteNet.reassociation H.tgt H'.tgt H''.tgt :=
    congrArg DefectHom.tgt (SectorObj.upper_reassociation H H' H'')
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.middle (SectorObj.tensor (SectorObj.tensor H H') H'').tgt)
    (O.middle (SectorObj.tensor H (SectorObj.tensor H' H'')).tgt)
    ((SectorHom.tgt (SectorObj.reassociation H H' H'')).hom gluingInterval)
    ((SectorHom.tgt (SectorObj.reassociation H H' H'')).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (SectorObj.tensor (SectorObj.tensor H H') H'').sector.sector.firstBimodule)
    (X' := (SectorObj.tensor H (SectorObj.tensor H' H'')).sector.sector.firstBimodule)
    (f := (SectorObj.reassociation H H' H'').toCLM) ((SectorHom.tgt _).bijective gluingInterval)
    hW.right (SectorHom.comm_first (H := (SectorObj.tensor (SectorObj.tensor H H') H'').sector)
      (H' := (SectorObj.tensor H (SectorObj.tensor H' H'')).sector)
      (SectorObj.reassociation H H' H'') _ rfl) ξ
  have h' := map_reassociated (M.reassociation ht hW)
    (SectorObj.reassociation_apply (H := H) (K := H') (L := H'')) h₁₂ h₂₃ h hξ'
  refine (congrArg (fun v => (SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')).toCLM
    ((O.splitWhiskerRight M e (tensor_whiskerable e' e'')).toCLM v))
      ((O.whiskerRightMap_apply _ _ _ _ w hW ξ ξ' hξ' _).trans
        (congrArg (fun η => (O.rightFusion (SectorObj.tensor H (SectorObj.tensor H' H'')).sector
          (castSrc (tensor_whiskerable e (tensor_whiskerable e' e'')))).iso
          ((O.rightFusion (SectorObj.tensor H (SectorObj.tensor H' H'')).sector
          (castSrc (tensor_whiskerable e (tensor_whiskerable e' e'')))).product.tmul ξ' η))
          (O.vacuumFunctor_castHom_reassociation_apply e e' e'' _ w η₁ η₂ η₃)))).trans ?_
  exact (congrArg (SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')).toCLM
    (O.splitWhiskerRight_apply M e (tensor_whiskerable e' e'') h' η₁ _)).trans
      ((SectorObj.tensorMap_apply _ _ _ _).trans
        (congrArg (fun t => (SectorObj.space (O.whiskerRightObj H Y e) _).symm (tensorVector
            ((O.rightFusion H.sector (castSrc e)).iso
              ((O.rightFusion H.sector (castSrc e)).product.tmul ξ₁ η₁)) t))
          (O.splitWhiskerRight_apply M e' e'' h₂₃ η₂ η₃)))

/-- Operators out of a tensor product of a whisker of tensor products with a whisker are determined
on the products of their generating vectors. -/
theorem ext_whiskerRight_tensor (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S T : (SectorObj.tensor (O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
      (tensor_whiskerable e e')) (O.whiskerRightObj H'' Y'' e'')).sector.sector.space →L[ℂ] E}
    (h : ∀ (ξ₁ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule)
      (ξ₂ : (O.middle H'.tgt).boundedVectors H'.sector.sector.firstBimodule)
      (ξ₁₂ : (O.middle (H.tgt.tensor H'.tgt)).boundedVectors
        (SectorObj.tensor H H').sector.sector.firstBimodule) η₁ η₂
      (ξ₃ : (O.middle H''.tgt).boundedVectors H''.sector.sector.firstBimodule) η₃,
      (∀ v, SectorObj.space H H' (ξ₁₂.1 v) =
        map ξ₁.1 ξ₂.1 (M.iso H.tgt H'.tgt v)) →
      S ((SectorObj.space (O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (tensor_whiskerable e e')) (O.whiskerRightObj H'' Y'' e'')).symm (tensorVector
          ((O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e'))).iso
            ((O.rightFusion (SectorObj.tensor H H').sector
              (castSrc (tensor_whiskerable e e'))).product.tmul ξ₁₂
              ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂))))
          ((O.rightFusion H''.sector (castSrc e'')).iso
            ((O.rightFusion H''.sector (castSrc e'')).product.tmul ξ₃ η₃)))) =
        T ((SectorObj.space (O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (tensor_whiskerable e e')) (O.whiskerRightObj H'' Y'' e'')).symm (tensorVector
          ((O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e'))).iso
            ((O.rightFusion (SectorObj.tensor H H').sector
              (castSrc (tensor_whiskerable e e'))).product.tmul ξ₁₂
              ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂))))
          ((O.rightFusion H''.sector (castSrc e'')).iso
            ((O.rightFusion H''.sector (castSrc e'')).product.tmul ξ₃ η₃))))) : S = T := by
  let A := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
    (tensor_whiskerable e e')
  let B := O.whiskerRightObj H'' Y'' e''
  let u := SectorObj.space A B
  refine SectorObj.operator_ext_left u fun z => ?_
  refine ext_horizontalFusion_tensor (V := O.castVacuumSpace e e') (SectorObj.isTensor H H')
    (M.isTensorSplit H.tgt H'.tgt)
    (O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e')))
    fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ hξ => ?_
  let c := O.rightFusion H''.sector (castSrc e'')
  obtain ⟨t, rfl⟩ := c.iso.surjective z
  let ι : c.product.toBimodule.space →L[ℂ] (SectorObj.tensor A B).sector.sector.space :=
    u.symm.toLinearIsometry.toContinuousLinearMap ∘L
      tensorCLM ((O.rightFusion (SectorObj.tensor H H').sector
        (castSrc (tensor_whiskerable e e'))).iso
          ((O.rightFusion (SectorObj.tensor H H').sector
            (castSrc (tensor_whiskerable e e'))).product.tmul ξ₁₂
            ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)))) ∘L
        c.iso.toLinearIsometry.toContinuousLinearMap
  exact DFunLike.congr_fun (c.product.ext_tmul (A := S ∘L ι) (B := T ∘L ι)
    fun ξ₃ η₃ => h ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ hξ) t

/-- The operators of the law agree. -/
theorem toCLM_splitWhiskerRight_reassociation (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    (w : (SectorObj.reassociation H H' H'').tgt ≫
        eqToHom (tensor_whiskerable e (tensor_whiskerable e' e'')) =
      eqToHom (tensor_whiskerable (tensor_whiskerable e e') e'') ≫
        (DefectObj.reassociation Y Y' Y'').src) :
    (O.splitWhiskerRight M (tensor_whiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 _) ≫
          SectorObj.reassociation _ _ _).toCLM =
      (O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
          (DefectObj.reassociation Y Y' Y'') w ≫
        O.splitWhiskerRight M e (tensor_whiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')).toCLM := by
  let k := O.splitWhiskerRight M (H := SectorObj.tensor H H') (Y := DefectObj.tensor Y Y')
    (tensor_whiskerable e e') e''
  have := O.isIso_splitWhiskerRight M (H := SectorObj.tensor H H') (Y := DefectObj.tensor Y Y')
    (tensor_whiskerable e e') e''
  let R := O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
      (DefectObj.reassociation Y Y' Y'') w ≫
    O.splitWhiskerRight M e (tensor_whiskerable e' e'') ≫
      SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')
  let L := SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 (O.whiskerRightObj H'' Y'' e'')) ≫
    SectorObj.reassociation _ _ _
  have hk : ∀ x, (inv k).toCLM (k.toCLM x) = x := fun x =>
    congrArg (fun q : O.whiskerRightObj (SectorObj.tensor (SectorObj.tensor H H') H'')
      (DefectObj.tensor (DefectObj.tensor Y Y') Y'')
      (tensor_whiskerable (tensor_whiskerable e e') e'') ⟶ _ => q.toCLM x) (IsIso.hom_inv_id k)
  have key : L.toCLM = R.toCLM ∘L (inv k).toCLM := by
    refine O.ext_whiskerRight_tensor M e e' e'' fun ξ₁ ξ₂ ξ₁₂ η₁ η₂ ξ₃ η₃ h₁₂ => ?_
    obtain ⟨ξ, h⟩ := exists_tensor_boundedVector
      (X₁ := (SectorObj.tensor H H').sector.sector.firstBimodule)
      (X₂ := H''.sector.sector.firstBimodule)
      (X := (SectorObj.tensor (SectorObj.tensor H H') H'').sector.sector.firstBimodule)
      (U := SectorObj.space (SectorObj.tensor H H') H'')
      (((H.tgt.tensor H'.tgt).tensorProduct H''.tgt).bijective gluingInterval)
      (M.isTensorSplit (H.tgt.tensor H'.tgt) H''.tgt)
      (fun z x hz v => ((SectorObj.isTensor (SectorObj.tensor H H') H'').2.1 _ _ _ v).1 _
        (((H.tgt.tensor H'.tgt).tensorProduct H''.tgt).map_left toGluingBlack z x hz))
      (fun z y hz v => ((SectorObj.isTensor (SectorObj.tensor H H') H'').2.1 _ _ _ v).2 _
        (((H.tgt.tensor H'.tgt).tensorProduct H''.tgt).map_right toGluingBlack z y hz)) ξ₁₂ ξ₃
    have hx := O.splitWhiskerRight_apply M (tensor_whiskerable e e') e'' h
      ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) η₃
    exact ((congrArg L.toCLM hx).symm.trans
      ((O.splitWhiskerRight_reassociation_left M e e' e'' h₁₂ h η₁ η₂ η₃).trans
        (O.splitWhiskerRight_reassociation_right M e e' e'' w h₁₂ h η₁ η₂ η₃).symm)).trans
      ((congrArg R.toCLM (hk _)).symm.trans
        (congrArg (fun v => R.toCLM ((inv k).toCLM v)) hx))
  exact ContinuousLinearMap.ext fun x =>
    (DFunLike.congr_fun key (k.toCLM x)).trans (congrArg R.toCLM (hk x))

/-- The upper defects of the law agree. -/
theorem upper_splitWhiskerRight_reassociation (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    (w : (SectorObj.reassociation H H' H'').tgt ≫
        eqToHom (tensor_whiskerable e (tensor_whiskerable e' e'')) =
      eqToHom (tensor_whiskerable (tensor_whiskerable e e') e'') ≫
        (DefectObj.reassociation Y Y' Y'').src) :
    upperFunctor.map (O.splitWhiskerRight M (tensor_whiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _) =
      upperFunctor.map (O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
          (DefectObj.reassociation Y Y' Y'') w ≫
        O.splitWhiskerRight M e (tensor_whiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')) := by
  have hr := SectorObj.upper_reassociation H H' H''
  have w' : (DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj H')
        (upperFunctor.obj H'')).tgt ≫
      eqToHom (tensor_composable (X := upperFunctor.obj H)
        (X' := DefectObj.tensor (upperFunctor.obj H') (upperFunctor.obj H'')) e
        (tensor_whiskerable e' e'')) =
      eqToHom (tensor_composable
        (X := DefectObj.tensor (upperFunctor.obj H) (upperFunctor.obj H'))
        (X' := upperFunctor.obj H'') (tensor_whiskerable e e') e'') ≫
          (DefectObj.reassociation Y Y' Y'').src := by
    rw [← hr]; exact w
  have hW : upperFunctor.map (O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
      (DefectObj.reassociation Y Y' Y'') w) = O.compMap
        (X := DefectObj.tensor (DefectObj.tensor (upperFunctor.obj H) (upperFunctor.obj H'))
          (upperFunctor.obj H''))
        (X' := DefectObj.tensor (upperFunctor.obj H)
          (DefectObj.tensor (upperFunctor.obj H') (upperFunctor.obj H'')))
        _ _ (DefectObj.reassociation (upperFunctor.obj H) (upperFunctor.obj H')
          (upperFunctor.obj H''))
        (DefectObj.reassociation Y Y' Y'') w' := by
    refine (O.upper_whiskerRightMap _ _ _ _ w).trans ?_
    simp only [hr]
    rfl
  exact ((map_comp₃_eq upperFunctor (O.upper_splitWhiskerRight M (tensor_whiskerable e e') e'')
    ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
      (O.upper_splitWhiskerRight M e e') (upperFunctor.map_id _)))
    (SectorObj.upper_reassociation _ _ _)).trans
    (O.splitTensor_reassociation (X := upperFunctor.obj H) (X' := upperFunctor.obj H')
      (X'' := upperFunctor.obj H'')
      e e' e'' w')).trans
    (map_comp₃_eq upperFunctor hW (O.upper_splitWhiskerRight M e (tensor_whiskerable e' e''))
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id _) (O.upper_splitWhiskerRight M e' e'')))).symm

/-- The lower defects of the law agree. -/
theorem lower_splitWhiskerRight_reassociation (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    (w : (SectorObj.reassociation H H' H'').tgt ≫
        eqToHom (tensor_whiskerable e (tensor_whiskerable e' e'')) =
      eqToHom (tensor_whiskerable (tensor_whiskerable e e') e'') ≫
        (DefectObj.reassociation Y Y' Y'').src) :
    lowerFunctor.map (O.splitWhiskerRight M (tensor_whiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _) =
      lowerFunctor.map (O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
          (DefectObj.reassociation Y Y' Y'') w ≫
        O.splitWhiskerRight M e (tensor_whiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'')) := by
  have hr := SectorObj.lower_reassociation H H' H''
  have w' : (DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj H')
        (lowerFunctor.obj H'')).tgt ≫
      eqToHom (tensor_composable (X := lowerFunctor.obj H)
        (X' := DefectObj.tensor (lowerFunctor.obj H') (lowerFunctor.obj H'')) e
        (tensor_whiskerable e' e'')) =
      eqToHom (tensor_composable
        (X := DefectObj.tensor (lowerFunctor.obj H) (lowerFunctor.obj H'))
        (X' := lowerFunctor.obj H'') (tensor_whiskerable e e') e'') ≫
          (DefectObj.reassociation Y Y' Y'').src := by
    rw [← hr]; exact w
  have hW : lowerFunctor.map (O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
      (DefectObj.reassociation Y Y' Y'') w) = O.compMap
        (X := DefectObj.tensor (DefectObj.tensor (lowerFunctor.obj H) (lowerFunctor.obj H'))
          (lowerFunctor.obj H''))
        (X' := DefectObj.tensor (lowerFunctor.obj H)
          (DefectObj.tensor (lowerFunctor.obj H') (lowerFunctor.obj H'')))
        _ _ (DefectObj.reassociation (lowerFunctor.obj H) (lowerFunctor.obj H')
          (lowerFunctor.obj H''))
        (DefectObj.reassociation Y Y' Y'') w' := by
    refine (O.lower_whiskerRightMap _ _ _ _ w).trans ?_
    simp only [hr]
    rfl
  exact ((map_comp₃_eq lowerFunctor (O.lower_splitWhiskerRight M (tensor_whiskerable e e') e'')
    ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
      (O.lower_splitWhiskerRight M e e') (lowerFunctor.map_id _)))
    (SectorObj.lower_reassociation _ _ _)).trans
    (O.splitTensor_reassociation (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H')
      (X'' := lowerFunctor.obj H'')
      e e' e'' w')).trans
    (map_comp₃_eq lowerFunctor hW (O.lower_splitWhiskerRight M e (tensor_whiskerable e' e''))
      ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id _) (O.lower_splitWhiskerRight M e' e'')))).symm

/-- **The comparison commutes with moving brackets.** -/
theorem splitWhiskerRight_reassociation (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e'' : H''.tgt = Y''.src)
    (w : (SectorObj.reassociation H H' H'').tgt ≫
        eqToHom (tensor_whiskerable e (tensor_whiskerable e' e'')) =
      eqToHom (tensor_whiskerable (tensor_whiskerable e e') e'') ≫
        (DefectObj.reassociation Y Y' Y'').src) :
    O.splitWhiskerRight M (tensor_whiskerable e e') e'' ≫
        SectorObj.tensorMap (O.splitWhiskerRight M e e') (𝟙 _) ≫ SectorObj.reassociation _ _ _ =
      O.whiskerRightMap _ _ (SectorObj.reassociation H H' H'')
          (DefectObj.reassociation Y Y' Y'') w ≫
        O.splitWhiskerRight M e (tensor_whiskerable e' e'') ≫
          SectorObj.tensorMap (𝟙 _) (O.splitWhiskerRight M e' e'') :=
  SectorObj.hom_ext (O.upper_splitWhiskerRight_reassociation M e e' e'' w)
    (O.lower_splitWhiskerRight_reassociation M e e' e'' w)
    (O.toCLM_splitWhiskerRight_reassociation M e e' e'' w)

end Operations

end FieldTheoryResults.ConformalNets
