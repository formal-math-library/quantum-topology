/-
The comparison of whiskers with tensor products respects exchanging the factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightNatural

/-!
# The comparison of whiskers and the exchange

The whisker of the two exchanges exchanges the factors of a fused product of tensor products: the
canonical unitary over the exchange of the middle algebras exchanges the factors of the standard
forms, and the map of vacuum sectors exchanges the vectors of vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_apply`: the value of a whisker on a fused
  product.
* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerRight_exchange`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)
  {H H' H₂ : SectorObj} {Y Y' Y₂ : DefectObj} {P P' : FiniteNet}

/-- A whisker carries a fused product to the fused product of the images, over the canonical
unitary of the middle isomorphism. -/
theorem whiskerRightMap_apply (e : H.tgt = Y.src) (e₂ : H₂.tgt = Y₂.src) (f : H ⟶ H₂)
    (g : Y ⟶ Y₂) (w : f.tgt ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    {W : (O.middle H.tgt).space ≃ₗᵢ[ℂ] (O.middle H₂.tgt).space}
    (hW : IsCanonicalUnitary (O.middle H.tgt) (O.middle H₂.tgt)
      ((SectorHom.tgt f).hom gluingInterval) W)
    (ξ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule)
    (ξ' : (O.middle H₂.tgt).boundedVectors H₂.sector.sector.firstBimodule)
    (h : ∀ v, ξ'.1 (W v) = f.toCLM (ξ.1 v))
    (η : (O.vacuumFunctor.obj (castObj e)).sector.sector.space) :
    (O.whiskerRightMap e e₂ f g w).toCLM ((O.rightFusion H.sector (castSrc e)).iso
        ((O.rightFusion H.sector (castSrc e)).product.tmul ξ η)) =
      (O.rightFusion H₂.sector (castSrc e₂)).iso
        ((O.rightFusion H₂.sector (castSrc e₂)).product.tmul ξ'
          ((O.vacuumFunctor.map (castHom e e₂ f.tgt g w)).toCLM η)) := by
  obtain ⟨W', hT⟩ := O.isConnesFusionMap_whiskerRightMap e e₂ f g w
  obtain rfl := hW.unique ((SectorHom.tgt f).bijective _) hT.isCanonicalUnitary
  exact (O.rightFusion H₂.sector (castSrc e₂)).iso.symm.injective
    ((hT.map_tmul ξ ξ' η h).trans
      ((O.rightFusion H₂.sector (castSrc e₂)).iso.symm_apply_apply _).symm)

/-- The comparison of vacuum sectors seen from equal nets respects the exchange. -/
theorem castVacuumComparison_exchange (e : P = Y.src) (e' : P' = Y'.src)
    (χ : P.tensor P' ⟶ P'.tensor P)
    (w : χ ≫ eqToHom (congrArg₂ FiniteNet.tensor e' e :
        P'.tensor P = (DefectObj.tensor Y' Y).src) =
      eqToHom (congrArg₂ FiniteNet.tensor e e' : P.tensor P' = (DefectObj.tensor Y Y').src) ≫
        (DefectObj.exchange Y Y').src) :
    O.castVacuumComparison e e' ≫ O.vacuumFunctor.map
        (castHom (Y := DefectObj.tensor Y Y') (Y' := DefectObj.tensor Y' Y)
          (congrArg₂ FiniteNet.tensor e e') (congrArg₂ FiniteNet.tensor e' e) χ
          (DefectObj.exchange Y Y') w) =
      SectorObj.exchange (O.vacuumFunctor.obj (castObj e)) (O.vacuumFunctor.obj (castObj e')) ≫
        O.castVacuumComparison e' e := by
  subst e e'
  obtain rfl : χ = (DefectObj.exchange Y Y').src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  exact O.vacuumComparison_exchange Y Y'

/-- **The comparison respects exchanging the factors.** -/
theorem toCLM_splitWhiskerRight_exchange (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (w : (SectorObj.exchange H H').tgt ≫ eqToHom (tensor_whiskerable e' e) =
      eqToHom (tensor_whiskerable e e') ≫ (DefectObj.exchange Y Y').src) :
    (SectorObj.exchange (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')).toCLM ∘L
        (O.splitWhiskerRight M e e').toCLM =
      (O.splitWhiskerRight M e' e).toCLM ∘L
        (O.whiskerRightMap _ _ (SectorObj.exchange H H') (DefectObj.exchange Y Y') w).toCLM := by
  refine ext_horizontalFusion_tensor (V := O.castVacuumSpace e e') (SectorObj.isTensor H H')
    (M.isTensorSplit H.tgt H'.tgt)
    (O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e')))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  have ht : SectorHom.tgt (SectorObj.exchange H H') = FiniteNet.exchange H.tgt H'.tgt :=
    congrArg DefectHom.tgt (SectorObj.upper_exchange H H')
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.middle (SectorObj.tensor H H').tgt)
    (O.middle (SectorObj.tensor H' H).tgt)
    ((SectorHom.tgt (SectorObj.exchange H H')).hom gluingInterval)
    ((SectorHom.tgt (SectorObj.exchange H H')).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (SectorObj.tensor H H').sector.sector.firstBimodule)
    (X' := (SectorObj.tensor H' H).sector.sector.firstBimodule)
    (f := (SectorObj.exchange H H').toCLM) ((SectorHom.tgt _).bijective gluingInterval)
    hW.right (SectorHom.comm_first (H := (SectorObj.tensor H H').sector)
      (H' := (SectorObj.tensor H' H).sector) (SectorObj.exchange H H') _ rfl) ξ
  have hξ₂ := map_exchanged (M.exchange ht hW) (SectorObj.exchange_apply (H := H) (K := H'))
    hξ hξ'
  have hη : (O.vacuumFunctor.map (castHom (tensor_whiskerable e e') (tensor_whiskerable e' e)
      (SectorHom.tgt (SectorObj.exchange H H')) (DefectObj.exchange Y Y') w)).toCLM
        ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)) =
      (O.castVacuumSpace e' e).symm (tensorVector η₂ η₁) := by
    rw [O.castVacuumSpace_symm, O.castVacuumSpace_symm]
    exact ((congrArg (fun k : SectorObj.tensor (O.vacuumFunctor.obj (castObj e))
      (O.vacuumFunctor.obj (castObj e')) ⟶ O.vacuumFunctor.obj (castTensorObj e' e) =>
        k.toCLM ((SectorObj.space _ _).symm (tensorVector η₁ η₂)))
      (O.castVacuumComparison_exchange e e' _ w))).trans
      (congrArg (O.castVacuumComparison e' e).toCLM (SectorObj.exchange_apply η₁ η₂))
  exact (congrArg (SectorObj.exchange (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')).toCLM
      (O.splitWhiskerRight_apply M e e' hξ η₁ η₂)).trans
    ((SectorObj.exchange_apply _ _).trans ((O.splitWhiskerRight_apply M e' e hξ₂ η₂ η₁).symm.trans
      (congrArg (O.splitWhiskerRight M e' e).toCLM ((O.whiskerRightMap_apply _ _ _ _ w hW ξ ξ' hξ'
        _).trans (congrArg (fun η => (O.rightFusion _ (castSrc (tensor_whiskerable e' e))).iso
          ((O.rightFusion _ (castSrc (tensor_whiskerable e' e))).product.tmul ξ' η)) hη)).symm)))

/-- **The comparison commutes with exchanging the factors.** -/
theorem splitWhiskerRight_exchange (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (w : (SectorObj.exchange H H').tgt ≫ eqToHom (tensor_whiskerable e' e) =
      eqToHom (tensor_whiskerable e e') ≫ (DefectObj.exchange Y Y').src) :
    O.splitWhiskerRight M e e' ≫ SectorObj.exchange _ _ =
      O.whiskerRightMap _ _ (SectorObj.exchange H H') (DefectObj.exchange Y Y') w ≫
        O.splitWhiskerRight M e' e := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_splitWhiskerRight_exchange M e e' w)
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.upper_exchange,
      O.upper_splitWhiskerRight M, O.upper_splitWhiskerRight M, O.upper_whiskerRightMap]
    simp only [SectorObj.upper_exchange]
    exact O.splitTensor_exchange e e' (by rw [← SectorObj.upper_exchange]; exact w)
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.lower_exchange,
      O.lower_splitWhiskerRight M, O.lower_splitWhiskerRight M, O.lower_whiskerRightMap]
    simp only [SectorObj.lower_exchange]
    exact O.splitTensor_exchange e e' (by rw [← SectorObj.lower_exchange]; exact w)

end Operations

end FieldTheoryResults.ConformalNets
