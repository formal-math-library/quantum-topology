/-
The comparison of left whiskers with tensor products respects exchanging the factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftNatural

/-!
# The comparison of left whiskers and the exchange

The left whisker of the two exchanges exchanges the factors of a fused product of tensor products:
the canonical unitary over the exchange of the middle algebras exchanges the factors of the
standard forms, and the two maps of sectors exchange vectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_apply`: the value of a left whisker on a fused
  product.
* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerLeft_exchange`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H H' H₂ : SectorObj} {Y Y' Y₂ : DefectObj}

/-- A left whisker carries a fused product to the fused product of the images, over the canonical
unitary of the middle isomorphism. -/
theorem whiskerLeftMap_apply (e : Y.tgt = H.src) (e₂ : Y₂.tgt = H₂.src) (g : Y ⟶ Y₂)
    (f : H ⟶ H₂) (w : g.tgt ≫ eqToHom e₂ = eqToHom e ≫ f.src)
    {W : (O.middle Y.tgt).space ≃ₗᵢ[ℂ] (O.middle Y₂.tgt).space}
    (hW : IsCanonicalUnitary (O.middle Y.tgt) (O.middle Y₂.tgt)
      ((DefectHom.tgt g).hom gluingInterval) W)
    (ξ : (O.middle Y.tgt).boundedVectors (O.vacuumFunctor.obj Y).sector.sector.firstBimodule)
    (ξ' : (O.middle Y₂.tgt).boundedVectors (O.vacuumFunctor.obj Y₂).sector.sector.firstBimodule)
    (h : ∀ v, ξ'.1 (W v) = (O.vacuumFunctor.map g).toCLM (ξ.1 v))
    (η : (castSectorObj e).sector.sector.space) :
    (O.whiskerLeftMap e e₂ g f w).toCLM ((O.leftFusion Y.defect (castSector e)).iso
        ((O.leftFusion Y.defect (castSector e)).product.tmul ξ η)) =
      (O.leftFusion Y₂.defect (castSector e₂)).iso
        ((O.leftFusion Y₂.defect (castSector e₂)).product.tmul ξ'
          ((castSectorHom e e₂ g.tgt f w).toCLM η)) := by
  obtain ⟨W', hT⟩ := O.isConnesFusionMap_whiskerLeftMap e e₂ g f w
  obtain rfl := hW.unique ((DefectHom.tgt g).bijective _) hT.isCanonicalUnitary
  exact (O.leftFusion Y₂.defect (castSector e₂)).iso.symm.injective
    ((hT.map_tmul ξ ξ' η h).trans
      ((O.leftFusion Y₂.defect (castSector e₂)).iso.symm_apply_apply _).symm)

/-- The map of vacuum sectors of an exchange exchanges the vectors. -/
theorem vacuumFunctor_exchange_apply (a : (O.vacuumFunctor.obj Y).sector.sector.space)
    (b : (O.vacuumFunctor.obj Y').sector.sector.space) :
    (O.vacuumFunctor.map (DefectObj.exchange Y Y')).toCLM
        ((O.vacuumTensorSpace Y Y').symm (tensorVector a b)) =
      (O.vacuumTensorSpace Y' Y).symm (tensorVector b a) := by
  rw [O.vacuumTensorSpace_symm, O.vacuumTensorSpace_symm]
  exact (congrArg (fun k : SectorObj.tensor (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Y') ⟶
      O.vacuumFunctor.obj (DefectObj.tensor Y' Y) =>
      k.toCLM ((SectorObj.space _ _).symm (tensorVector a b)))
    (O.vacuumComparison_exchange Y Y')).trans
    (congrArg (O.vacuumComparison Y' Y).toCLM (SectorObj.exchange_apply a b))

/-- The operators of the law agree. -/
theorem toCLM_splitWhiskerLeft_exchange (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (w : (DefectObj.exchange Y Y').tgt ≫ eqToHom (tensor_leftWhiskerable e' e) =
      eqToHom (tensor_leftWhiskerable e e') ≫ (SectorObj.exchange H H').src) :
    (SectorObj.exchange (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).toCLM ∘L
        (O.splitWhiskerLeft M e e').toCLM =
      (O.splitWhiskerLeft M e' e).toCLM ∘L
        (O.whiskerLeftMap _ _ (DefectObj.exchange Y Y') (SectorObj.exchange H H') w).toCLM := by
  refine ext_horizontalFusion_tensor (V := castSectorSpace e e')
    (O.isTensor_vacuumTensorSpace Y Y')
    (M.isTensorSplit Y.tgt Y'.tgt)
    (O.leftFusion (DefectObj.tensor Y Y').defect (castSector (tensor_leftWhiskerable e e')))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.middle (DefectObj.tensor Y Y').tgt)
    (O.middle (DefectObj.tensor Y' Y).tgt)
    ((DefectHom.tgt (DefectObj.exchange Y Y')).hom gluingInterval)
    ((DefectHom.tgt (DefectObj.exchange Y Y')).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule)
    (X' := (O.vacuumFunctor.obj (DefectObj.tensor Y' Y)).sector.sector.firstBimodule)
    (f := (O.vacuumFunctor.map (DefectObj.exchange Y Y')).toCLM)
    ((DefectHom.tgt _).bijective gluingInterval) hW.right
    (SectorHom.comm_first (H := (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector)
      (H' := (O.vacuumFunctor.obj (DefectObj.tensor Y' Y)).sector)
      (O.vacuumFunctor.map (DefectObj.exchange Y Y')) _ (O.tgt_vacuumFunctor_map _)) ξ
  have hξ₂ := map_exchanged
    (M.exchange (χ := DefectHom.tgt (DefectObj.exchange Y Y')) rfl hW)
    (O.vacuumFunctor_exchange_apply (Y := Y) (Y' := Y')) hξ hξ'
  have hη := castSectorHom_exchange_apply e e' (DefectHom.tgt (DefectObj.exchange Y Y')) w η₁ η₂
  exact (congrArg (SectorObj.exchange (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).toCLM
      (O.splitWhiskerLeft_apply M e e' hξ η₁ η₂)).trans
    ((SectorObj.exchange_apply _ _).trans ((O.splitWhiskerLeft_apply M e' e hξ₂ η₂ η₁).symm.trans
      (congrArg (O.splitWhiskerLeft M e' e).toCLM ((O.whiskerLeftMap_apply _ _ _ _ w hW ξ ξ' hξ'
        _).trans (congrArg (fun η => (O.leftFusion (DefectObj.tensor Y' Y).defect
            (castSector (tensor_leftWhiskerable e' e))).iso
          ((O.leftFusion (DefectObj.tensor Y' Y).defect
            (castSector (tensor_leftWhiskerable e' e))).product.tmul ξ' η)) hη)).symm)))

/-- **The comparison commutes with exchanging the factors.** -/
theorem splitWhiskerLeft_exchange (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (w : (DefectObj.exchange Y Y').tgt ≫ eqToHom (tensor_leftWhiskerable e' e) =
      eqToHom (tensor_leftWhiskerable e e') ≫ (SectorObj.exchange H H').src) :
    O.splitWhiskerLeft M e e' ≫ SectorObj.exchange _ _ =
      O.whiskerLeftMap _ _ (DefectObj.exchange Y Y') (SectorObj.exchange H H') w ≫
        O.splitWhiskerLeft M e' e := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_splitWhiskerLeft_exchange M e e' w)
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.upper_exchange,
      O.upper_splitWhiskerLeft M, O.upper_splitWhiskerLeft M, O.upper_whiskerLeftMap]
    simp only [SectorObj.upper_exchange]
    exact O.splitTensor_exchange (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e'
      (by rw [← SectorObj.upper_exchange]; exact w)
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.lower_exchange,
      O.lower_splitWhiskerLeft M, O.lower_splitWhiskerLeft M, O.lower_whiskerLeftMap]
    simp only [SectorObj.lower_exchange]
    exact O.splitTensor_exchange (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e'
      (by rw [← SectorObj.lower_exchange]; exact w)

end Operations

end FieldTheoryResults.ConformalNets
