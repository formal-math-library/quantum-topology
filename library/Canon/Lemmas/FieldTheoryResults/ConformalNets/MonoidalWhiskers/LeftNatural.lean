/-
Naturality of the comparison of left whiskers with tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.OverIsomorphisms

/-!
# The comparison of left whiskers is natural

The left whisker of a tensor product of two morphisms of composable pairs is, through the
comparisons, the tensor product of the two left whiskers: the interchange of horizontal fusion and
tensor product commutes with maps over a tensor product of isomorphisms of the middle nets.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerLeft_natural`: the statement.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The black net of a morphism seen from equal nets. -/
theorem tgt_castSectorHom {H H' : SectorObj} {P P' : FiniteNet} (e : P = H.src) (e' : P' = H'.src)
    (φ : P ⟶ P') (f : H ⟶ H') (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src) :
    SectorHom.tgt (castSectorHom e e' φ f w) = f.tgt :=
  congrArg DefectHom.tgt (upper_castSectorHom e e' φ f w)

/-- A morphism commutes with the casts along reflexivity. -/
theorem comp_eqToHom_self {P Q : FiniteNet} (φ : P ⟶ Q) :
    φ ≫ eqToHom (rfl : Q = Q) = eqToHom (rfl : P = P) ≫ φ := by
  simp

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)
  {H H' H₂ H₂' : SectorObj} {Y Y' Y₂ Y₂' : DefectObj}

/-- The value of a left whisker over the isomorphism of middle nets of its defect. -/
theorem isConnesFusionMap_whiskerLeftMap (e : Y.tgt = H.src) (e₂ : Y₂.tgt = H₂.src) (g : Y ⟶ Y₂)
    (f : H ⟶ H₂) (w : g.tgt ≫ eqToHom e₂ = eqToHom e ≫ f.src) :
    IsConnesFusionMap (M := Y.defect.net.alg BiInterval.standard.leftPart)
      (M' := Y₂.defect.net.alg BiInterval.standard.leftPart)
      (P := (castSrc (Y := lowerFunctor.obj H) e).net.alg BiInterval.standard.rightPart)
      (P' := (castSrc (Y := lowerFunctor.obj H₂) e₂).net.alg BiInterval.standard.rightPart)
      ((DefectHom.tgt g).hom gluingInterval)
      (O.leftFusion Y.defect (castSector e)).product (O.leftFusion Y.defect (castSector e)).iso
      (O.leftFusion Y₂.defect (castSector e₂)).product (O.leftFusion Y₂.defect (castSector e₂)).iso
      (O.vacuumFunctor.map g).toCLM (castSectorHom e e₂ g.tgt f w).toCLM
      (O.whiskerLeftMap e e₂ g f w).toCLM := by
  have h := O.isLeftWhiskerValue_whiskerLeftMap e e₂ g f w
  exact (congrArg (fun σ : NetIso Y.tgt.net Y₂.tgt.net => IsConnesFusionMap
    (M := Y.defect.net.alg BiInterval.standard.leftPart)
    (M' := Y₂.defect.net.alg BiInterval.standard.leftPart)
    (P := (castSrc (Y := lowerFunctor.obj H) e).net.alg BiInterval.standard.rightPart)
    (P' := (castSrc (Y := lowerFunctor.obj H₂) e₂).net.alg BiInterval.standard.rightPart)
    (σ.hom gluingInterval)
    (O.leftFusion Y.defect (castSector e)).product (O.leftFusion Y.defect (castSector e)).iso
    (O.leftFusion Y₂.defect (castSector e₂)).product (O.leftFusion Y₂.defect (castSector e₂)).iso
    (O.vacuumFunctor.map g).toCLM (castSectorHom e e₂ g.tgt f w).toCLM _)
    (src_castSectorHom e e₂ g.tgt f w)).mp h

/-- Maps of vacuum sectors of tensor products are tensor products of the maps. -/
theorem isTensorOperator_vacuumFunctor_map (g : Y ⟶ Y₂) (g' : Y' ⟶ Y₂') :
    IsTensorOperator (O.vacuumTensorSpace Y Y') (O.vacuumTensorSpace Y₂ Y₂')
      (O.vacuumFunctor.map g).toCLM (O.vacuumFunctor.map g').toCLM
      (O.vacuumFunctor.map (DefectObj.tensorMap g g')).toCLM :=
  O.isTensorOperator_vacuumFunctor_castHom (Y := Y) (Y' := Y') rfl rfl (Y₂ := Y₂) (Y₂' := Y₂')
    rfl rfl g.src g'.src (DefectObj.tensorMap g g').src g g' (comp_eqToHom_self g.src)
    (comp_eqToHom_self g'.src) (comp_eqToHom_self (DefectObj.tensorMap g g').src)

/-- The operators of the comparisons commute with those of left whiskers and their tensor
product. -/
theorem toCLM_splitWhiskerLeft_natural (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e₂ : Y₂.tgt = H₂.src) (e₂' : Y₂'.tgt = H₂'.src) (g : Y ⟶ Y₂) (f : H ⟶ H₂) (g' : Y' ⟶ Y₂')
    (f' : H' ⟶ H₂') (w : g.tgt ≫ eqToHom e₂ = eqToHom e ≫ f.src)
    (w' : g'.tgt ≫ eqToHom e₂' = eqToHom e' ≫ f'.src)
    (w'' : (DefectObj.tensorMap g g').tgt ≫ eqToHom (tensor_leftWhiskerable e₂ e₂') =
      eqToHom (tensor_leftWhiskerable e e') ≫ (SectorObj.tensorMap f f').src) :
    (O.splitWhiskerLeft M e₂ e₂').toCLM ∘L
        (O.whiskerLeftMap _ _ (DefectObj.tensorMap g g') (SectorObj.tensorMap f f') w'').toCLM =
      (SectorObj.tensorMap (O.whiskerLeftMap e e₂ g f w)
          (O.whiskerLeftMap e' e₂' g' f' w')).toCLM ∘L (O.splitWhiskerLeft M e e').toCLM :=
  interchange_natural_over (e := (Y.tgt.tensorProduct Y'.tgt).iso gluingInterval)
    (X₁ := (O.vacuumFunctor.obj Y).sector.sector.firstBimodule)
    (X₂ := (O.vacuumFunctor.obj Y').sector.sector.firstBimodule)
    (X := (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule)
    (X₁' := (O.vacuumFunctor.obj Y₂).sector.sector.firstBimodule)
    (X₂' := (O.vacuumFunctor.obj Y₂').sector.sector.firstBimodule)
    (X' := (O.vacuumFunctor.obj (DefectObj.tensor Y₂ Y₂')).sector.sector.firstBimodule)
    (U := O.vacuumTensorSpace Y Y') (U' := O.vacuumTensorSpace Y₂ Y₂')
    (f₁ := (O.vacuumFunctor.map g).toCLM) (f₂ := (O.vacuumFunctor.map g').toCLM)
    (f := (O.vacuumFunctor.map (DefectObj.tensorMap g g')).toCLM)
    (σ₁ := (DefectHom.tgt g).hom gluingInterval) (σ₂ := (DefectHom.tgt g').hom gluingInterval)
    (σ := (DefectHom.tgt (DefectObj.tensorMap g g')).hom gluingInterval)
    ((Y.tgt.tensorProduct Y'.tgt).bijective gluingInterval)
    (M.isTensorSplit Y.tgt Y'.tgt)
    (fun h₁ h₂ h v => M.natural g.tgt g'.tgt h₁ h₂ h v)
    (fun z x hz v => ((O.isTensor_vacuumTensorSpace Y Y').2.1 _ _ _ v).1 _
      ((Y.tgt.tensorProduct Y'.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => ((O.isTensor_vacuumTensorSpace Y Y').2.1 _ _ _ v).2 _
      ((Y.tgt.tensorProduct Y'.tgt).map_right toGluingBlack z y hz))
    (O.isTensorOperator_vacuumFunctor_map g g')
    (isTensorOperator_castSectorHom e e' e₂ e₂' g.tgt g'.tgt
      (DefectHom.tgt (DefectObj.tensorMap g g')) f f' w w' w'')
    (O.isConnesFusionMap_whiskerLeftMap e e₂ g f w)
    (O.isConnesFusionMap_whiskerLeftMap e' e₂' g' f' w')
    (O.isConnesFusionMap_whiskerLeftMap _ _ (DefectObj.tensorMap g g') (SectorObj.tensorMap f f')
      w'')
    (SectorObj.exists_tensorMap (O.whiskerLeftMap e e₂ g f w)
      (O.whiskerLeftMap e' e₂' g' f' w')).choose_spec.2.2
    (O.isLeftWhiskerSplit_splitWhiskerLeft M e e')
    (O.isLeftWhiskerSplit_splitWhiskerLeft M e₂ e₂')

/-- **The comparison is natural.** -/
theorem splitWhiskerLeft_natural (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (e₂ : Y₂.tgt = H₂.src) (e₂' : Y₂'.tgt = H₂'.src) (g : Y ⟶ Y₂) (f : H ⟶ H₂) (g' : Y' ⟶ Y₂')
    (f' : H' ⟶ H₂') (w : g.tgt ≫ eqToHom e₂ = eqToHom e ≫ f.src)
    (w' : g'.tgt ≫ eqToHom e₂' = eqToHom e' ≫ f'.src)
    (w'' : (DefectObj.tensorMap g g').tgt ≫ eqToHom (tensor_leftWhiskerable e₂ e₂') =
      eqToHom (tensor_leftWhiskerable e e') ≫ (SectorObj.tensorMap f f').src) :
    O.splitWhiskerLeft M e e' ≫
        SectorObj.tensorMap (O.whiskerLeftMap e e₂ g f w) (O.whiskerLeftMap e' e₂' g' f' w') =
      O.whiskerLeftMap _ _ (DefectObj.tensorMap g g') (SectorObj.tensorMap f f') w'' ≫
        O.splitWhiskerLeft M e₂ e₂' := by
  have hu := SectorObj.upper_tensorMap f f'
  have hl := SectorObj.lower_tensorMap f f'
  refine SectorObj.hom_ext ?_ ?_
    (O.toCLM_splitWhiskerLeft_natural M e e' e₂ e₂' g f g' f' w w' w'').symm
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.upper_tensorMap,
      O.upper_splitWhiskerLeft M, O.upper_splitWhiskerLeft M, O.upper_whiskerLeftMap,
      O.upper_whiskerLeftMap, O.upper_whiskerLeftMap]
    simp only [hu]
    exact O.splitTensor_natural (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' e₂ e₂'
      g (upperFunctor.map f) g' (upperFunctor.map f') w w' (by rw [← hu]; exact w'')
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.lower_tensorMap,
      O.lower_splitWhiskerLeft M, O.lower_splitWhiskerLeft M, O.lower_whiskerLeftMap,
      O.lower_whiskerLeftMap, O.lower_whiskerLeftMap]
    simp only [hl]
    exact O.splitTensor_natural (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' e₂ e₂'
      g (lowerFunctor.map f) g' (lowerFunctor.map f') w w' (by rw [← hl]; exact w'')

end Operations

end FieldTheoryResults.ConformalNets
