/-
Naturality of the comparison of whiskers with tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.OverIsomorphisms

/-!
# The comparison of whiskers is natural

The whisker of a tensor product of two morphisms of composable pairs is, through the comparisons,
the tensor product of the two whiskers: the interchange of horizontal fusion and tensor product
commutes with maps over a tensor product of isomorphisms of the middle nets.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerRight_natural`: the statement.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)
  {H H' H₂ H₂' : SectorObj} {Y Y' Y₂ Y₂' : DefectObj}

/-- The value of a whisker over the isomorphism of middle nets of its sector. -/
theorem isConnesFusionMap_whiskerRightMap (e : H.tgt = Y.src) (e₂ : H₂.tgt = Y₂.src) (f : H ⟶ H₂)
    (g : Y ⟶ Y₂) (w : f.tgt ≫ eqToHom e₂ = eqToHom e ≫ g.src) :
    IsConnesFusionMap (M := H.upper.net.alg BiInterval.standard.leftPart)
      (M' := H₂.upper.net.alg BiInterval.standard.leftPart)
      (P := (castSrc e).net.alg BiInterval.standard.rightPart)
      (P' := (castSrc e₂).net.alg BiInterval.standard.rightPart)
      ((SectorHom.tgt f).hom gluingInterval)
      (O.rightFusion H.sector (castSrc e)).product (O.rightFusion H.sector (castSrc e)).iso
      (O.rightFusion H₂.sector (castSrc e₂)).product (O.rightFusion H₂.sector (castSrc e₂)).iso
      f.toCLM (O.vacuumFunctor.map (castHom e e₂ f.tgt g w)).toCLM
      (O.whiskerRightMap e e₂ f g w).toCLM := by
  have h := O.isRightWhiskerValue_whiskerRightMap e e₂ f g w
  exact (congrArg (fun σ : NetIso H.tgt.net H₂.tgt.net => IsConnesFusionMap
    (M := H.upper.net.alg BiInterval.standard.leftPart)
    (M' := H₂.upper.net.alg BiInterval.standard.leftPart)
    (P := (castSrc e).net.alg BiInterval.standard.rightPart)
    (P' := (castSrc e₂).net.alg BiInterval.standard.rightPart) (σ.hom gluingInterval)
    (O.rightFusion H.sector (castSrc e)).product (O.rightFusion H.sector (castSrc e)).iso
    (O.rightFusion H₂.sector (castSrc e₂)).product (O.rightFusion H₂.sector (castSrc e₂)).iso
    f.toCLM (O.vacuumFunctor.map (castHom e e₂ f.tgt g w)).toCLM _)
    (O.src_vacuumFunctor_castHom e e₂ f.tgt g w)).mp h

/-- The operators of the comparisons commute with those of whiskers and their tensor product. -/
theorem toCLM_splitWhiskerRight_natural (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e₂ : H₂.tgt = Y₂.src) (e₂' : H₂'.tgt = Y₂'.src) (f : H ⟶ H₂) (g : Y ⟶ Y₂) (f' : H' ⟶ H₂')
    (g' : Y' ⟶ Y₂') (w : f.tgt ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : (SectorObj.tensorMap f f').tgt ≫ eqToHom (tensor_whiskerable e₂ e₂') =
      eqToHom (tensor_whiskerable e e') ≫ (DefectObj.tensorMap g g').src) :
    (O.splitWhiskerRight M e₂ e₂').toCLM ∘L
        (O.whiskerRightMap _ _ (SectorObj.tensorMap f f') (DefectObj.tensorMap g g') w'').toCLM =
      (SectorObj.tensorMap (O.whiskerRightMap e e₂ f g w)
          (O.whiskerRightMap e' e₂' f' g' w')).toCLM ∘L (O.splitWhiskerRight M e e').toCLM := by
  have ht : SectorHom.tgt (SectorObj.tensorMap f f') = FiniteNet.tensorMap f.tgt f'.tgt :=
    (congrArg DefectHom.tgt (SectorObj.upper_tensorMap f f')).trans rfl
  exact interchange_natural_over (e := (H.tgt.tensorProduct H'.tgt).iso gluingInterval)
    (X₁ := H.sector.sector.firstBimodule) (X₂ := H'.sector.sector.firstBimodule)
    (X := (SectorObj.tensor H H').sector.sector.firstBimodule)
    (X₁' := H₂.sector.sector.firstBimodule) (X₂' := H₂'.sector.sector.firstBimodule)
    (X' := (SectorObj.tensor H₂ H₂').sector.sector.firstBimodule)
    (U := SectorObj.space H H') (U' := SectorObj.space H₂ H₂')
    (f₁ := f.toCLM) (f₂ := f'.toCLM) (f := (SectorObj.tensorMap f f').toCLM)
    (σ₁ := (SectorHom.tgt f).hom gluingInterval) (σ₂ := (SectorHom.tgt f').hom gluingInterval)
    (σ := (SectorHom.tgt (SectorObj.tensorMap f f')).hom gluingInterval)
    ((H.tgt.tensorProduct H'.tgt).bijective gluingInterval)
    (M.isTensorSplit H.tgt H'.tgt)
    (fun h₁ h₂ h v => M.natural f.tgt f'.tgt h₁ h₂ (ht ▸ h) v)
    (fun z x hz v => ((SectorObj.isTensor H H').2.1 _ _ _ v).1 _
      ((H.tgt.tensorProduct H'.tgt).map_left toGluingBlack z x hz))
    (fun z y hz v => ((SectorObj.isTensor H H').2.1 _ _ _ v).2 _
      ((H.tgt.tensorProduct H'.tgt).map_right toGluingBlack z y hz))
    (SectorObj.exists_tensorMap f f').choose_spec.2.2
    (O.isTensorOperator_vacuumFunctor_castHom e e' e₂ e₂' f.tgt f'.tgt
      (SectorHom.tgt (SectorObj.tensorMap f f')) g g' w w' w'')
    (O.isConnesFusionMap_whiskerRightMap e e₂ f g w)
    (O.isConnesFusionMap_whiskerRightMap e' e₂' f' g' w')
    (O.isConnesFusionMap_whiskerRightMap _ _ (SectorObj.tensorMap f f') (DefectObj.tensorMap g g')
      w'')
    (SectorObj.exists_tensorMap (O.whiskerRightMap e e₂ f g w)
      (O.whiskerRightMap e' e₂' f' g' w')).choose_spec.2.2
    (O.isRightWhiskerSplit_splitWhiskerRight M e e')
    (O.isRightWhiskerSplit_splitWhiskerRight M e₂ e₂')

/-- **The comparison is natural.** -/
theorem splitWhiskerRight_natural (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (e₂ : H₂.tgt = Y₂.src) (e₂' : H₂'.tgt = Y₂'.src) (f : H ⟶ H₂) (g : Y ⟶ Y₂) (f' : H' ⟶ H₂')
    (g' : Y' ⟶ Y₂') (w : f.tgt ≫ eqToHom e₂ = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e₂' = eqToHom e' ≫ g'.src)
    (w'' : (SectorObj.tensorMap f f').tgt ≫ eqToHom (tensor_whiskerable e₂ e₂') =
      eqToHom (tensor_whiskerable e e') ≫ (DefectObj.tensorMap g g').src) :
    O.splitWhiskerRight M e e' ≫
        SectorObj.tensorMap (O.whiskerRightMap e e₂ f g w) (O.whiskerRightMap e' e₂' f' g' w') =
      O.whiskerRightMap _ _ (SectorObj.tensorMap f f') (DefectObj.tensorMap g g') w'' ≫
        O.splitWhiskerRight M e₂ e₂' := by
  have hu := SectorObj.upper_tensorMap f f'
  have hl := SectorObj.lower_tensorMap f f'
  refine SectorObj.hom_ext ?_ ?_
    (O.toCLM_splitWhiskerRight_natural M e e' e₂ e₂' f g f' g' w w' w'').symm
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.upper_tensorMap,
      O.upper_splitWhiskerRight M, O.upper_splitWhiskerRight M, O.upper_whiskerRightMap,
      O.upper_whiskerRightMap, O.upper_whiskerRightMap]
    simp only [hu]
    exact O.splitTensor_natural e e' e₂ e₂' (upperFunctor.map f) g (upperFunctor.map f') g' w w'
      (by rw [← hu]; exact w'')
  · rw [Functor.map_comp, Functor.map_comp, SectorObj.lower_tensorMap,
      O.lower_splitWhiskerRight M, O.lower_splitWhiskerRight M, O.lower_whiskerRightMap,
      O.lower_whiskerRightMap, O.lower_whiskerRightMap]
    simp only [hl]
    exact O.splitTensor_natural e e' e₂ e₂' (lowerFunctor.map f) g (lowerFunctor.map f') g' w w'
      (by rw [← hl]; exact w'')

end Operations

end FieldTheoryResults.ConformalNets
