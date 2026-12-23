/-
Vertical composites of tensor products respect removing the units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplitValues

/-!
# Vertical composites of tensor products and the unit

The composite of the unit sector with itself is a line, which maps to the unit by the product of
the coordinates, and the composite of two removals of the unit removes this line from a composite
of tensor products with units.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.verticalUnit`: the comparison of units.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitVert_removal`: the compatibility.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {A B : FiniteNet} {D E G : Defect A B} {H : DefectSector D E}
  {K : DefectSector E G}

/-- The composite of the units maps to the unit over identities, by the product of the coordinates
with respect to a unit vector of the cone. -/
theorem exists_verticalUnit :
    ∃ ν : (O.vertical SectorObj.unit.sector SectorObj.unit.sector).toObj ⟶ SectorObj.unit,
      upperFunctor.map ν = 𝟙 DefectObj.unit ∧ lowerFunctor.map ν = 𝟙 DefectObj.unit ∧ IsIso ν ∧
        ∃ o ∈ (O.standard DefectObj.unit.defect).cone, ‖o‖ = 1 ∧
          (∀ v : (O.standard DefectObj.unit.defect).space, ∃ r : ℂ, v = r • o) ∧
          ∀ (ξ : (O.standard DefectObj.unit.defect).boundedVectors
              SectorObj.unit.sector.sector.toBimodule)
            (z : SectorObj.unit.sector.sector.space),
            ν.toCLM (O.fusedVector SectorObj.unit.sector SectorObj.unit.sector ξ z) =
              (SectorObj.unitSpace (ξ.1 o) * SectorObj.unitSpace z) •
                SectorObj.unitSpace.symm 1 := by
  have := DefectObj.unit.defect.separable BiInterval.standard
  have : Nontrivial (DefectObj.unit.defect.net.alg BiInterval.standard).space :=
    inferInstanceAs (Nontrivial ℂ)
  have hs : IsScalar (DefectObj.unit.defect.net.alg BiInterval.standard).alg :=
    ConformalNet.TensorUnit.isScalar_scalarAlgebra
  obtain ⟨o, ho, ho', hspan⟩ := exists_coneVector_of_isScalar hs (O.standard DefectObj.unit.defect)
  let c := (O.verticalFusion SectorObj.unit.sector SectorObj.unit.sector)
  let e : SectorObj.unit.sector.sector.space := SectorObj.unitSpace.symm 1
  have he : ‖e‖ = 1 := (SectorObj.unitSpace.symm.norm_map 1).trans norm_one
  obtain ⟨u, hu⟩ := exists_lineUnitary
    (N := (DefectObj.unit.defect.net.alg BiInterval.standard).alg) hs c.product ho' (x := e) he
    (fun w => ⟨_, SectorObj.eq_smul_unitSpace w⟩) (y := e) he
    (fun w => ⟨_, SectorObj.eq_smul_unitSpace w⟩)
  let U : (O.vertical SectorObj.unit.sector SectorObj.unit.sector).toObj.sector.sector.space ≃ₗᵢ[ℂ]
      SectorObj.unit.sector.sector.space :=
    (c.iso.symm.trans u).trans SectorObj.unitSpace.symm
  let T : (O.vertical SectorObj.unit.sector SectorObj.unit.sector).toObj.sector.sector.space →L[ℂ]
      SectorObj.unit.sector.sector.space :=
    U.toLinearIsometry.toContinuousLinearMap
  have hTv : ∀ ξ z, T (c.iso (c.product.tmul ξ z)) =
      (SectorObj.unitSpace (ξ.1 o) * SectorObj.unitSpace z) • e := fun ξ z => by
    refine (congrArg (fun t => SectorObj.unitSpace.symm (u t))
      (c.iso.symm_apply_apply _)).trans ((congrArg SectorObj.unitSpace.symm (Eq.trans
        (congrArg (fun η => u (c.product.tmul ξ η)) (SectorObj.eq_smul_unitSpace z))
        (hu ξ _ _ (SectorObj.eq_smul_unitSpace _)))).trans ?_)
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := (O.vertical SectorObj.unit.sector SectorObj.unit.sector).toObj) (K := SectorObj.unit)
    (DefectIsoOver.id _) (DefectIsoOver.id _) T
    (fun x => by
      obtain ⟨r, rfl⟩ := hs x
      exact ContinuousLinearMap.ext fun v => (congrArg T (apply_smul_one _ rfl v)).trans
        ((map_smul T r v).trans
          (apply_smul_one SectorObj.unit.sector.sector.toBimodule.left rfl (T v)).symm))
    (fun x => by
      obtain ⟨r, rfl⟩ := hs x
      exact ContinuousLinearMap.ext fun v => (congrArg T (unop_apply_smul_one _ rfl v)).trans
        ((map_smul T r v).trans
          (unop_apply_smul_one SectorObj.unit.sector.sector.toBimodule.right rfl (T v)).symm))
  have hb : Function.Bijective k.toCLM := by
    rw [hk]
    exact U.bijective
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext k₁ k₂ k₄, SectorObj.isIso_of_bijective k hb,
    o, ho, ho', hspan, fun ξ z => by rw [hk]; exact hTv ξ z⟩

/-- The comparison of the composite of the units with the unit. -/
def verticalUnit :
    (O.vertical SectorObj.unit.sector SectorObj.unit.sector).toObj ⟶ SectorObj.unit :=
  O.exists_verticalUnit.choose

/-- It lies over the identity of the upper defect. -/
theorem upper_verticalUnit : upperFunctor.map O.verticalUnit = 𝟙 DefectObj.unit :=
  O.exists_verticalUnit.choose_spec.1

/-- It lies over the identity of the lower defect. -/
theorem lower_verticalUnit : lowerFunctor.map O.verticalUnit = 𝟙 DefectObj.unit :=
  O.exists_verticalUnit.choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_verticalUnit : IsIso O.verticalUnit :=
  O.exists_verticalUnit.choose_spec.2.2.1

/-- The operators of the law agree. -/
theorem toCLM_verticalSplit_removal
    {k : (O.vertical (H.tensor SectorObj.unit.sector) (K.tensor SectorObj.unit.sector)).toObj ⟶
      (O.vertical H K).toObj}
    (hk : O.IsVerticalValue (SectorObj.removal H.toObj) (SectorObj.removal K.toObj) k.toCLM) :
    (O.verticalSplit H K SectorObj.unit.sector SectorObj.unit.sector ≫
        SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) O.verticalUnit ≫
          SectorObj.removal (O.vertical H K).toObj).toCLM = k.toCLM := by
  refine ext_verticalFusion_tensor (U₂ := SectorObj.space K.toObj SectorObj.unit)
    (SectorObj.isTensor H.toObj SectorObj.unit)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ DefectObj.unit)
    (O.verticalFusion (H.tensor SectorObj.unit.sector)
      (K.tensor SectorObj.unit.sector)) fun ξ₁ ξ₂ ξ η z hξ => ?_
  obtain ⟨o, ho, ho', hspan, hν⟩ := O.exists_verticalUnit.choose_spec.2.2.2
  let χ := DefectObj.removal ⟨A, B, E⟩
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.standard (DefectObj.tensor ⟨A, B, E⟩ DefectObj.unit).defect) (O.standard E)
    (χ.iso.hom BiInterval.standard) (χ.iso.bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (SectorObj.tensor H.toObj SectorObj.unit).sector.sector.toBimodule)
    (X' := H.sector.toBimodule) (f := (SectorObj.removal H.toObj).toCLM)
    (χ.iso.bijective BiInterval.standard) hW.right
    (comm_right_of_lower (δ := χ) (SectorObj.removal H.toObj) (SectorObj.lower_removal H.toObj)) ξ
  have hs : ξ' = SectorObj.unitSpace (ξ₂.1 o) • ξ₁ := Subtype.ext (map_removed
    ((O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ DefectObj.unit).canonicalUnitary_rightUnit
      ho ho' hspan (DefectObj.isRightUnitMap_removal _ BiInterval.standard) hW)
    (SectorObj.removal_apply (H := H.toObj)) hξ hξ')
  have h₁ : k.toCLM (O.fusedVector (H.tensor SectorObj.unit.sector)
      (K.tensor SectorObj.unit.sector) ξ
      ((SectorObj.space K.toObj SectorObj.unit).symm (tensorVector η z))) =
      O.fusedVector H K ξ'
        (SectorObj.unitSpace z • η) :=
    (O.verticalValue_apply_over hk (A := A.tensor FiniteNet.trivial)
      (B := B.tensor FiniteNet.trivial) (δ := χ)
      (SectorObj.upper_removal K.toObj) hW hξ' _).trans
      (congrArg (fun t => O.fusedVector H K ξ' t)
        (SectorObj.removal_apply (H := K.toObj) η z))
  refine Eq.trans ?_ (h₁.trans (congrArg (O.verticalFusion H K).iso
    ((congrArg
      (fun t => (O.verticalFusion H K).product.tmul t (SectorObj.unitSpace z • η)) hs).trans
      ((RelativeTensorProduct.smul_tmul _ _ _ _).trans
        ((congrArg (_ • ·) (RelativeTensorProduct.tmul_smul _ _ _ _)).trans
          (smul_smul _ _ _)))))).symm
  refine Eq.trans ?_ (map_smul (O.verticalFusion H K).iso _ _).symm
  refine (congrArg (SectorObj.removal (O.vertical H K).toObj).toCLM ((congrArg
    (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) O.verticalUnit).toCLM
      (O.verticalSplit_fusedVector (H := H) (K := K) (H' := SectorObj.unit.sector)
        (K' := SectorObj.unit.sector) hξ η z)).trans
          (SectorObj.tensorMap_apply _ _ _ _))).trans ?_
  refine (SectorObj.removal_apply _ _).trans ?_
  refine congrArg (· • _) ((congrArg SectorObj.unitSpace (hν ξ₂ z)).trans ?_)
  refine (map_smul SectorObj.unitSpace _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact mul_one _

/-- **The comparison commutes with removing the units.** -/
theorem verticalSplit_removal
    {k : (O.vertical (H.tensor SectorObj.unit.sector) (K.tensor SectorObj.unit.sector)).toObj ⟶
      (O.vertical H K).toObj}
    (hk : O.IsVerticalValue (SectorObj.removal H.toObj) (SectorObj.removal K.toObj) k.toCLM)
    (hu : upperFunctor.map k = upperFunctor.map (SectorObj.removal H.toObj))
    (hl : lowerFunctor.map k = lowerFunctor.map (SectorObj.removal K.toObj)) :
    O.verticalSplit H K SectorObj.unit.sector SectorObj.unit.sector ≫
        SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) O.verticalUnit ≫
          SectorObj.removal (O.vertical H K).toObj = k := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_verticalSplit_removal hk)
  · have h : upperFunctor.map (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) O.verticalUnit) =
        𝟙 (DefectObj.tensor ⟨A, B, D⟩ DefectObj.unit) :=
      (SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id (O.vertical H K).toObj) O.upper_verticalUnit).trans
          (DefectObj.tensorMap_id _ _))
    exact (map_comp₃_eq upperFunctor O.upper_verticalSplit h (SectorObj.upper_removal _)).trans
      (((Category.id_comp _).trans (Category.id_comp _)).trans
        (hu.trans (SectorObj.upper_removal _)).symm)
  · have h : lowerFunctor.map (SectorObj.tensorMap (𝟙 (O.vertical H K).toObj) O.verticalUnit) =
        𝟙 (DefectObj.tensor ⟨A, B, G⟩ DefectObj.unit) :=
      (SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id (O.vertical H K).toObj) O.lower_verticalUnit).trans
          (DefectObj.tensorMap_id _ _))
    exact (map_comp₃_eq lowerFunctor O.lower_verticalSplit h (SectorObj.lower_removal _)).trans
      (((Category.id_comp _).trans (Category.id_comp _)).trans
        (hl.trans (SectorObj.lower_removal _)).symm)

omit D E G H K in
/-- **The comparison commutes with removing the units.** -/
theorem splitVert_removal {H K : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (w : lowerFunctor.map (SectorObj.removal H) ≫ eqToHom e =
      eqToHom (tensor_vertComposable (H' := SectorObj.unit) (K' := SectorObj.unit) e rfl) ≫
        upperFunctor.map (SectorObj.removal K)) :
    O.splitVert (H' := SectorObj.unit) (K' := SectorObj.unit) e rfl ≫
        SectorObj.tensorMap (𝟙 (O.vertObj e)) O.verticalUnit ≫
          SectorObj.removal (O.vertObj e) =
      O.vertMap _ e (SectorObj.removal H) (SectorObj.removal K) w := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, G, K⟩ := K
  cases e
  have h := O.vertMap_spec (A := A.tensor FiniteNet.trivial) (B := B.tensor FiniteNet.trivial)
    (H := H.tensor SectorObj.unit.sector) (K := K.tensor SectorObj.unit.sector)
    (H' := H) (K' := K) (SectorObj.removal H.toObj) (SectorObj.removal K.toObj) w
  have h' := O.verticalSplit_removal h.2.2 h.1 h.2.1
  exact h'

end Operations

end FieldTheoryResults.ConformalNets
