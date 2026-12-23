/-
The left whisker of the units is the unit.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftNatural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightUnit

/-!
# The left whisker of the units

The left whisker of the unit defect with the unit sector is a horizontal fusion over scalars of two
lines, so it maps to the unit sector, over the comparisons of the composite of the unit with
itself, by the product of the coordinates of the two vectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftUnit`: the comparison.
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

/-- The left whisker of the units maps to the unit over the composite of the unit with itself. -/
theorem exists_whiskerLeftUnit :
    ∃ ν : O.whiskerLeftObj DefectObj.unit SectorObj.unit rfl ⟶ SectorObj.unit,
      upperFunctor.map ν = O.compUnit ∧ lowerFunctor.map ν = O.compUnit ∧ IsIso ν ∧
        ∀ (ξ : (O.middle FiniteNet.trivial).boundedVectors
            (O.vacuumFunctor.obj DefectObj.unit).sector.sector.firstBimodule)
          (t z : SectorObj.unit.sector.sector.space),
          ξ.1 M.unit = O.vacuumUnit.toCLM t →
          ν.toCLM ((O.leftFusion DefectObj.unit.defect
              (castSector (H := SectorObj.unit) (P := FiniteNet.trivial) rfl)).iso
            ((O.leftFusion DefectObj.unit.defect
              (castSector (H := SectorObj.unit) (P := FiniteNet.trivial) rfl)).product.tmul ξ z)) =
            (SectorObj.unitSpace t * SectorObj.unitSpace z) • SectorObj.unitSpace.symm 1 := by
  let c := O.leftFusion DefectObj.unit.defect
    (castSector (H := SectorObj.unit) (P := FiniteNet.trivial) rfl)
  let e : SectorObj.unit.sector.sector.space := SectorObj.unitSpace.symm 1
  obtain ⟨p, -, hp', hps, hp⟩ := O.exists_vacuumUnit.choose_spec.2.2.2
  have hη₀ : O.vacuumUnit.toCLM e = O.vacuumIso DefectObj.unit.defect p :=
    (hp e).trans ((congrArg (· • O.vacuumIso DefectObj.unit.defect p)
      (SectorObj.unitSpace.apply_symm_apply 1)).trans (one_smul ℂ _))
  obtain ⟨u, hu⟩ := exists_lineUnitary (N := (FiniteNet.trivial.net.alg gluingInterval).alg)
    ConformalNet.TensorUnit.isScalar_scalarAlgebra c.product M.norm_unit
    (x := O.vacuumUnit.toCLM e)
    ((congrArg norm hη₀).trans (((O.vacuumIso DefectObj.unit.defect).norm_map p).trans hp'))
    (fun η => by
      obtain ⟨w, rfl⟩ := (O.vacuumIso DefectObj.unit.defect).surjective η
      obtain ⟨r, rfl⟩ := hps w
      exact ⟨r, (map_smul _ r p).trans (congrArg (r • ·) hη₀.symm)⟩)
    (y := e) ((SectorObj.unitSpace.symm.norm_map 1).trans norm_one)
    (fun w => ⟨_, SectorObj.eq_smul_unitSpace w⟩)
  let U : (O.whiskerLeftObj DefectObj.unit SectorObj.unit rfl).sector.sector.space ≃ₗᵢ[ℂ]
      SectorObj.unit.sector.sector.space := (c.iso.symm.trans u).trans SectorObj.unitSpace.symm
  let T : (O.whiskerLeftObj DefectObj.unit SectorObj.unit rfl).sector.sector.space →L[ℂ]
      SectorObj.unit.sector.sector.space := U.toLinearIsometry.toContinuousLinearMap
  have hTv : ∀ ξ t z, ξ.1 M.unit = O.vacuumUnit.toCLM t → T (c.iso (c.product.tmul ξ z)) =
      (SectorObj.unitSpace t * SectorObj.unitSpace z) • e := fun ξ t z hξ => by
    refine (congrArg (fun t => SectorObj.unitSpace.symm (u t))
      (c.iso.symm_apply_apply _)).trans ((congrArg SectorObj.unitSpace.symm (Eq.trans
        (congrArg (fun η => u (c.product.tmul ξ η)) (SectorObj.eq_smul_unitSpace z))
        (hu ξ _ _ (hξ.trans ((congrArg O.vacuumUnit.toCLM
          (SectorObj.eq_smul_unitSpace t)).trans (map_smul O.vacuumUnit.toCLM _ _)))))).trans ?_)
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := O.whiskerLeftObj DefectObj.unit SectorObj.unit rfl) (K := SectorObj.unit)
    O.compUnit.iso O.compUnit.iso T
    (fun x => by
      obtain ⟨r, rfl⟩ := O.isScalar_compUnit x
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg T (apply_smul_one _ rfl v)).trans ((map_smul T r v).trans
        (apply_smul_one SectorObj.unit.sector.sector.toBimodule.left
          (map_smul_one (O.compUnit.iso.hom BiInterval.standard) r) (T v)).symm))
    (fun x => by
      obtain ⟨r, rfl⟩ := O.isScalar_compUnit x
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg T (unop_apply_smul_one _ rfl v)).trans ((map_smul T r v).trans
        (unop_apply_smul_one SectorObj.unit.sector.sector.toBimodule.right
          (map_smul_one (O.compUnit.iso.hom BiInterval.standard) r) (T v)).symm))
  have hb : Function.Bijective k.toCLM := by
    rw [hk]
    exact U.bijective
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext k₁ k₂ k₄, SectorObj.isIso_of_bijective k hb,
    fun ξ t z h => by rw [hk]; exact hTv ξ t z h⟩

/-- The comparison of the left whisker of the units with the unit. -/
def whiskerLeftUnit : O.whiskerLeftObj DefectObj.unit SectorObj.unit rfl ⟶ SectorObj.unit :=
  (O.exists_whiskerLeftUnit M).choose

/-- Its upper defect is the composite of the unit with itself compared with the unit. -/
theorem upper_whiskerLeftUnit : upperFunctor.map (O.whiskerLeftUnit M) = O.compUnit :=
  (O.exists_whiskerLeftUnit M).choose_spec.1

/-- Its lower defect is the composite of the unit with itself compared with the unit. -/
theorem lower_whiskerLeftUnit : lowerFunctor.map (O.whiskerLeftUnit M) = O.compUnit :=
  (O.exists_whiskerLeftUnit M).choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_whiskerLeftUnit : IsIso (O.whiskerLeftUnit M) :=
  (O.exists_whiskerLeftUnit M).choose_spec.2.2.1

/-- It multiplies the coordinates of the two vectors. -/
theorem whiskerLeftUnit_apply (ξ : (O.middle FiniteNet.trivial).boundedVectors
      (O.vacuumFunctor.obj DefectObj.unit).sector.sector.firstBimodule)
    (t z : SectorObj.unit.sector.sector.space) (h : ξ.1 M.unit = O.vacuumUnit.toCLM t) :
    (O.whiskerLeftUnit M).toCLM ((O.leftFusion DefectObj.unit.defect
        (castSector (H := SectorObj.unit) (P := FiniteNet.trivial) rfl)).iso
      ((O.leftFusion DefectObj.unit.defect
        (castSector (H := SectorObj.unit) (P := FiniteNet.trivial) rfl)).product.tmul ξ z)) =
      (SectorObj.unitSpace t * SectorObj.unitSpace z) • SectorObj.unitSpace.symm 1 :=
  (O.exists_whiskerLeftUnit M).choose_spec.2.2.2 ξ t z h

end Operations

end FieldTheoryResults.ConformalNets
