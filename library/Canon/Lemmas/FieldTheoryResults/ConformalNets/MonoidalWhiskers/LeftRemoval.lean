/-
The comparison of left whiskers with tensor products respects removing the units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison

/-!
# The comparison of left whiskers and the unit

The left whisker of the two removals of units removes the line from a fused product of tensor
products with units: the canonical unitary over the removal of scalars removes the unit vector of
the middle standard form, the map of vacuum sectors that of the vacuum sector of the unit, and the
removal of the sectors the line.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerLeft_removal`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H : SectorObj} {Y : DefectObj}

/-- A pair composed with the units is composable. -/
theorem removal_leftWhiskerable (e : Y.tgt = H.src) :
    (DefectObj.tensor Y DefectObj.unit).tgt = (SectorObj.tensor H SectorObj.unit).src :=
  tensor_leftWhiskerable (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl

/-- The comparison of the vacuum sector of the unit with the unit has an inverse. -/
theorem vacuumUnit_surjective : Function.Surjective O.vacuumUnit.toCLM := fun η => by
  have := O.isIso_vacuumUnit
  exact ⟨(inv O.vacuumUnit).toCLM η,
    congrArg (fun q : O.vacuumFunctor.obj DefectObj.unit ⟶ O.vacuumFunctor.obj DefectObj.unit =>
      q.toCLM η) (IsIso.inv_hom_id O.vacuumUnit)⟩

/-- The map of vacuum sectors of a removal removes the unit vector. -/
theorem vacuumFunctor_removal_apply (a : (O.vacuumFunctor.obj Y).sector.sector.space)
    (z : SectorObj.unit.sector.sector.space) :
    (O.vacuumFunctor.map (DefectObj.removal Y)).toCLM
        ((O.vacuumTensorSpace Y DefectObj.unit).symm (tensorVector a (O.vacuumUnit.toCLM z))) =
      SectorObj.unitSpace z • a := by
  have h := (congrArg (fun k : SectorObj.tensor (O.vacuumFunctor.obj Y) SectorObj.unit ⟶
      O.vacuumFunctor.obj Y => k.toCLM ((SectorObj.space _ _).symm (tensorVector a z)))
    (O.vacuumComparison_removal Y)).trans (SectorObj.removal_apply a z)
  have ht := SectorObj.tensorMap_apply (𝟙 (O.vacuumFunctor.obj Y)) O.vacuumUnit a z
  rw [O.vacuumTensorSpace_symm Y DefectObj.unit]
  exact (congrArg (fun v => (O.vacuumFunctor.map (DefectObj.removal Y)).toCLM
    ((O.vacuumComparison Y DefectObj.unit).toCLM v)) ht).symm.trans h

/-- The operators of the law agree. -/
theorem toCLM_splitWhiskerLeft_removal (e : Y.tgt = H.src)
    (w : (DefectObj.removal Y).tgt ≫ eqToHom e =
      eqToHom (removal_leftWhiskerable e) ≫ (SectorObj.removal H).src) :
    (O.splitWhiskerLeft M (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl ≫
        SectorObj.tensorMap (𝟙 (O.whiskerLeftObj Y H e)) (O.whiskerLeftUnit M) ≫
          SectorObj.removal _).toCLM =
      (O.whiskerLeftMap _ e (DefectObj.removal Y) (SectorObj.removal H) w).toCLM := by
  refine ext_horizontalFusion_tensor
    (V := castSectorSpace (H' := SectorObj.unit) (P' := FiniteNet.trivial) e rfl)
    (O.isTensor_vacuumTensorSpace Y DefectObj.unit)
    (M.isTensorSplit Y.tgt FiniteNet.trivial)
    (O.leftFusion (DefectObj.tensor Y DefectObj.unit).defect
      (castSector (removal_leftWhiskerable e)))
    fun ξ₁ ξ₂ ξ η₁ z hξ => ?_
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.middle (DefectObj.tensor Y DefectObj.unit).tgt) (O.middle Y.tgt)
    ((DefectHom.tgt (DefectObj.removal Y)).hom gluingInterval)
    ((DefectHom.tgt (DefectObj.removal Y)).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (O.vacuumFunctor.obj (DefectObj.tensor Y DefectObj.unit)).sector.sector.firstBimodule)
    (X' := (O.vacuumFunctor.obj Y).sector.sector.firstBimodule)
    (f := (O.vacuumFunctor.map (DefectObj.removal Y)).toCLM)
    ((DefectHom.tgt _).bijective gluingInterval) hW.right
    (SectorHom.comm_first (H := (O.vacuumFunctor.obj (DefectObj.tensor Y DefectObj.unit)).sector)
      (H' := (O.vacuumFunctor.obj Y).sector) (O.vacuumFunctor.map (DefectObj.removal Y)) _
      (O.tgt_vacuumFunctor_map _)) ξ
  choose φ hφ using O.vacuumUnit_surjective
  have hs : ξ' = SectorObj.unitSpace (φ (ξ₂.1 M.unit)) • ξ₁ := Subtype.ext (map_removed
    (M.removal (χ := DefectHom.tgt (DefectObj.removal Y)) rfl hW)
    (φ := fun y => SectorObj.unitSpace (φ y))
    (fun x y => (congrArg (fun y' => (O.vacuumFunctor.map (DefectObj.removal Y)).toCLM
      ((O.vacuumTensorSpace Y DefectObj.unit).symm (tensorVector x y'))) (hφ y)).symm.trans
        (O.vacuumFunctor_removal_apply x (φ y))) hξ hξ')
  refine Eq.trans ?_ (((O.whiskerLeftMap_apply (removal_leftWhiskerable e) e _ _ w hW ξ ξ' hξ'
    _).trans (congrArg (O.leftFusion Y.defect (castSector e)).iso
      ((congrArg₂ (O.leftFusion Y.defect (castSector e)).product.tmul hs
        (castSectorHom_removal_apply e _ w η₁ z)).trans
        ((RelativeTensorProduct.smul_tmul _ _ _ _).trans
          ((congrArg (_ • ·) (RelativeTensorProduct.tmul_smul _ _ _ _)).trans
            (smul_smul _ _ _)))))).symm)
  refine (congrArg (SectorObj.removal (O.whiskerLeftObj Y H e)).toCLM ((congrArg
    (SectorObj.tensorMap (𝟙 (O.whiskerLeftObj Y H e)) (O.whiskerLeftUnit M)).toCLM
      (O.splitWhiskerLeft_apply M
        (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl hξ η₁ _)).trans
        (SectorObj.tensorMap_apply _ _ _ _))).trans ?_
  refine (SectorObj.removal_apply _ _).trans (Eq.trans ?_ (map_smul _ _ _).symm)
  refine congrArg (· • _)
    ((congrArg SectorObj.unitSpace (O.whiskerLeftUnit_apply M ξ₂ _ z (hφ _).symm)).trans ?_)
  refine (map_smul SectorObj.unitSpace _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact mul_one _

/-- **The comparison commutes with removing the units.** -/
theorem splitWhiskerLeft_removal (e : Y.tgt = H.src)
    (w : (DefectObj.removal Y).tgt ≫ eqToHom e =
      eqToHom (removal_leftWhiskerable e) ≫ (SectorObj.removal H).src) :
    O.splitWhiskerLeft M (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl ≫
        SectorObj.tensorMap (𝟙 (O.whiskerLeftObj Y H e)) (O.whiskerLeftUnit M) ≫
          SectorObj.removal _ =
      O.whiskerLeftMap _ e (DefectObj.removal Y) (SectorObj.removal H) w := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_splitWhiskerLeft_removal M e w)
  · have hr := SectorObj.upper_removal H
    refine (map_comp₃_eq upperFunctor
      (O.upper_splitWhiskerLeft M (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl)
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id _) (O.upper_whiskerLeftUnit M))) (SectorObj.upper_removal _)).trans
      (Eq.trans ?_ (O.upper_whiskerLeftMap _ e _ _ w).symm)
    simp only [hr]
    exact O.splitTensor_removal (Y := upperFunctor.obj H) e (by rw [← hr]; exact w)
  · have hr := SectorObj.lower_removal H
    refine (map_comp₃_eq lowerFunctor
      (O.lower_splitWhiskerLeft M (Y' := DefectObj.unit) (H' := SectorObj.unit) e rfl)
      ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id _) (O.lower_whiskerLeftUnit M))) (SectorObj.lower_removal _)).trans
      (Eq.trans ?_ (O.lower_whiskerLeftMap _ e _ _ w).symm)
    simp only [hr]
    exact O.splitTensor_removal (Y := lowerFunctor.obj H) e (by rw [← hr]; exact w)

end Operations

end FieldTheoryResults.ConformalNets
