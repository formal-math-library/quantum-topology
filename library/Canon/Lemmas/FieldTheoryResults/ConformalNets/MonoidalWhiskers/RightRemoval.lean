/-
The comparison of whiskers with tensor products respects removing the units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightExchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightUnit

/-!
# The comparison of whiskers and the unit

The whisker of the two removals of units removes the line from a fused product of tensor products
with units: the canonical unitary over the removal of scalars removes the unit vector of the
middle standard form, and the map of vacuum sectors that of the vacuum sector of the unit.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerRight_removal`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H : SectorObj} {Y : DefectObj} {P : FiniteNet}

/-- A pair composed with the units is composable. -/
theorem removal_whiskerable (e : H.tgt = Y.src) :
    (SectorObj.tensor H SectorObj.unit).tgt = (DefectObj.tensor Y DefectObj.unit).src :=
  tensor_whiskerable (H' := SectorObj.unit) (Y' := DefectObj.unit) e rfl

/-- The comparison of vacuum sectors seen from equal nets respects removing the unit. -/
theorem castVacuumComparison_removal (e : P = Y.src) (χ : P.tensor FiniteNet.trivial ⟶ P)
    (w : χ ≫ eqToHom e = eqToHom (congrArg₂ FiniteNet.tensor e rfl :
        P.tensor FiniteNet.trivial = (DefectObj.tensor Y DefectObj.unit).src) ≫
      (DefectObj.removal Y).src) :
    SectorObj.tensorMap (𝟙 (O.vacuumFunctor.obj (castObj e))) O.vacuumUnit ≫
        O.castVacuumComparison (Y' := DefectObj.unit) (P' := FiniteNet.trivial) e rfl ≫
          O.vacuumFunctor.map (castHom _ e χ (DefectObj.removal Y) w) =
      SectorObj.removal (O.vacuumFunctor.obj (castObj e)) := by
  subst e
  obtain rfl : χ = (DefectObj.removal Y).src :=
    (Category.comp_id χ).symm.trans (w.trans (Category.id_comp _))
  exact O.vacuumComparison_removal Y

/-- The map of vacuum sectors of a removal removes the unit vector. -/
theorem vacuumFunctor_castHom_removal_apply (e : P = Y.src) (χ : P.tensor FiniteNet.trivial ⟶ P)
    (w : χ ≫ eqToHom e = eqToHom (congrArg₂ FiniteNet.tensor e rfl :
        P.tensor FiniteNet.trivial = (DefectObj.tensor Y DefectObj.unit).src) ≫
      (DefectObj.removal Y).src)
    (η : (O.vacuumFunctor.obj (castObj e)).sector.sector.space)
    (z : SectorObj.unit.sector.sector.space) :
    (O.vacuumFunctor.map (castHom _ e χ (DefectObj.removal Y) w)).toCLM
        ((O.castVacuumSpace (Y' := DefectObj.unit) (P' := FiniteNet.trivial) e rfl).symm
          (tensorVector η (O.vacuumUnit.toCLM z))) = SectorObj.unitSpace z • η := by
  have h := (congrArg (fun k : SectorObj.tensor (O.vacuumFunctor.obj (castObj e)) SectorObj.unit ⟶
      O.vacuumFunctor.obj (castObj e) =>
      k.toCLM ((SectorObj.space _ _).symm (tensorVector η z)))
    (O.castVacuumComparison_removal e χ w)).trans (SectorObj.removal_apply η z)
  have ht := SectorObj.tensorMap_apply (𝟙 (O.vacuumFunctor.obj (castObj e))) O.vacuumUnit η z
  rw [O.castVacuumSpace_symm (Y' := DefectObj.unit) (P' := FiniteNet.trivial) e rfl]
  exact (congrArg (fun v => (O.vacuumFunctor.map (castHom _ e χ (DefectObj.removal Y) w)).toCLM
    ((O.castVacuumComparison (Y' := DefectObj.unit) (P' := FiniteNet.trivial) e rfl).toCLM v))
      ht).symm.trans h

/-- The operators of the law agree. -/
theorem toCLM_splitWhiskerRight_removal (e : H.tgt = Y.src)
    (w : (SectorObj.removal H).tgt ≫ eqToHom e =
      eqToHom (removal_whiskerable e) ≫ (DefectObj.removal Y).src) :
    (O.splitWhiskerRight M (H' := SectorObj.unit) (Y' := DefectObj.unit) e rfl ≫
        SectorObj.tensorMap (𝟙 (O.whiskerRightObj H Y e)) (O.whiskerRightUnit M) ≫
          SectorObj.removal _).toCLM =
      (O.whiskerRightMap _ e (SectorObj.removal H) (DefectObj.removal Y) w).toCLM := by
  refine ext_horizontalFusion_tensor
    (V := O.castVacuumSpace (Y' := DefectObj.unit) (P' := FiniteNet.trivial) e rfl)
    (SectorObj.isTensor H SectorObj.unit)
    (M.isTensorSplit H.tgt FiniteNet.trivial)
    (O.rightFusion (SectorObj.tensor H SectorObj.unit).sector (castSrc (removal_whiskerable e)))
    fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_
  have := O.isIso_vacuumUnit
  obtain ⟨z, rfl⟩ : ∃ z, O.vacuumUnit.toCLM z = η₂ := ⟨(inv O.vacuumUnit).toCLM η₂,
    congrArg (fun q : O.vacuumFunctor.obj DefectObj.unit ⟶ O.vacuumFunctor.obj DefectObj.unit =>
      q.toCLM η₂) (IsIso.inv_hom_id O.vacuumUnit)⟩
  have ht : SectorHom.tgt (SectorObj.removal H) = FiniteNet.removal H.tgt :=
    congrArg DefectHom.tgt (SectorObj.upper_removal H)
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary
    (O.middle (SectorObj.tensor H SectorObj.unit).tgt) (O.middle H.tgt)
    ((SectorHom.tgt (SectorObj.removal H)).hom gluingInterval)
    ((SectorHom.tgt (SectorObj.removal H)).bijective _)
  obtain ⟨ξ', hξ'⟩ := exists_boundedVector_over
    (X := (SectorObj.tensor H SectorObj.unit).sector.sector.firstBimodule)
    (X' := H.sector.sector.firstBimodule) (f := (SectorObj.removal H).toCLM)
    ((SectorHom.tgt _).bijective gluingInterval) hW.right
    (SectorHom.comm_first (H := (SectorObj.tensor H SectorObj.unit).sector) (H' := H.sector)
      (SectorObj.removal H) _ rfl) ξ
  have hs : ξ' = SectorObj.unitSpace (ξ₂.1 M.unit) • ξ₁ :=
    Subtype.ext (map_removed (M.removal ht hW) (SectorObj.removal_apply (H := H)) hξ hξ')
  refine Eq.trans ?_ (((O.whiskerRightMap_apply (removal_whiskerable e) e _ _ w hW ξ ξ' hξ'
    _).trans (congrArg (O.rightFusion H.sector (castSrc e)).iso
      ((congrArg₂ (O.rightFusion H.sector (castSrc e)).product.tmul hs
        (O.vacuumFunctor_castHom_removal_apply e _ w η₁ z)).trans
        ((RelativeTensorProduct.smul_tmul _ _ _ _).trans
          ((congrArg (_ • ·) (RelativeTensorProduct.tmul_smul _ _ _ _)).trans
            (smul_smul _ _ _)))))).symm)
  refine (congrArg (SectorObj.removal (O.whiskerRightObj H Y e)).toCLM ((congrArg
    (SectorObj.tensorMap (𝟙 (O.whiskerRightObj H Y e)) (O.whiskerRightUnit M)).toCLM
      (O.splitWhiskerRight_apply M (H' := SectorObj.unit)
        (Y' := DefectObj.unit) e rfl hξ η₁ _)).trans
        (SectorObj.tensorMap_apply _ _ _ _))).trans ?_
  refine (SectorObj.removal_apply _ _).trans (Eq.trans ?_ (map_smul _ _ _).symm)
  refine congrArg (· • _) ((congrArg SectorObj.unitSpace (O.whiskerRightUnit_apply M ξ₂ z)).trans
    ?_)
  refine (map_smul SectorObj.unitSpace _ _).trans ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact mul_one _

/-- **The comparison commutes with removing the units.** -/
theorem splitWhiskerRight_removal (e : H.tgt = Y.src)
    (w : (SectorObj.removal H).tgt ≫ eqToHom e =
      eqToHom (removal_whiskerable e) ≫ (DefectObj.removal Y).src) :
    O.splitWhiskerRight M (H' := SectorObj.unit) (Y' := DefectObj.unit) e rfl ≫
        SectorObj.tensorMap (𝟙 (O.whiskerRightObj H Y e)) (O.whiskerRightUnit M) ≫
          SectorObj.removal _ =
      O.whiskerRightMap _ e (SectorObj.removal H) (DefectObj.removal Y) w := by
  refine SectorObj.hom_ext ?_ ?_ (O.toCLM_splitWhiskerRight_removal M e w)
  · have hr := SectorObj.upper_removal H
    refine (map_comp₃_eq upperFunctor
      (O.upper_splitWhiskerRight M (H' := SectorObj.unit) (Y' := DefectObj.unit) e rfl)
      ((SectorObj.upper_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (upperFunctor.map_id _) (O.upper_whiskerRightUnit M))) (SectorObj.upper_removal _)).trans
      (Eq.trans ?_ (O.upper_whiskerRightMap _ e _ _ w).symm)
    simp only [hr]
    exact O.splitTensor_removal (X := upperFunctor.obj H) e (by rw [← hr]; exact w)
  · have hr := SectorObj.lower_removal H
    refine (map_comp₃_eq lowerFunctor
      (O.lower_splitWhiskerRight M (H' := SectorObj.unit) (Y' := DefectObj.unit) e rfl)
      ((SectorObj.lower_tensorMap _ _).trans (congrArg₂ DefectObj.tensorMap
        (lowerFunctor.map_id _) (O.lower_whiskerRightUnit M))) (SectorObj.lower_removal _)).trans
      (Eq.trans ?_ (O.lower_whiskerRightMap _ e _ _ w).symm)
    simp only [hr]
    exact O.splitTensor_removal (X := lowerFunctor.obj H) e (by rw [← hr]; exact w)

end Operations

end FieldTheoryResults.ConformalNets
