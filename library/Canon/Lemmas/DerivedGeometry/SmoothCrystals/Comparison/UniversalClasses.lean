import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.SingleClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalModels
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Classes out of the shifts of the model in the crystals at the universal point

The module of the crystal of a complex at the universal point maps quasi-isomorphically to the
sum of the restricted complex.  So a class out of a shift of the model into it is a cycle of the
complex up to boundaries, and a unit cycle followed by the crystal of a map out of the operators
gives the value of that map at one.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.exists_moduleClass_comp_eq`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_d_eq_of_moduleClass_comp_eq`;
* `DerivedGeometry.SmoothCrystals.PointModels.Q_map_eq_of_moduleClass_comp_eq`.
-/

noncomputable section

universe u

open CategoryTheory Opposite DirectSum TensorProduct

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)

attribute [local instance] functionsModule

/-- The module of a crystal at the universal point, to the sum of the restricted complex. -/
def toRestrictedSum (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    (Q.universalModule L).toDGModule ⟶ Q.restrictedSum.obj L :=
  DGModule.Resolution.totalMap (Q.universalFibre.obj
      ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L)) ≫
    Q.fibreToRestricted.app _ ≫ Q.restrictedSum.map
      ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app L)

variable {Q}

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toRestrictedSum
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    DGModule.quasiIsomorphisms Q.universalAlg.1.obj (Q.toRestrictedSum L) := by
  have : QuasiIso ((CochainComplex.SemifreeResolution.augmentation
      (differentialOperators k R)).app L) :=
    CochainComplex.SemifreeResolution.quasiIso_augmentation_app (differentialOperators k R) L
  have := Q.quasiIso_restrictedComplex_map
    ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app L)
  exact (DGModule.quasiIsomorphisms _).comp_mem _ _
    (DGModule.Resolution.isAcyclicSurjection_totalMap _).quasiIsomorphisms
    ((DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_fibreToRestricted _)
      (DGModule.quasiIsomorphisms_restrictHom _ (quasiIsomorphisms_sumMap
        (Q.restrictedComplex.map
          ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app L)))))

/-- The value of a unit cycle followed by the crystal of a map, in the restricted complex, is the
value of the map at one. -/
theorem toRestrictedSum_isUnitCycle {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (φ : operatorsComplex n ⟶ L) (i : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).basis) :
    (Q.toRestrictedSum L).toLinearMap ((f ≫ (Q.universalModules.map φ).hom).toLinearMap
        (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen i).val) =
      inSum (Q.restrictedComplex.obj L) n (show (Q.restrictedComplex.obj L).X n from
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))) := by
  obtain ⟨y, -, hy, hfy⟩ := hf
  let F := CochainComplex.SemifreeResolution.functor (differentialOperators k R)
  let π := CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)
  have h₁ : ∀ x, (DGModule.Resolution.totalMap (Q.universalFibre.obj (F.obj L))).toLinearMap
      ((Q.universalModules.map φ).hom.toLinearMap x) =
      (Q.universalFibre.map (F.map φ)).toLinearMap
        ((DGModule.Resolution.totalMap (Q.universalFibre.obj
          (F.obj (operatorsComplex n)))).toLinearMap x) :=
    fun x => congrArg (fun g => g.toLinearMap x)
      ((DGModule.resolutionCounit Q.universalAlg.1.obj).naturality
        (Q.universalFibre.map (F.map φ)))
  have h₂ : ((π.app L).f (-n)).hom (((F.map φ).f (-n)).hom y) =
      (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun g => HomologicalComplex.Hom.f g (-n)) (π.naturality φ)) y
    refine h.trans (congrArg (φ.f (-n)).hom ?_)
    refine Eq.trans ?_ (congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R))).inv.hom hy)
    exact (ConcreteCategory.congr_hom (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R))).hom_inv_id _).symm
  refine (congrArg (fun x => (Q.restrictedSum.map (π.app L)).toLinearMap
    ((Q.fibreToRestricted.app (F.obj L)).toLinearMap x))
      ((h₁ _).trans ((congrArg _ (hfy i)).trans (ofComplexMap_fibreComplexMap_of _ n 1 y)))).trans ?_
  refine (congrArg (Q.restrictedSum.map (π.app L)).toLinearMap
    (fibreSumHom_of (Q := Q) (F.obj L) n 1 _)).trans ?_
  refine (sumLinearMap_inSum _ n _).trans (congrArg (inSum (Q.restrictedComplex.obj L) n) ?_)
  exact (congrArg ((π.app L).f (-n)).hom (one_smul R _)).trans h₂

variable [Algebra ℚ k]

/-- Every class out of a shift of the model is a unit cycle followed by the crystal of a map. -/
theorem exists_moduleClass_comp_eq {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (ξ : InfinityCat.LeftClass.hoObj (moduleObject Q.universalAlg
        ((SemifreeModule.unit Q.universalAlg.1.obj).shift n)) ⟶
      InfinityCat.LeftClass.hoObj (moduleObject Q.universalAlg (Q.universalModule L))) :
    ∃ φ : operatorsComplex n ⟶ L,
      moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map φ).hom) = ξ := by
  obtain ⟨g, rfl⟩ := exists_moduleClass_eq (R := Q.universalAlg) ξ
  let P := (SemifreeModule.unit Q.universalAlg.1.obj).shift n
  let z := g.toLinearMap (P.gen PUnit.unit).val
  let Φ := Q.toRestrictedSum L
  let M := Q.restrictedComplex.obj L
  have hz : z ∈ (Q.universalModule L).toDGModule.cycles n :=
    DGModule.map_mem_cycles g (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)
  obtain ⟨c, (hc : inSum M n c = Φ.toLinearMap z)⟩ := (DGModule.map_mem_cycles Φ hz).1
  have hdc : (L.d (-n) (-n + 1)).hom (show L.X (-n) from c) = 0 := by
    have h := (congrArg (sumD M) hc).trans (DGModule.map_mem_cycles Φ hz).2
    rw [sumD_inSum] at h
    have h' : (L.d (-n) (-(n - 1))).hom (show L.X (-n) from c) = 0 :=
      inSum_injective (C := M) (n - 1) (h.trans (map_zero _).symm)
    rwa [show -(n - 1) = -n + 1 by ring] at h'
  obtain ⟨φ, hφ⟩ := ModuleCat.exists_singleRing_hom (show L.X (-n) from c) hdc
  refine ⟨φ, homMk_chainMapEdge_eq_iff.2
    ((SemifreeModule.homClass_eq_iff_unitShift _ g PUnit.unit).2 ?_)⟩
  refine ((quasiIsomorphisms_toRestrictedSum (Q := Q) L) n).2 _
    (sub_mem
    (DGModule.map_mem_cycles _ (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)) hz) ?_
  refine (congrArg (· ∈ (Q.restrictedSum.obj L).boundaries n) ((map_sub _ _ _).trans
    (sub_eq_zero.2 (((toRestrictedSum_isUnitCycle hf φ PUnit.unit).trans
      (congrArg (inSum M n) hφ)).trans hc)))).mpr (zero_mem _)

/-- Maps whose crystals agree on the class of a unit cycle differ at one by a boundary. -/
theorem exists_d_eq_of_moduleClass_comp_eq {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    {φ ψ : operatorsComplex n ⟶ L}
    (h : moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map φ).hom) =
      moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map ψ).hom)) :
    ∃ b : L.X (-n - 1), (L.d (-n - 1) (-n)).hom b =
      (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) -
        (ψ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) := by
  have hb := DGModule.map_mem_boundaries (Q.toRestrictedSum L)
    ((SemifreeModule.homClass_eq_iff_unitShift _ _ PUnit.unit).1
      (homMk_chainMapEdge_eq_iff.1 h))
  let M := Q.restrictedComplex.obj L
  let one := ModuleCat.singleRingOne (differentialOperators k R) (-n)
  have he := ((map_sub _ _ _).trans (congrArg₂ (· - ·) (toRestrictedSum_isUnitCycle hf φ PUnit.unit)
    (toRestrictedSum_isUnitCycle hf ψ PUnit.unit))).trans (map_sub (inSum M n) _ _).symm
  obtain ⟨_, ⟨(b : M.X (n + 1)), rfl⟩, hdb⟩ :=
    (congrArg (· ∈ (Q.restrictedSum.obj L).boundaries n) he).mp hb
  have hdb' : inSum M (n + 1 - 1) (M.d (n + 1) (n + 1 - 1) b) =
      inSum M n (show M.X n from (φ.f (-n)).hom one - (ψ.f (-n)).hom one) :=
    (sumD_inSum _ (n + 1) b).symm.trans hdb
  rw [add_sub_cancel_right] at hdb'
  refine ⟨((L.XIsoOfEq (show -(n + 1) = -n - 1 by ring)).hom.hom (show L.X (-(n + 1)) from b)), ?_⟩
  refine Eq.trans ?_ (inSum_injective (C := M) n hdb')
  exact ConcreteCategory.congr_hom
    (L.XIsoOfEq_hom_comp_d (show -(n + 1) = -n - 1 by ring) (-n)) (show L.X (-(n + 1)) from b)

/-- Maps whose crystals agree on the class of a unit cycle have the same class. -/
theorem Q_map_eq_of_moduleClass_comp_eq {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    {φ ψ : operatorsComplex n ⟶ L}
    (h : moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map φ).hom) =
      moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map ψ).hom)) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} (differentialOperators k R))
        (ComplexShape.up ℤ)).Q.map φ =
      (HomologicalComplex.quasiIso (ModuleCat.{u} (differentialOperators k R))
        (ComplexShape.up ℤ)).Q.map ψ :=
  (exists_d_eq_of_moduleClass_comp_eq hf h).elim fun b hb => ModuleCat.Q_map_eq_of_d_eq φ ψ b hb

end DerivedGeometry.SmoothCrystals.PointModels

end
