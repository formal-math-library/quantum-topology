import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category

/-!
# The structure sheaf as a K-flat complex

The structure sheaf, placed in one degree, and the cone of its identity are K-flat complexes of
quasi-coherent sheaves.

## Main results

* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_single_unit`
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_cone_id`
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_of_isZero`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory HomologicalComplex

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The structure sheaf as a complex in degree zero. -/
abbrev unitComplex : CochainComplex X.Modules ℤ :=
  (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit X.ringCatSheaf)

/-- The structure sheaf in degree zero is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_single_unit : isKFlatQuasicoherent X (unitComplex X) := by
  refine ⟨fun n => ?_, fun U _ => ?_⟩
  · by_cases h : n = 0
    · subst h
      exact (Modules.qcProp X).prop_of_iso (singleObjXSelf _ 0 _).symm
        Modules.isQuasicoherent_functionsModule
    · exact (Modules.qcProp X).prop_of_isZero (isZero_single_obj_X _ _ _ _ h)
  · refine CochainComplex.IsKFlat.of_iso (fun L _ hL n => ?_)
      ((singleMapHomologicalComplex (Modules.toPresheafOfModules X ⋙
        PresheafOfModules.evaluation _ (op U)) (ComplexShape.up ℤ) 0).app
          (SheafOfModules.unit X.ringCatSheaf)).symm
    exact (hL n).of_iso (HomologicalComplex.leftUnitor L).symm

/-- A zero complex is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_of_isZero {K : CochainComplex X.Modules ℤ} (hK : IsZero K) :
    isKFlatQuasicoherent X K := by
  refine ⟨fun n => (Modules.qcProp X).prop_of_isZero ((eval _ _ n).map_isZero hK), fun U _ => ?_⟩
  have hz : IsZero (sectionsComplex K U) := Functor.map_isZero
    ((Modules.toPresheafOfModules X ⋙
      PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex (ComplexShape.up ℤ)) hK
  intro L _ _ n
  have h : IsZero (HomologicalComplex.tensorObj (sectionsComplex K U) L) := by
    have : HomologicalComplex.HasMapBifunctor (sectionsComplex K U) L
        (curriedTensor (ModuleCat.{u} Γ(X, U))) (ComplexShape.up ℤ) := ‹_›
    have e : mapBifunctorMap (𝟙 (sectionsComplex K U)) (𝟙 L)
        (curriedTensor (ModuleCat.{u} Γ(X, U))) (ComplexShape.up ℤ) = 𝟙 _ :=
      HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
    refine (IsZero.iff_id_eq_zero _).2 (e.symm.trans ?_)
    rw [hz.eq_of_src (𝟙 (sectionsComplex K U)) 0]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
  exact ShortComplex.exact_of_isZero_X₂ _ ((eval _ _ n).map_isZero h)

/-- The cone of the identity of a K-flat complex of quasi-coherent sheaves is one. -/
theorem isKFlatQuasicoherent_cone_id {K : CochainComplex X.Modules ℤ}
    (hK : isKFlatQuasicoherent X K) :
    isKFlatQuasicoherent X (CochainComplex.mappingCone (𝟙 K)) := by
  refine ⟨fun n => ?_, fun U hU => ?_⟩
  · exact (Modules.qcProp X).prop_of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod (𝟙 K) n (n + 1) rfl).symm
      ((Modules.qcProp X).prop_of_iso (biprod.isoProd _ _).symm
        (ObjectProperty.prop_prod (Modules.qcProp X) _ _ (hK.1 (n + 1)) (hK.1 n)))
  · exact ((hK.2 U hU).mappingCone (hK.2 U hU) _).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso (𝟙 K)
        (Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U))).symm

end AlgebraicGeometry.Scheme
