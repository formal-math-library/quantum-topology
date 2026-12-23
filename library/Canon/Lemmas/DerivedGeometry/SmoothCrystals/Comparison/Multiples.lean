import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisedGenerators
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalClasses
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ModuleScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars

noncomputable section

universe u

namespace CategoryTheory

/-- Composites of maps that are conjugate by identifications. -/
theorem comp_eqToHom_comp_conj_comp {C : Type*} [Category C] {X Y Y' Z Z' : C} {a : X ⟶ Y}
    {p : Y' = Y} {q : Z' = Z} {b b' : Y ⟶ Z} {s : Z ⟶ Z} {fb fb' : Y' ⟶ Z'} {fs : Z' ⟶ Z'}
    (hb : fb = eqToHom p ≫ b ≫ eqToHom q.symm) (hb' : fb' = eqToHom p ≫ b' ≫ eqToHom q.symm)
    (hs : fs = eqToHom q ≫ s ≫ eqToHom q.symm) (h : a ≫ b' = a ≫ b ≫ s) :
    a ≫ eqToHom p.symm ≫ fb' = a ≫ eqToHom p.symm ≫ fb ≫ fs := by
  subst p q hb hb' hs
  simpa using h

end CategoryTheory

open CategoryTheory Opposite DirectSum TensorProduct Simplicial SSet InfinityCat CobordismGeneral.Localisation
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}

attribute [local instance] functionsModule

/-- A unit cycle followed by a map whose value at one is a multiple. -/
theorem moduleClass_comp_scalarHom [Algebra ℚ k] {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} {c : k}
    {φ ψ : operatorsComplex n ⟶ L}
    (h : (ψ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) =
      algebraMap k (differentialOperators k R) c •
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))) :
    moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map φ).hom ≫
        SatakeTheory.scalarHom _ c) =
      moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map ψ).hom) := by
  refine homMk_chainMapEdge_eq_iff.2
    ((SemifreeModule.homClass_eq_iff_unitShift _ _ PUnit.unit).2 ?_)
  let Φ := Q.toRestrictedSum L
  let M := Q.restrictedComplex.obj L
  have hz : ∀ g : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule L).toDGModule, g.toLinearMap
        (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen PUnit.unit).val ∈
          (Q.universalModule L).toDGModule.cycles n :=
    fun g => DGModule.map_mem_cycles g (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)
  refine ((quasiIsomorphisms_toRestrictedSum (Q := Q) L) n).2 _ (sub_mem (hz _) (hz _)) ?_
  refine (congrArg (· ∈ (Q.restrictedSum.obj L).boundaries n) ((map_sub _ _ _).trans
    (sub_eq_zero.2 ?_))).mpr (zero_mem _)
  let a := algebraMap k Q.universalAlg.1.obj.carrier c
  let x : (Q.restrictedComplex.obj L).X n :=
    (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))
  have h₁ : Q.zeroScalars ((toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a) =
      algebraMap k (differentialOperators k R) c := by
    refine (congrArg (functionsHom k R) ((zeroHomologyAug_toZeroHomologyHom a).trans
      ((Q.aug (ClassicalPoint.universal k R)).toAlgHom.commutes c))).trans ?_
    exact (mulOperator (k := k) (A := R)).commutes c
  have h₂ := toRestrictedSum_isUnitCycle hf φ PUnit.unit
  refine (Φ.toLinearMap.map_smul a _).trans ((congrArg (a • ·) h₂).trans ?_)
  refine Eq.trans ?_ (toRestrictedSum_isUnitCycle hf ψ PUnit.unit).symm
  refine ((inSum M n).map_smul ((toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a)
    x).symm.trans (congrArg (inSum M n) (Eq.trans ?_ h.symm))
  exact congrArg (fun r : differentialOperators k R => r • (show L.X (-n) from x)) h₁

/-- The value at the universal point of a multiple of a section. -/
theorem classesMap_evalUniversal_sectionScalar [Algebra ℚ k] {s : Q.sections _⦋0⦌}
    {P : SemifreeModule Q.universalAlg.1.obj}
    (hs : Q.evalUniversal.app _ s = moduleObject Q.universalAlg P) (c : k) :
    InfinityCat.classesMap Q.evalUniversal (x := s) (y := s)
        (SatakeTheory.sectionScalar (HomotopyCategory.mk s) c) =
      eqToHom (congrArg LeftClass.hoObj hs) ≫
        moduleClass (R := Q.universalAlg) (SatakeTheory.scalarHom P.toDGModule c) ≫
          eqToHom (congrArg LeftClass.hoObj hs.symm) := by
  refine (mapHomotopyCategory_homMk _ _).trans (TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _).symm
  refine (SatakeTheory.app_scaleEdge (R := Q.universalAlg) P c
    (universalVertex (k := k) (R := R)) ?_ hs ?_).symm
  · exact Q.evalUniversal_incl
  · exact congrArg (fun f : Q.sections ⟶ NFin.{u + 1} => FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) s)))
      (fibre_ι_comp (coCartesianSectionsProj (moduleFamilyProj k) _) _)

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R}

/-- **Crystals of multiples** of maps out of the operators. -/
theorem homMk_crystalSections_smul (hQ : Q.IsResolved) (hC : CorepresentsEvaluation hQ) {n : ℤ}
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} {c : k}
    {φ ψ : operatorsComplex n ⟶ L}
    (h : (ψ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) =
      algebraMap k (differentialOperators k R) c •
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))) :
    HomotopyCategory.homMk ((nerve.edgeMk ψ).map (crystalSections hQ)).toTruncated =
      HomotopyCategory.homMk ((nerve.edgeMk φ).map (crystalSections hQ)).toTruncated ≫
        SatakeTheory.sectionScalar _ c := by
  obtain ⟨f, hf⟩ := Q.exists_isUnitCycle n
  refine (hC n f hf ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ L))).1 ?_
  refine (comp_eqToHom_comp_conj_comp (classesMap_evalUniversal_crystalSections hQ φ)
    (classesMap_evalUniversal_crystalSections hQ ψ)
    (classesMap_evalUniversal_sectionScalar (Q.evalUniversal_crystalSections hQ L) c) ?_).trans ?_
  · refine (moduleClass_comp _ _).trans ((moduleClass_comp_scalarHom hf h).symm.trans ?_)
    exact ((congrArg (_ ≫ ·) (moduleClass_comp _ _)).trans (moduleClass_comp _ _)).symm
  · refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact ((mapHomotopyCategory ((truncation 2).map Q.evalUniversal)).map_comp _ _).symm

end DerivedGeometry.SmoothCrystals.PointModels
