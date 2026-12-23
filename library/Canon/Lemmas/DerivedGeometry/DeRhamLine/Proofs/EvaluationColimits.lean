import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedEquivalence
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.UnderEvaluation
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TautModules
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.EvaluationColimits
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Localised Weyl complexes at the tautological point preserve colimits

The crystals of modules with connection on the line, evaluated at the tautological point, are the
modules there.  Base change to `H₀` of the resolution is an equivalence of localisations that
takes them to the complexes of Weyl modules with scalars restricted to the polynomials, over
which the Weyl algebra is free.  So the functor they induce on a localisation of the complexes
preserves small colimits.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.singleSections k`: the crystals of single modules, with
  `DerivedGeometry.DeRhamLine.singleSections_evalTaut`;
* `DerivedGeometry.DeRhamLine.exists_preservesSmallColimits_tautRestricted`;
* `DerivedGeometry.DeRhamLine.exists_tautComparison`: base change compares the two;
* `DerivedGeometry.DeRhamLine.preservesSmallColimits_of_evalTaut`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CobordismGeneral.Localisation
open DerivedGeometry.ConnectionTuples (moduleQuasiIsos)

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The crystals of single modules with connection lie in one position. -/
theorem range_le_lineSections :
    Subcomplex.range (nerveMap (ConnectionModule.single (lineDerivation k)) ≫
        connectionSections k) ≤
      sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :=
  range_le_fibre _ _ _ (by
    rw [Category.assoc, connectionSections_proj]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    rfl)

/-- The crystals of single modules with connection. -/
def singleSections : nerve (ConnectionModule (lineDerivation k)) ⟶ lineSections k :=
  Subcomplex.lift _ (range_le_lineSections k)

theorem singleSections_ι :
    singleSections k ≫
        (sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)).ι =
      nerveMap (ConnectionModule.single (lineDerivation k)) ≫ connectionSections k :=
  Subcomplex.lift_ι _ _

/-- Semifree modules over the resolution of the polynomials, mapped to the infinity-category of
modules. -/
abbrev toTautModules :
    nerve (SemifreeModuleCat (tautAlgebra k).1.obj) ⟶ moduleCategory (tautAlgebra k) :=
  nerveMap (moduleFunctor (tautAlgebra k)) ≫
    CoherentNerve.ofNerve (semifreeModules (tautAlgebra k)).Obj ≫ toModuleCategory (tautAlgebra k)

/-- **The crystals at the tautological point are the modules there.** -/
theorem singleSections_evalTaut :
    singleSections k ≫ evalTaut k = nerveMap (tautModules k) ≫ toTautModules k := by
  have : Mono (moduleCategoryIncl (tautAlgebra k)) := by
    unfold moduleCategoryIncl
    infer_instance
  have h₁ : evalTaut k ≫ moduleCategoryIncl (tautAlgebra k) =
      (sectionsAt (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι ≫ coCartesianSectionsEval (moduleFamilyProj k)
          (finitePointsMap k ▷ NFin.{u + 1}) (finiteTautVertex k) :=
    moduleSectionsValueAt_ι (finitePointsMap k) _ _
  rw [← cancel_mono (moduleCategoryIncl (tautAlgebra k))]
  simp only [Category.assoc, toModuleCategory_incl]
  rw [h₁, ← Category.assoc, singleSections_ι, Category.assoc]
  refine (congrArg (_ ≫ ·) (connectionSections_eval k (finiteTaut k))).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun f => nerveMap (tautModules k) ≫ nerveMap (moduleFunctor (tautAlgebra k)) ≫ f)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl (tautAlgebra k)))).symm
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    ((congrArg (· ⋙ tupleConstantForms k) (tautModules_comp_oneModule k).symm).trans
      (congrArg (tautModules k ⋙ ·)
        (SemifreePair.oneModule_tupleConstantForms (R := tautAlgebra k))))

variable {k}

/-- Restriction of complexes of Weyl modules to the polynomials induces a functor of
localisations that preserves small colimits. -/
theorem exists_preservesSmallColimits_tautRestricted {LA LB : SSet.{u + 1}} [Quasicategory LA]
    [Quasicategory LB] {i : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ LA}
    {j : nerve (ChainComplex (ModuleCat.{u}
      (CommDGAlgCat.zeroHomology (tautAlgebra k).1)) ℤ) ⟶ LB}
    (hi : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) i)
    (hj : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (CommDGAlgCat.zeroHomology (tautAlgebra k).1)) (ComplexShape.down ℤ))) j) :
    ∃ L : LA ⟶ LB, AreNaturallyEquivalent (i ≫ L) (nerveMap (tautRestricted k) ≫ j) ∧
      SSet.PreservesSmallColimits.{u} L := by
  let f := (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom
  let ε := tautZeroHomology k
  have : Module.Projective (MvPolynomial (Fin 1) k) ((ModuleCat.restrictScalars.{u} f).obj
      (ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)))) := by
    let := weylFunctionsModule k
    have := free_weylFunctionsModule k
    exact Module.Projective.of_free (R := MvPolynomial (Fin 1) k) (P := WeylAlgebra k (Fin 1))
  have := ModuleCat.preservesFiniteColimits_coextendScalars f
  have : (ModuleCat.coextendScalars.{u, u, u} f).IsRightAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} f).isRightAdjoint
  have : (ModuleCat.coextendScalars.{u, u, u} f).Additive :=
    Functor.additive_of_preserves_binary_products _
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} ε
  have : E.inverse.Additive :=
    inferInstanceAs (ModuleCat.restrictScalars.{u} ε.symm.toRingHom).Additive
  let adj₀ : ModuleCat.restrictScalars.{u} (tautWeylScalars k) ⊣
      E.inverse ⋙ ModuleCat.coextendScalars.{u, u, u} f :=
    ((ModuleCat.restrictCoextendScalarsAdj.{u, u, u} f).comp E.toAdjunction).ofNatIsoLeft
      (ModuleCat.restrictScalarsComp' ε.toRingHom f (tautWeylScalars k) rfl).symm
  let adj : tautRestricted k ⊣
      (E.inverse ⋙ ModuleCat.coextendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.down ℤ) :=
    { unit :=
        { app := fun K =>
            { f := fun n => adj₀.unit.app (K.X n)
              comm' := fun a b _ => (adj₀.unit.naturality (K.d a b)).symm }
          naturality := fun K L φ =>
            HomologicalComplex.Hom.ext (funext fun n => adj₀.unit.naturality (φ.f n)) }
      counit :=
        { app := fun K =>
            { f := fun n => adj₀.counit.app (K.X n)
              comm' := fun a b _ => (adj₀.counit.naturality (K.d a b)).symm }
          naturality := fun K L φ =>
            HomologicalComplex.Hom.ext (funext fun n => adj₀.counit.naturality (φ.f n)) }
      left_triangle_components := fun K =>
        HomologicalComplex.Hom.ext (funext fun n => adj₀.left_triangle_components (K.X n))
      right_triangle_components := fun K =>
        HomologicalComplex.Hom.ext (funext fun n => adj₀.right_triangle_components (K.X n)) }
  have : (weylQuasiIsos k).ContainsIdentities := ⟨fun _ => inferInstanceAs (QuasiIso _)⟩
  refine exists_preservesSmallColimits_of_adjunction hi hj adj
    (fun K K' φ hφ => ?_) fun K K' φ hφ => ?_
  · have : QuasiIso φ := hφ
    exact quasiIso_tautRestricted_map k φ
  · have : QuasiIso φ := hφ
    have : Limits.PreservesFiniteLimits E.inverse := inferInstance
    show QuasiIso (((E.inverse ⋙ ModuleCat.coextendScalars.{u, u, u} f).mapHomologicalComplex
      (ComplexShape.down ℤ)).map φ)
    infer_instance

/-- **Base change to `H₀` compares what the crystals induce at the tautological point with the
restriction of localised complexes of Weyl modules to the polynomials.** -/
theorem exists_tautComparison {LA : SSet.{u + 1}} [Quasicategory LA]
    {i : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ LA}
    (hi : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) i)
    {P : LA ⟶ moduleCategory (tautAlgebra k)}
    (hP : NatEquiv ((nerveMap (toWeylComplex k) ≫ i) ≫ P) (singleSections k ≫ evalTaut k)) :
    ∃ (LB : SSet.{u + 1}) (_ : Quasicategory LB)
      (j : nerve (ChainComplex (ModuleCat.{u}
        (CommDGAlgCat.zeroHomology (tautAlgebra k).1)) ℤ) ⟶ LB)
      (L : LA ⟶ LB) (e : moduleCategory (tautAlgebra k) ⟶ LB),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
        (ModuleCat.{u} (CommDGAlgCat.zeroHomology (tautAlgebra k).1)) (ComplexShape.down ℤ))) j ∧
      InfinityCat.IsEquivalence e ∧
      NatEquiv (i ≫ L) (nerveMap (tautRestricted k) ≫ j) ∧
      SSet.PreservesSmallColimits.{u} L ∧
      NatEquiv (toTautModules k ≫ e)
        (nerveMap (zeroBaseChange (deg_tautModel_eq_bot k)) ≫ j) ∧
      NatEquiv (P ≫ e) L := by
  let A := tautAlgebra k
  let _ : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_moduleCategory A
  have := quasicategory_semifreeModulesNerve A
  have hΛ : IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms A.1.obj))
      (toTautModules k) :=
    isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeModules A)
      (isEquivalence_of_isIso (toModuleCategory A))
  let W := HomologicalComplex.quasiIso
    (ModuleCat.{u} (CommDGAlgCat.zeroHomology A.1)) (ComplexShape.down ℤ)
  obtain ⟨LB, j, hLB, hj⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges W)
  obtain ⟨e, he, hne⟩ := exists_isEquivalence_zeroBaseChange (deg_tautModel_eq_bot k)
    (homologyVanishes_tautModel k) hΛ hj
  obtain ⟨L, hL, hLc⟩ := exists_preservesSmallColimits_tautRestricted hi hj
  have h₀ : NatEquiv (((nerveMap (toWeylComplex k) ≫ i) ≫ P) ≫ e)
      ((nerveMap (tautModules k) ≫ toTautModules k) ≫ e) := by
    rw [← singleSections_evalTaut]
    exact natEquiv_comp_right hP e
  have h₁ : NatEquiv ((nerveMap (tautModules k) ≫ toTautModules k) ≫ e)
      (nerveMap (tautModules k) ≫ nerveMap (zeroBaseChange (deg_tautModel_eq_bot k)) ≫ j) := by
    rw [Category.assoc]
    exact natEquiv_comp_left (nerveMap (tautModules k)) hne
  have h₂ : NatEquiv (nerveMap (tautModules k) ≫
        nerveMap (zeroBaseChange (deg_tautModel_eq_bot k)) ≫ j)
      (nerveMap (toWeylComplex k) ≫ nerveMap (tautRestricted k) ≫ j) := by
    have h := natEquiv_nerveMap_comp_of_app hj.1 (tautToRestricted k) (quasiIso_tautToRestricted k)
    rwa [InfinityCat.nerveMap_comp_comp, InfinityCat.nerveMap_comp_comp] at h
  have hθ : NatEquiv ((nerveMap (toWeylComplex k) ≫ i) ≫ P ≫ e)
      ((nerveMap (toWeylComplex k) ≫ i) ≫ L) := by
    rw [← Category.assoc]
    refine natEquiv_trans h₀ (natEquiv_trans h₁ (natEquiv_trans h₂ ?_))
    rw [Category.assoc]
    exact natEquiv_comp_left (nerveMap (toWeylComplex k)) (natEquiv_symm
      (natEquiv_of_areNaturallyEquivalent hL))
  exact ⟨LB, hLB, j, L, e, hj, he, natEquiv_of_areNaturallyEquivalent hL, hLc, hne,
    natEquiv_of_comp (isLocalizationAt_toWeylComplex_comp hi) inferInstance hθ⟩

/-- **What the crystals induce at the tautological point on localised complexes of Weyl modules
preserves small colimits.** -/
theorem preservesSmallColimits_of_evalTaut {LA : SSet.{u + 1}} [Quasicategory LA]
    {i : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ LA}
    (hi : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) i)
    {P : LA ⟶ moduleCategory (tautAlgebra k)}
    (hP : NatEquiv ((nerveMap (toWeylComplex k) ≫ i) ≫ P) (singleSections k ≫ evalTaut k)) :
    SSet.PreservesSmallColimits.{u} P := by
  obtain ⟨LB, hLB, j, L, e, -, ⟨_, _, g, hge, heg⟩, -, hLc, -, hPe⟩ := exists_tautComparison hi hP
  have := quasicategory_moduleCategory (tautAlgebra k)
  have hPL : NatEquiv P (L ≫ g) := by
    have h := natEquiv_comp_left P (natEquiv_of_areNaturallyEquivalent hge)
    rw [Category.comp_id] at h
    refine natEquiv_trans h ?_
    rw [← Category.assoc]
    exact natEquiv_comp_right hPe g
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete
      (fun K hK p => moduleCategory_exists_isColimitCocone (tautAlgebra k) K hK p) hK)
    (PresentableObj.preservesSmallColimits_comp hLc
      (IsEquivalence.preservesSmallColimits ⟨inferInstance, inferInstance, e, heg.symm, hge.symm⟩))
    (areNaturallyEquivalent_of_natEquiv (natEquiv_symm hPL))

end DerivedGeometry.DeRhamLine

end
