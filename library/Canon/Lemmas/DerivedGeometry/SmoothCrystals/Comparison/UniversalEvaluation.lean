import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalModels
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The crystals evaluated at the universal point

At the universal point the family of crystals is the strict family of the modules at that point:
evaluating the crystals there is the nerve of the functor to semifree modules over the model of
`R`, followed by the map to the infinity-category of modules.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.model_crystal_universal`;
* `DerivedGeometry.SmoothCrystals.PointModels.crystalSections_evalUniversal`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (Q : PointModels k R)

attribute [local instance] functionsModule

/-- A map of complexes at the universal point, as a map of pairs over the identity. -/
theorem resolution_crystalMap_universal
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (φ : L ⟶ L') :
    (DGModulePair.resolution k).map (Q.crystal.map
        (Prod.mkHom (𝟙 (ClassicalPoint.universal k R))
          ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).map φ))) =
      SemifreePair.ofHom (R := Q.universalAlg) (Q.universalModules.map φ).hom := by
  let u := ClassicalPoint.universal k R
  let ψ := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).map φ
  have h : Q.crystalMap (p := (u, _)) (q := (u, _)) (Prod.mkHom (𝟙 u) ψ) =
      DGModule.toOverHom (DGModule.restrictHom (Q.aug u)
        (DGModule.ofComplexMap k (fibreComplexMap u ψ))) :=
    DGModuleOver.hom_ext
      (congrArg (fun φ : Q.alg.obj u ⟶ Q.alg.obj u => φ.hom.hom) (Q.alg.map_id u))
      fun x => ((DGModule.ofComplexMap_apply (fibreComplexMap u ψ) x).trans (by
        induction x using DirectSum.induction_on with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
            (map_add _ a b).symm)
        | of n y => exact (DGModule.sumMap_of _ _ n y).trans ((congrArg _
            (fibreMap_id_eq u ψ (-n) y).symm).trans (DGModule.sumMap_of _ _ n y).symm))).symm
  refine (congrArg (DGModuleOver.resolution k).map h).trans ?_
  exact DGModuleOver.hom_ext rfl fun _ => rfl

/-- The crystals at the universal point, as objects of the family, are the modules there. -/
theorem model_crystal_universal :
    Functor.prod' ((Functor.const _).obj (ClassicalPoint.universal k R))
        (CochainComplex.SemifreeResolution.functor (differentialOperators k R)) ⋙
      Q.crystal ⋙ DGModulePair.model k =
    Q.universalModules ⋙ moduleFunctor Q.universalAlg ⋙
      CoherentNerve.underlying (semifreeModulesIncl Q.universalAlg) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun L L' φ => heq_of_eq ?_
  change (SemifreePair.toTuples k ⋙ tupleConstantForms k).map _ = _
  refine (congrArg (SemifreePair.toTuples k ⋙ tupleConstantForms k).map
    (Q.resolution_crystalMap_universal φ)).trans ?_
  exact SemifreePair.map_ofHom _

variable [Algebra ℚ k] {Q}

/-- **The crystals evaluated at the universal point.** -/
theorem crystalSections_evalUniversal (hQ : Q.IsResolved) :
    crystalSections hQ ≫ Q.evalUniversal =
      nerveMap (Q.universalModules ⋙ moduleFunctor Q.universalAlg) ≫
        CoherentNerve.ofNerve (semifreeModules Q.universalAlg).Obj ≫
          toModuleCategory Q.universalAlg := by
  have : Mono (moduleCategoryIncl Q.universalAlg) := by
    unfold moduleCategoryIncl
    infer_instance
  have hp : lift (SSet.const (universalVertex (k := k) (R := R)))
      (𝟙 (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ))) ≫ pointPairs =
      nerveMap (Functor.prod' ((Functor.const _).obj (ClassicalPoint.universal k R))
        (𝟭 (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ))) := by
    ext n x
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    exact Prod.ext rfl rfl
  rw [← cancel_mono (moduleCategoryIncl Q.universalAlg)]
  simp only [Category.assoc, toModuleCategory_incl]
  rw [Q.evalUniversal_incl, crystalSections_eval hQ (universalVertex (k := k) (R := R)),
    reassoc_of% hp]
  refine Eq.trans ?_ (congrArg
    (fun f => nerveMap (Q.universalModules ⋙ moduleFunctor Q.universalAlg) ≫ f)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl Q.universalAlg))).symm
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    Q.model_crystal_universal

end DerivedGeometry.SmoothCrystals.PointModels

end
