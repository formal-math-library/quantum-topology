import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.ModuleLocalization
import Canon.Lemmas.DerivedGeometry.ModulePairs.Fibration
import Canon.Lemmas.InfinityCat.RelativeLocalization.LargeFibresCriterion

/-!
# Single modules as a localisation over the category of semifree algebras

Over a ring that contains the rational numbers, the infinity-categories of modules over semifree
algebras, as a family over the category of these algebras, are the localisation of the category of
semifree algebras with a semifree module at the quasi-isomorphisms of modules over one algebra.

## Main results

* `DerivedGeometry.SemifreePair.isLocalizationAt_toFiber_fibreLift`: the statement on one fibre;
* `DerivedGeometry.SemifreePair.isLocalizationAt_of_isPullback`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

/-- The single module of a pair lies over its algebra. -/
theorem toSingle_moduleOneProj : toSingle k ≫ moduleOneProj k =
    nerveMap (toAlgebra k) ≫ nerveMap (algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  congrArg (nerveMap (toTuples k) ≫ ·) tupleConstantForms_toAlgebra

/-- The edge to a base change is coCartesian. -/
theorem isCoCartesianEdge_toBaseChange [Algebra ℚ k] {R S : SemifreeAlgebraMaps k} (φ : R ⟶ S)
    (M : SemifreeModule R.1.obj) :
    IsCoCartesianEdge (moduleOneProj k) (edgeOne (toBaseChange φ.hom M)) :=
  IsCoCartesianEdge.of_isPullback (isPullback_moduleOneProj (k := k))
    (cast (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (edge_toBaseChange φ.hom M).symm)
      (isCoCartesianEdge_baseChangeEdge_proj φ.hom 1 fun _ => M))

/-- The modules over one algebra, in the family of modules. -/
theorem toFiber_toFamily (R : SemifreeAlgebraMaps k) :
    nerveMap (toFiber R) ≫ nerveMap Functor.Fiber.fiberInclusion ≫ toFamily k =
      nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫
        moduleNerveMap R := by
  have h : toFiber R ⋙ Functor.Fiber.fiberInclusion ⋙ toTuples k ⋙ tupleConstantForms k =
      moduleFunctor R ⋙ CoherentNerve.underlying (semifreeModulesIncl R) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq (map_ofHom g.hom)
  refine (congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) h).trans ?_
  exact congrArg (nerveMap (moduleFunctor R) ≫ ·)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl R))

variable [Algebra ℚ k] {E : SSet.{u + 1}} {π : E ⟶ (singleModules k : SSet.{u + 1})}
  {q : E ⟶ nerve (SemifreeAlgebraMaps k)} {L : nerve (SemifreePair k) ⟶ E}

/-- **The modules over one algebra are a localisation of the semifree modules**, in the fibre. -/
theorem isLocalizationAt_toFiber_fibreLift (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (hπ : L ≫ π = toSingle k) (hq : L ≫ q = nerveMap (toAlgebra k)) (R : SemifreeAlgebraMaps k) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.1.obj))
      (nerveMap (toFiber R) ≫ fibreLift hq R) := by
  have h₁ : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := (h₁.of_isPullback sq).1
  have := quasicategory_fibre q (nerveEquiv.symm R)
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm R)
    (v := algebraVertex R) (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
      (ComposableArrows.ext₀ rfl))
  let e := e₁ ≪≫ moduleFibreIso (algebraVertex R)
  have he : e.hom ≫ moduleCategoryIncl R =
      (fibre q (nerveEquiv.symm R)).ι ≫ π ≫ (singleModules k).ι :=
    ((Category.assoc _ _ _).trans (congrArg (e₁.hom ≫ ·)
      (fibreFibreIso_hom_ι (moduleFamilyToAlgebra k) (moduleFamilyToNFin k) (algebraVertex R)
        (NFin.pt.{u + 1} 1)))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (singleModules k).ι) he₁).trans (Category.assoc _ _ _)))
  have h' : nerveMap (toFiber R) ≫ fibreLift hq R =
      (nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj) ≫
        toModuleCategory R ≫ e.inv := by
    rw [← cancel_mono e.hom, ← cancel_mono (moduleCategoryIncl R)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, toModuleCategory_incl, ← toFiber_toFamily]
    rw [he, fibreLift_ι_assoc, reassoc_of% hπ]
    rfl
  rw [h']
  exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_moduleFunctor R)
    (isEquivalence_of_isIso (toModuleCategory R ≫ e.inv))

/-- **The modules over semifree algebras are a localisation of the pairs**, over the category of
semifree algebras. -/
theorem isLocalizationAt_of_isPullback (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (hπ : L ≫ π = toSingle k) (hq : L ≫ q = nerveMap (toAlgebra k)) :
    IsLocalizationAt (nerveEdges (verticalQuasiIso k)) L := by
  have h₁ : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have hcc := h₁.of_isPullback sq
  refine (isLocalizationAt_iff_large_fibres (p := toAlgebra k) (fun X S φ => ⟨_,
    toBaseChange φ.hom X.module, isStronglyCocartesian_toBaseChange φ X.module,
    IsCoCartesianEdge.of_isPullback sq ?_⟩) (isStableVertical_verticalQuasiIso k) hcc hq).2
      fun R => ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) _).symm ▸
      isCoCartesianEdge_toBaseChange φ X.module
  · have := hcc.1
    have := quasicategory_fibre q (nerveEquiv.symm R)
    refine FurtherTheory.isLocalizationAt_of_equivalence_comp (toFiber R)
      (T := (verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion) (fun a b f _ => ?_)
      (fun _ _ _ f g hf hg => verticalQuasiIso_comp f.1 g.1 hf hg) ?_
    · have : IsIso (Functor.Fiber.fiberInclusion.map f) := inferInstance
      obtain ⟨a, rfl⟩ := a
      exact verticalQuasiIso_of_isIso (Functor.Fiber.fiberInclusion.map f) f.2
    · have hW : ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion).inverseImage
          (toFiber R) = SemifreeModuleCat.quasiIsomorphisms R.1.obj :=
        MorphismProperty.ext _ _ fun M N g => and_iff_right ((toFiber R).map g).2
      exact hW ▸ isLocalizationAt_toFiber_fibreLift sq hπ hq R

end DerivedGeometry.SemifreePair
