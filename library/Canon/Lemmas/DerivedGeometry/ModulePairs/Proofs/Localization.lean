import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleSquare
import Canon.Lemmas.DerivedGeometry.ModulePairs.PathObjects
import Canon.Lemmas.DerivedGeometry.ModulePairs.QuasiIso
import Canon.Lemmas.InfinityCat.CartesianInvertibleBase
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.PathObjects.Proofs.Localization

/-!
# Single modules as a localisation of semifree pairs

Over a ring that contains the rational numbers the infinity-category of semifree algebras with a
semifree module is the localisation of the category of these pairs at the quasi-isomorphisms: the
resolved forms are functorial path objects, with quasi-isomorphisms as projections.

## Main results

* `DerivedGeometry.SemifreePair.isLocalizationAt_toSingle`
-/

universe u

open CategoryTheory Opposite Simplicial SSet SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace SemifreePair

variable (k) in
/-- The single modules form an inner fibration over the dg algebras. -/
theorem innerFibration_moduleOneProj : InnerFibration (moduleOneProj k) :=
  ⟨MorphismProperty.of_isPullback (isPullback_moduleOneProj (k := k))
    (innerFibration_moduleFamilyProj k).mem⟩

/-- The edge of a quasi-isomorphism of pairs is invertible. -/
theorem isInvertibleEdge_edgeOne {X Y : SemifreePair k} {f : X ⟶ Y} (hf : quasiIsomorphisms k f) :
    (singleModules k : SSet.{u + 1}).IsInvertibleEdge (edgeOne f) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine IsCartesianEdge.isInvertibleEdge_of_base (innerFibration_moduleOneProj k)
    (Edge.mk' (edgeOne f)) ((isCartesianEdge_edgeOne_iff f).2 hf.2) ?_
  have h := IsHomologyBijective.isInvertibleEdge (X := X.alg) (Y := Y.alg) (f := algMap f) hf.1
  rw [← algebraFunctor_map] at h
  exact cast (congrArg (DGAlgebra k).IsInvertibleEdge (moduleOneProj_edgeOne f).symm)
    ((isInvertibleEdge_iff_edge _).1 h)

end SemifreePair

namespace pairs

variable (k) in
/-- The quasi-isomorphisms of the simplicial category of pairs. -/
def quasiIsomorphisms : MorphismProperty (pairs k).Obj := fun X _ f =>
  ModulePair.quasiIsomorphisms k
    (SemifreePair.toLevel X (op ⦋0⦌) ≫ simplexMap (constSimplex f (op ⦋0⦌)))

theorem quasiIsomorphisms_toPairs_map_iff {X Y : SemifreePair k} (f : X ⟶ Y) :
    quasiIsomorphisms k ((SemifreePair.toPairs k).map f) ↔ SemifreePair.quasiIsomorphisms k f := by
  refine (iff_of_eq (congrArg (fun v => ModulePair.quasiIsomorphisms k v)
    (toLevel_simplexMap_constSimplex f (op ⦋0⦌)))).trans ?_
  exact ⟨(ModulePair.quasiIsomorphisms k).of_postcomp _ _ (Y.toLevel_mem_quasiIsomorphisms _),
    fun h => (ModulePair.quasiIsomorphisms k).comp_mem _ _ h (Y.toLevel_mem_quasiIsomorphisms _)⟩

/-- The projections of the path objects are quasi-isomorphisms. -/
theorem quasiIsomorphisms_proj (Y : (pairs k).Obj) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    quasiIsomorphisms k ((pathObjects k).proj Y m t) := by
  let θ : op m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m t).op
  have h : SemifreePair.toLevel (pathObject Y (op m)) (op ⦋0⦌) ≫
      simplexMap (constSimplex ((pathObjects k).proj Y m t) (op ⦋0⦌)) =
        (SemifreePair.level Y (op m)).resolutionMap ≫ SemifreePair.levelMap Y θ := by
    rw [constSimplex_zero, PathObjects.proj, Equiv.apply_symm_apply]
    refine (congrArg (· ≫ _) ((pathObject Y (op m)).toLevel_levelMap θ).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (levelMap_simplexMap θ (eval Y (op m)))).trans ?_))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toLevel_simplexMap_eval Y (op m)))
  refine cast (congrArg (fun v => ModulePair.quasiIsomorphisms k v) h.symm) ?_
  exact (ModulePair.quasiIsomorphisms k).comp_mem _ _
    (SemifreePair.resolutionMap_mem_quasiIsomorphisms Y (op m))
    (SemifreePair.levelMap_mem_quasiIsomorphisms Y θ)

variable (k) in
/-- The coherent nerve of the simplicial category of pairs is a quasicategory. -/
theorem quasicategory_simplicialNerve : Quasicategory (SimplicialNerve (pairs k).Obj) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := SemifreePair.innerFibration_moduleOneProj k
  have : Quasicategory (singleModules k : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (moduleOneProj k)
  exact quasicategory_of_iso (pairNerveIso k).symm

/-- A quasi-isomorphism is invertible in the coherent nerve. -/
theorem isInvertibleEdge_of_quasiIsomorphisms {X Y : (pairs k).Obj} (f : X ⟶ Y)
    (hf : quasiIsomorphisms k f) : (SimplicialNerve (pairs k).Obj).IsInvertibleEdge
      ((ofNerve (pairs k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨g, rfl⟩ := exists_toPairs_map_eq f
  have := quasicategory_simplicialNerve k
  have h := LocalizationExistence.isInvertibleEdge_app (inv (toSingleModules k))
    (SemifreePair.isInvertibleEdge_edgeOne ((quasiIsomorphisms_toPairs_map_iff g).1 hf))
  refine cast (congrArg (SimplicialNerve (pairs k).Obj).IsInvertibleEdge ?_) h
  exact (congrArg ((inv (toSingleModules k)).app _) (toSingleModules_ofNerve g)).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (toSingleModules k)) _) _)

variable (k) in
/-- The coherent nerve of the simplicial category of pairs is the localisation of its underlying
category at the quasi-isomorphisms. -/
theorem isLocalizationAt_ofNerve :
    IsLocalizationAt (nerveEdges (quasiIsomorphisms k)) (ofNerve (pairs k).Obj) := by
  have := quasicategory_simplicialNerve k
  exact (pathObjects k).isLocalizationAt_ofNerve _ quasiIsomorphisms_proj
    fun _ _ f hf => isInvertibleEdge_of_quasiIsomorphisms f hf

end pairs

/-- **Single modules as a localisation.**  Over a ring that contains the rational numbers the
infinity-category of semifree algebras with a semifree module is the localisation of the category
of these pairs at the quasi-isomorphisms. -/
theorem SemifreePair.isLocalizationAt_toSingle :
    IsLocalizationAt (nerveEdges (quasiIsomorphisms k)) (toSingle k) := by
  have := pairs.quasicategory_simplicialNerve k
  rw [← toPairs_comp]
  exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_iso_comp (pairs.nerveIso k)
    (fun _ => pairs.quasiIsomorphisms_toPairs_map_iff _) (pairs.isLocalizationAt_ofNerve k))
    (isEquivalence_of_isIso (toSingleModules k))

end DerivedGeometry
