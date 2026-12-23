import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.DerivedGeometry.SheafModule
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Module
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Pullback
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.FunctorModule.ColimitMap
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Quasi-coherent sheaves as a functor of the prestack

The complexes are the sheaves on the point.  They act on the sheaves on a prestack by the tensor
product with their pullbacks along its map to the point, so that the sheaves on a prestack are a
DG category.  Maps of prestacks act on it by pullback, and so do the simplices of the spaces of
maps.  This is the functor `QCoh` from the opposite of the infinity-category of prestacks to the
infinity-category of DG categories.

## Main definitions

* `DerivedGeometry.Prestack.sheafCategory Y`: the DG category of quasi-coherent sheaves on `Y`.
* `DerivedGeometry.qcohFunctor`: the functor `QCoh` from `(prestacks k).op` to `DGCatCont k`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SimplicialCategory (sHom sHomComp homEquiv')

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

attribute [local instance] quasicategory_dgAlgebra

namespace Prestack

/-- The DG category `QCoh(Y)` of quasi-coherent sheaves on a prestack `Y`: a complex acts by the
tensor product with its pullback along the map of `Y` to the point.  On `Spec A` it is the DG
category of the modules over any dg algebra that presents `A`
(`DerivedGeometry.Prestack.isDGCategoryByBaseChange_sheafCategory_spec`).

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: the sheaves are the coCartesian sections of the module family, that is the limit of the modules over the points; the complexes are the sheaves on the point, read through their value at the ground ring. -/
noncomputable def sheafCategory (Y : Prestack k) : CocompleteDGCategory k where
  total := sheafModule Y
  toBase := functorModule.toBase (qcohProj Y) (pullback (toPoint Y))
  toVect := functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y)) ≫
    evaluation (point k) (groundPoint k)
  isCommutativeModule := LinearSheaves.isCommutativeModule_sheaves Y
  isStableCategory := by
    obtain ⟨hP, hQ, G, hFG, hGF⟩ := LinearSheaves.isEquivalence_functorModuleFamily Y
    exact isStableCategory_of_isEquivalence (F := G) ⟨hQ, hP, _, hGF.symm, hFG.symm⟩
      (LinearSheaves.isStableCategory_qcoh Y)
  hasSmallColimits := (LinearSheaves.isEquivalence_functorModuleFamily Y).hasSmallColimits_iff.2
    (LinearSheaves.hasSmallColimits_qcoh Y)
  preservesColimits _ hT :=
    functorModule.preservesColimitsInEachVariable (C := LinearSheaves.sheaves Y)
      (LinearSheaves.hasSmallColimits_qcoh Y)
      (fun _ => LinearSheaves.preservesColimits_tensorProduct Y)
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
      (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y))
      (_root_.FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (toPoint Y))
      (isSymmetricMonoidal_modProj (groundSemifree k))
      LinearSheaves.isSymMonFunctor_evaluation_point
      LinearSheaves.rlp_evaluation_point (LinearSheaves.isCommutativeModule_sheaves Y) hT

/-- The simplices of maps of prestacks act by pullback on the total spaces of the DG categories of
sheaves. -/
noncomputable def sheafMaps (X Y : Prestack k) :
    sHom X Y ⟶ sHom (sheafCategory Y).toOver (sheafCategory X).toOver :=
  Subcomplex.lift (LinearSheaves.pullbackTuples X Y) (LinearSheaves.range_pullbackTuples_le X Y) ≫
    functorModule.overMaps (evaluation (point k) (groundPoint k))

/-- A map of prestacks acts by pullback along it. -/
theorem sheafMaps_homEquiv' {X Y : Prestack k} (f : X ⟶ Y) :
    (sheafMaps X Y).app _ (homEquiv' X Y f) =
      homEquiv' (sheafCategory Y).toOver (sheafCategory X).toOver (Over.homMk
        (functorModule.map (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
          (LinearSheaves.pullback_toPoint_comp f)) ((comp_lift _ _ _).trans
            (congrArg₂ lift (functorModule.map_toBase _ _)
              (functorModule.map_toAlgebra_assoc _ _ _)))) := by
  refine Eq.trans ?_ (functorModule.overMaps_homEquiv' (evaluation (point k) (groundPoint k))
    (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
      (LinearSheaves.pullback_toPoint_comp f))
  exact congrArg ((functorModule.overMaps _).app _)
    (Subtype.ext (LinearSheaves.pullbackTuples_homEquiv' f))

/-- The maps act by linear functors that preserve small colimits, and their simplices by invertible
transformations of them. -/
theorem range_sheafMaps_le (X Y : Prestack k) :
    Subcomplex.range (sheafMaps X Y) ≤
      CocompleteDGCategory.mappingSpace (sheafCategory Y) (sheafCategory X) := by
  have : KanComplex (sHom X Y) := SSet.kanComplex_overSHom X.obj Y.obj Y.property
  refine le_inf (range_le_core_of_kanComplex _) (range_le_fullSubcomplex _ fun σ => ?_)
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective σ
  have hq := isCoCartesianFamily_moduleFamilyProj k
  rw [sheafMaps_homEquiv', Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact functorModule.isCocontinuousModuleFunctor_map_comp (isSymMonFunctor_pullback hq f)
    (LinearSheaves.pullback_toPoint_comp f) _ (isSymmetricMonoidal_qcohProj hq _)
    (isSymmetricMonoidal_qcohProj hq Y) (isSymmetricMonoidal_qcohProj hq X)
    (isSymMonFunctor_pullback hq _) (isSymMonFunctor_pullback hq _)
    (_root_.FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback f)

/-- The identity acts as the identity. -/
theorem sheafMaps_id (Y : Prestack k) :
    (sheafMaps Y Y).app _ (homEquiv' Y Y (𝟙 _)) = homEquiv' (sheafCategory Y).toOver _ (𝟙 _) := by
  refine Eq.trans ?_ (functorModule.overMaps_id (evaluation (point k) (groundPoint k)))
  exact congrArg ((functorModule.overMaps _).app _) (Subtype.ext
    ((LinearSheaves.pullbackTuples_homEquiv' _).trans (congrArg _ (pullback_id _))))

/-- Composites act as composites, in the opposite order. -/
theorem sheafMaps_comp {X Y Z : Prestack k} {d : SimplexCategoryᵒᵖ} (a : (sHom X Y).obj d)
    (b : (sHom Y Z).obj d) :
    (sheafMaps X Z).app d ((sHomComp X Y Z).app d (a, b)) =
      (sHomComp (sheafCategory Z).toOver (sheafCategory Y).toOver (sheafCategory X).toOver).app d
        ((sheafMaps Y Z).app d b, (sheafMaps X Y).app d a) := by
  refine Eq.trans ?_ (functorModule.overMaps_comp (evaluation (point k) (groundPoint k))
    ((Subcomplex.lift _ (LinearSheaves.range_pullbackTuples_le Y Z)).app d b)
    ((Subcomplex.lift _ (LinearSheaves.range_pullbackTuples_le X Y)).app d a))
  exact congrArg ((functorModule.overMaps _).app _)
    (Subtype.ext (LinearSheaves.pullbackTuples_comp _ _))

/-- Pullback, from the space of maps of prestacks to the space of maps of DG categories. -/
noncomputable def sheafSpace (X Y : Prestack k) : sHom X Y ⟶
    (CocompleteDGCategory.mappingSpace (sheafCategory Y) (sheafCategory X) : SSet.{u + 1}) :=
  Subcomplex.lift (sheafMaps X Y) (range_sheafMaps_le X Y)

end Prestack

open Prestack

variable (k)

/-- Quasi-coherent sheaves with pullback, as a simplicial functor. -/
noncomputable def sheafFunctor :
    EnrichedFunctor SSet.{u + 1} (Prestack k)ᵒᵖ (CocompleteDGCategory.subcategory k).Obj where
  obj Y := sheafCategory Y.unop
  map Y X := sheafSpace X.unop Y.unop
  map_id Y := (SSet.unitHomEquiv _).injective (Subtype.ext
    ((congrArg ((sheafMaps Y.unop Y.unop).app _) (CoherentNerve.homEquiv'_id Y.unop).symm).trans
      (sheafMaps_id Y.unop)))
  map_comp Z Y X := by
    ext d ⟨a, b⟩
    exact Subtype.ext (sheafMaps_comp b a)

variable {k}

/-- The functor `QCoh^*` from the opposite of the infinity-category of prestacks to the
infinity-category `DGCat_cont` of DG categories: it sends a prestack to the DG category of
quasi-coherent sheaves on it and a map of prestacks to the pullback along it.  The argument, that
the sheaves form infinity-categories, is a theorem.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: the right Kan extension of the source is written as the limit over points, the coCartesian sections of the module family; _h, that the sheaves form quasi-categories, is a proposition on which the functor does not depend. -/
noncomputable def qcohFunctor
    (_h : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) := fun Y =>
      (LinearSheaves.isStableCategory_qcoh Y).quasicategory) :
    (prestacks k).op ⟶ DGCatCont k :=
  (CoherentNerve.opNerveIso (Prestack k)).inv ≫ CoherentNerve.mapOfEnriched (sheafFunctor k)

end DerivedGeometry
