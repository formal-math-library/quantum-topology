import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionFunctor
import Canon.Lemmas.InfinityCat.PathObjects.Basic

/-!
# Path objects of semifree modules over any ring

The semifree resolutions of the forms with coefficients are functorial path objects of the
simplicial category of semifree modules over a semifree algebra.

## Main definitions and results

* `DerivedGeometry.formsExtension F`: a simplex of maps, on the forms with coefficients.
* `DerivedGeometry.modulePathObjects R`: the path objects.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N P : (semifreeModules R).Obj} {d e : SimplexCategoryᵒᵖ}

/-- A simplex of maps of modules, on the forms with coefficients. -/
noncomputable def formsExtension (F : (sHom M N).obj d) : levelModule M d ⟶ levelModule N d :=
  restrictHom ((constIncl R.1).app d).hom (toMapSimplex F)

theorem constantsMap_formsExtension (F : (sHom M N).obj d) :
    constantsMap M d ≫ formsExtension F = mapAdjoint F :=
  rfl

theorem formsExtension_sId : formsExtension (sId M d) = 𝟙 (levelModule M d) :=
  (congrArg (restrictHom ((constIncl R.1).app d).hom) toMapSimplex_sId :)

theorem formsExtension_sComp (F : (sHom M N).obj d) (G : (sHom N P).obj d) :
    formsExtension (sComp F G) = formsExtension F ≫ formsExtension G :=
  (congrArg (restrictHom ((constIncl R.1).app d).hom) (toMapSimplex_sComp F G) :)

theorem mapAdjoint_sComp (F : (sHom M N).obj d) (G : (sHom N P).obj d) :
    mapAdjoint (sComp F G) = mapAdjoint F ≫ formsExtension G := by
  rw [← constantsMap_formsExtension, formsExtension_sComp]
  rfl

theorem levelModuleMap_formsExtension (f : d ⟶ e) (F : (sHom M N).obj d) :
    levelModuleMap M f ≫ formsExtension ((sHom M N).map f F) =
      formsExtension F ≫ levelModuleMap N f := by
  refine DGModule.hom_ext fun x => ?_
  refine (congrArg (fun g : LevelHom M N e => g.toLinearMap _) (toMapSimplex_map f F)).trans ?_
  exact pullbackMap_restrictLevel f (toMapSimplex F) x

/-- The evaluation of a resolved module of forms. -/
noncomputable def formsEval (N : SemifreeModule R.1.obj) (d : SimplexCategoryᵒᵖ) :
    (sHom (C := (semifreeModules R).Obj) (Resolution.total (levelModule N d)) N).obj d :=
  (Equiv.ofBijective _ mapAdjoint_bijective).symm ((resolutionCounit R.1.obj).app (levelModule N d))

theorem mapAdjoint_formsEval (N : SemifreeModule R.1.obj) (d : SimplexCategoryᵒᵖ) :
    mapAdjoint (formsEval N d) = (resolutionCounit R.1.obj).app (levelModule N d) :=
  (Equiv.ofBijective _ mapAdjoint_bijective).apply_symm_apply _

variable (R) in
/-- The resolved forms with coefficients in a module, as functorial path objects. -/
noncomputable def modulePathObjects : PathObjects (semifreeModules R).Obj where
  obj Y m := Resolution.total (levelModule Y (op m))
  ev Y m := formsEval Y (op m)
  map {Y Z m m'} θ y := (moduleFunctor R).map ((resolutionFunctor R.1.obj).map
    (levelModuleMap Y θ.op ≫ formsExtension y))
  map_id Y m := by
    rw [formsExtension_sId, Category.comp_id]
    refine (congrArg (fun f => (moduleFunctor R).map ((resolutionFunctor R.1.obj).map f))
      (levelModuleMap_id Y)).trans ?_
    exact (resolutionFunctor R.1.obj ⋙ moduleFunctor R).map_id _
  map_comp {X Y Z m m' m''} θ x θ' y := by
    have h : levelModuleMap X (θ' ≫ θ).op ≫ formsExtension (sComp ((sHom X Y).map θ'.op x) y) =
        (levelModuleMap X θ.op ≫ formsExtension x) ≫ levelModuleMap Y θ'.op ≫ formsExtension y := by
      refine (congrArg₂ (· ≫ ·) (levelModuleMap_comp X θ.op θ'.op).symm
        (formsExtension_sComp _ _)).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (levelModuleMap X θ.op ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ formsExtension y) (levelModuleMap_formsExtension θ'.op x)).trans
        (Category.assoc _ _ _)
    refine (congrArg (fun f => (moduleFunctor R).map ((resolutionFunctor R.1.obj).map f))
      h).trans ?_
    exact (resolutionFunctor R.1.obj ⋙ moduleFunctor R).map_comp _ _
  map_ev {Y Z m m'} θ y := mapAdjoint_bijective.1 (by
    refine (mapAdjoint_sComp_moduleHom _ _).trans ((congrArg (_ ≫ ·)
      (mapAdjoint_formsEval Z (op m'))).trans (Eq.trans ?_ (mapAdjoint_sComp _ _).symm))
    refine ((resolutionCounit R.1.obj).naturality _).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ formsExtension y) ?_)
    exact (congrArg (· ≫ levelModuleMap Y θ.op) (mapAdjoint_formsEval Y (op m))).symm.trans
      (mapAdjoint_map _ _).symm)

end DerivedGeometry
