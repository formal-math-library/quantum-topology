import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces

/-!
# Maps out of a simplicial set as maps of simplicial spaces

A simplicial set `L` is a simplicial space with discrete levels. The core of the functors from `L`
to an infinity-category `C` is the space of maps from it to the classifying diagram of `C`.

## Main results

* `HigherFusion.QuasicategoryDiagrams.isIso_toShapeSpace_mapCores`: the core of the functors from
  `L` to `C` is read off from the simplices of `L`.
* `HigherFusion.QuasicategoryDiagrams.isIso_shapeToMaps`: so it is a space of maps.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherFusion InfinityCat AdditionalLemmas.InfinityTwo

namespace HigherFusion.QuasicategoryDiagrams

variable {C K L : SSet.{0}}

/-- The cores of the simplicial sets of maps to `C`, as a functor of the source. -/
def mapCores (C : SSet.{0}) : SSet.{0}ᵒᵖ ⥤ SSet.{0} where
  obj K := (core ((ihom K.unop).obj C) : SSet.{0})
  map g := coreMap ((MonoidalClosed.pre g.unop).app C)
  map_id K := by
    rw [unop_id, MonoidalClosed.pre_id, NatTrans.id_app, coreMap_id]
  map_comp g g' := by
    rw [unop_comp, MonoidalClosed.pre_map, NatTrans.comp_app, coreMap_comp]

/-- The core of the simplicial set of maps from `K` to an infinity-category `C` consists of the
compatible families of simplices of the classifying diagram, one for every simplex of `K`. -/
instance isIso_toShapeSpace_mapCores [SSet.Quasicategory C] (K : SSet.{0}) :
    IsIso (toShapeSpace (mapCores C) K) := by
  let e := (isBifibrant_mapsTo (C := C)).toIsReedyFibrant.coreIso K
  have h : toShapeSpace (mapCores C) K ≫ e.hom = coreMap (toShapeSpace (mapsTo C) K) := rfl
  have : IsIso (coreMap (toShapeSpace (mapsTo C) K)) :=
    ⟨coreMap (inv (toShapeSpace (mapsTo C) K)), by
      rw [← coreMap_comp, IsIso.hom_inv_id, coreMap_id], by
      rw [← coreMap_comp, IsIso.inv_hom_id, coreMap_id]⟩
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ e.isIso_hom this h

/-- The maps from a simplicial set to a simplicial space are the maps out of the space with discrete
levels. -/
def shapeToMaps (L : SSet.{0}) (H : SimplicialObject SSet.{0}) : shapeSpace L H ⟶
    Canon.mapSpace (discreteSpace.obj L) (NUpleSimplicialSpace.ofSimplicial.obj H) where
  app q := ↾fun s =>
    { app := fun l => discreteDesc fun x => SSet.yonedaEquiv.symm (shapeSpace.value s x)
      naturality := fun l l' f => by
        ext r ⟨x, t⟩
        have e : SSet.yonedaEquiv.symm (shapeSpace.value s (L.map (f.unop 0).op x)) =
            SSet.yonedaEquiv.symm (shapeSpace.value s x) ≫ H.map (f.unop 0).op :=
          (congrArg (fun y : (H.obj (op (l'.unop 0))).obj q => SSet.yonedaEquiv.symm y)
            (NatTrans.naturality_apply (s : L ⟶ H.flip.obj q) (f.unop 0).op x)).trans
              (SSet.yonedaEquiv_symm_comp _ _).symm
        exact congrArg (fun g => g.app r t) e }
  naturality q q' θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => NatTrans.ext (funext fun l => ?_)
    ext r ⟨x, t⟩
    exact congrArg (fun g => g.app r t)
      (SSet.yonedaEquiv_symm_naturality_left θ.unop (shapeSpace.value s x)).symm

/-- The map at a simplex that belongs to a map out of the space with discrete levels. -/
def valueAt {H : SimplicialObject SSet.{0}} {A : SSet.{0}}
    (φ : discreteSpace.obj L ⋙ tensorRight A ⟶ NUpleSimplicialSpace.ofSimplicial.obj H)
    {d : SimplexCategoryᵒᵖ} (x : L.obj d) : A ⟶ H.obj d :=
  lift (SSet.const (Y := discrete.obj (L.obj d)) x) (𝟙 A) ≫ φ.app (op fun _ => d.unop)

/-- The maps at the simplices are natural. -/
theorem valueAt_map {H : SimplicialObject SSet.{0}} {A : SSet.{0}}
    (φ : discreteSpace.obj L ⋙ tensorRight A ⟶ NUpleSimplicialSpace.ofSimplicial.obj H)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : L.obj d) :
    valueAt φ (L.map θ x) = valueAt φ x ≫ H.map θ := by
  have h := φ.naturality (Quiver.Hom.op fun _ => θ.unop :
    (op fun _ => d.unop : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ => d'.unop)
  refine Eq.trans ?_ (congrArg (lift (SSet.const (Y := discrete.obj (L.obj d)) x) (𝟙 A) ≫ ·) h)
  rfl

/-- A map out of the space with discrete levels is a compatible family of maps, one for every
simplex. -/
instance isIso_shapeToMaps (L : SSet.{0}) (H : SimplicialObject SSet.{0}) :
    IsIso (shapeToMaps L H) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun q => (isIso_iff_bijective _).2 ⟨fun s t h => ?_,
    fun φ => ?_⟩
  · refine shapeSpace.hom_ext fun d x => SSet.yonedaEquiv.symm.injective ?_
    have e := congrArg (fun φ : discreteSpace.obj L ⋙ tensorRight (SSet.stdSimplex.obj q.unop) ⟶
      NUpleSimplicialSpace.ofSimplicial.obj H => valueAt φ x) h
    exact e
  · let s : L ⟶ H.flip.obj q :=
      { app := fun d => ↾fun x => (SSet.yonedaEquiv (valueAt φ x) : (H.obj d).obj q)
        naturality := fun d d' θ => by
          ext x
          exact (congrArg SSet.yonedaEquiv (valueAt_map φ θ x)).trans (SSet.yonedaEquiv_comp _ _) }
    refine ⟨s, NatTrans.ext (funext fun l => discrete_tensor_hom_ext fun x => ?_)⟩
    obtain ⟨d, rfl⟩ : ∃ d, l = op fun _ => d := ⟨l.unop 0, Opposite.unop_injective
      (funext fun j => congrArg l.unop (Subsingleton.elim j 0))⟩
    exact SSet.yonedaEquiv.symm_apply_apply (valueAt φ x)

end HigherFusion.QuasicategoryDiagrams
