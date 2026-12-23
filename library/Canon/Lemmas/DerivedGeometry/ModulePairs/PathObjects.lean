import Canon.Lemmas.DerivedGeometry.ModulePairs.Simplices
import Canon.Lemmas.InfinityCat.PathObjects.Basic

/-!
# Path objects of semifree pairs

Over a ring that contains the rational numbers the semifree resolutions of the forms with values in
a pair are functorial path objects of the simplicial category of semifree pairs.

## Main definitions

* `DerivedGeometry.pairs.pathObjects k`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry.pairs

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The resolution of the forms on a simplex with values in a pair. -/
noncomputable abbrev pathObject (Y : SemifreePair k) (m : SimplexCategoryᵒᵖ) : SemifreePair k :=
  (ModulePair.resolution k).obj (Y.level m)

/-- The simplex of maps from the resolved forms to the pair. -/
noncomputable def eval (Y : SemifreePair k) (m : SimplexCategoryᵒᵖ) :
    (sHom (C := (pairs k).Obj) (pathObject Y m) Y).obj m :=
  (exists_simplex (X := pathObject Y m) (Y := Y) (Y.level m).resolutionMap).choose

theorem toLevel_simplexMap_eval (Y : SemifreePair k) (m : SimplexCategoryᵒᵖ) :
    (pathObject Y m).toLevel m ≫ simplexMap (eval Y m) = (Y.level m).resolutionMap :=
  (exists_simplex (X := pathObject Y m) (Y := Y) (Y.level m).resolutionMap).choose_spec

variable {Y Z : SemifreePair k} {m m' : SimplexCategoryᵒᵖ}

/-- The simplex of maps from the resolved forms, after a map of resolutions. -/
theorem toLevel_simplexMap_constSimplex_eval (v : Y.level m ⟶ Z.level m') :
    (pathObject Y m).toLevel m' ≫ simplexMap (sComp (constSimplex
        ((SemifreePair.toPairs k).map ((ModulePair.resolution k).map v)) m') (eval Z m')) =
      (Y.level m).resolutionMap ≫ v := by
  refine (congrArg (_ ≫ ·) (simplexMap_sComp _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ simplexMap (eval Z m')) (toLevel_simplexMap_constSimplex
    ((ModulePair.resolution k).map v) m')).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (toLevel_simplexMap_eval Z m')).trans
    (ModulePair.resolutionMap_naturality v)

/-- The simplex of maps from the resolved forms, restricted and followed by a simplex of maps. -/
theorem toLevel_simplexMap_map_eval (θ : m ⟶ m') (y : (sHom (C := (pairs k).Obj) Y Z).obj m') :
    (pathObject Y m).toLevel m' ≫ simplexMap (sComp ((sHom _ _).map θ (eval Y m)) y) =
      (Y.level m).resolutionMap ≫ Y.levelMap θ ≫ simplexMap y := by
  refine (congrArg (_ ≫ ·) (simplexMap_sComp _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine Eq.trans (congrArg (· ≫ simplexMap y) ?_) (Category.assoc _ _ _)
  refine (congrArg (· ≫ _) ((pathObject Y m).toLevel_levelMap θ).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (levelMap_simplexMap θ (eval Y m))).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toLevel_simplexMap_eval Y m))

variable (k) in
/-- The resolved forms with values in a pair, as functorial path objects. -/
noncomputable def pathObjects : PathObjects (pairs k).Obj where
  obj Y m := pathObject Y (op m)
  ev Y m := eval Y (op m)
  map {Y _ _ _} θ y := (SemifreePair.toPairs k).map ((ModulePair.resolution k).map
    (SemifreePair.levelMap Y θ.op ≫ simplexMap y))
  map_id Y m := by
    have h : SemifreePair.levelMap Y (𝟙 m).op ≫ simplexMap (sId Y (op m)) = 𝟙 _ :=
      (congrArg₂ (· ≫ ·) ((SemifreePair.forms Y).map_id (op m)) simplexMap_sId).trans
        (Category.comp_id _)
    refine (congrArg (fun f => (SemifreePair.toPairs k).map ((ModulePair.resolution k).map f))
      h).trans ?_
    exact (ModulePair.resolution k ⋙ SemifreePair.toPairs k).map_id _
  map_comp {X Y Z m m' m''} θ x θ' y := by
    have h : SemifreePair.levelMap X (θ' ≫ θ).op ≫
          simplexMap (sComp ((sHom X Y).map θ'.op x) y) =
        (SemifreePair.levelMap X θ.op ≫ simplexMap x) ≫
          SemifreePair.levelMap Y θ'.op ≫ simplexMap y := by
      refine (congrArg₂ (· ≫ ·) ((SemifreePair.forms X).map_comp θ.op θ'.op)
        (simplexMap_sComp _ _)).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (SemifreePair.levelMap X θ.op ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ simplexMap y) (levelMap_simplexMap θ'.op x)).trans (Category.assoc _ _ _)
    refine (congrArg (fun f => (SemifreePair.toPairs k).map ((ModulePair.resolution k).map f))
      h).trans ?_
    exact (ModulePair.resolution k ⋙ SemifreePair.toPairs k).map_comp _ _
  map_ev θ y := simplex_ext ((toLevel_simplexMap_constSimplex_eval _).trans
    (toLevel_simplexMap_map_eval θ.op y).symm)

end DerivedGeometry.pairs
