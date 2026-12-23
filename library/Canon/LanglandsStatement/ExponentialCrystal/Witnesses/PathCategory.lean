import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Path
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameEdges

/-!
# Points of the line and exponentials of their displacements

The points of the affine line over semifree algebras form a simplicial category: a simplex of maps
is one of maps of algebras with a path of exponentials of the displacement of the point.

## Main definitions and results

* `LanglandsStatement.CyclePoint k`: the simplicial category.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve

namespace LanglandsStatement

variable (k : Type u) [CommRing k]

/-- A semifree algebra with a cycle of degree zero. -/
structure CyclePoint : Type (u + 1) where
  /-- The algebra. -/
  alg : (semifreeAlgebras k).Obj
  /-- The cycle. -/
  cycle : zeroCycles alg.1

variable {k}

namespace CyclePoint

variable {X Y Z : CyclePoint k} {d d' : SimplexCategoryᵒᵖ}

/-- The displacement of the points along a simplex of maps of algebras. -/
def shift (X Y : CyclePoint k) (F : (sHom X.alg Y.alg).obj d) :
    zeroCycles ((tensorForms Y.alg.1).obj d) :=
  zeroCyclesMap (mapsUnderFormsEquiv X.alg.1 Y.alg.1 d F) X.cycle -
    zeroCyclesMap (constants Y.alg.1 d) Y.cycle

/-- The component of a simplex of maps at the simplex itself. -/
abbrev component (F : (sHom X.alg Y.alg).obj d) :
    (tensorForms X.alg.1).obj d ⟶ (tensorForms Y.alg.1).obj d :=
  F.1.app d (𝟙 d)

theorem shift_map (θ : d ⟶ d') (F : (sHom X.alg Y.alg).obj d) :
    shift X Y ((sHom X.alg Y.alg).map θ F) =
      zeroCyclesMap ((tensorForms Y.alg.1).map θ) (shift X Y F) := by
  refine Eq.trans ?_ (map_sub _ _ _).symm
  refine congrArg₂ (· - ·) ?_ ?_
  · exact congrArg (fun φ => zeroCyclesMap φ X.cycle) (mapsUnderFormsEquiv_map θ F)
  · exact congrArg (fun φ => zeroCyclesMap φ Y.cycle) (constants_map (R := Y.alg.1) θ).symm

theorem shift_id (X : CyclePoint k) (d : SimplexCategoryᵒᵖ) : shift X X (sId X.alg d) = 0 := by
  exact sub_eq_zero.2 (congrArg (fun φ => zeroCyclesMap φ X.cycle)
    (Category.comp_id (constants X.alg.1 d)))

theorem shift_comp (F : (sHom X.alg Y.alg).obj d) (G : (sHom Y.alg Z.alg).obj d) :
    shift X Z (sComp F G) = zeroCyclesMap (component G) (shift X Y F) + shift Y Z G := by
  have h : zeroCyclesMap (component G) (shift X Y F) =
      zeroCyclesMap (mapsUnderFormsEquiv X.alg.1 Z.alg.1 d (sComp F G)) X.cycle -
        zeroCyclesMap (mapsUnderFormsEquiv Y.alg.1 Z.alg.1 d G) Y.cycle := by
    refine (map_sub _ _ _).trans (congrArg (· - _) ?_)
    exact congrArg (fun φ => zeroCyclesMap φ X.cycle) (mapsUnderFormsEquiv_sComp F G).symm
  rw [h]
  exact (sub_add_sub_cancel _ _ _).symm

/-- A simplex of maps of algebras with a path of exponentials of the displacement. -/
abbrev PathSimplex (X Y : CyclePoint k) (d : SimplexCategoryᵒᵖ) : Type u :=
  {q : (sHom X.alg Y.alg).obj d × PathRing ((tensorForms Y.alg.1).obj d) //
    IsExpPath (shift X Y q.1) q.2}

/-- The simplicial set of these. -/
def paths (X Y : CyclePoint k) : SSet.{u} where
  obj d := PathSimplex X Y d
  map θ := ↾fun q => ⟨((sHom X.alg Y.alg).map θ q.1.1, pathMap ((tensorForms Y.alg.1).map θ) q.1.2),
    shift_map θ q.1.1 ▸ q.2.map _⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
      (Functor.map_id_apply (sHom X.alg Y.alg) d q.1.1) ?_)
    exact (congrArg (fun φ => pathMap φ q.1.2) ((tensorForms Y.alg.1).map_id d)).trans
      (pathMap_id _ _)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
      (Functor.map_comp_apply (sHom X.alg Y.alg) θ θ' q.1.1) ?_)
    exact (congrArg (fun φ => pathMap φ q.1.2) ((tensorForms Y.alg.1).map_comp θ θ')).trans
      (pathMap_comp _ _ _)

/-- The identity, with the constant path. -/
def idPath (X : CyclePoint k) (d : SimplexCategoryᵒᵖ) : (paths X X).obj d :=
  ⟨(sId X.alg d, 1), shift_id X d ▸ IsExpPath.one⟩

/-- The composite, with the product of the paths. -/
def compPath (p : (paths X Y).obj d) (q : (paths Y Z).obj d) : (paths X Z).obj d :=
  ⟨(sComp p.1.1 q.1.1, pathMap (component q.1.1) p.1.2 * q.1.2),
    shift_comp p.1.1 q.1.1 ▸ (p.2.map _).mul q.2⟩

theorem idPath_comp (p : (paths X Y).obj d) : compPath (idPath X d) p = p :=
  Subtype.ext (Prod.ext (sId_comp _) ((congrArg (· * _) (map_one _)).trans (one_mul _)))

theorem comp_idPath (p : (paths X Y).obj d) : compPath p (idPath Y d) = p :=
  Subtype.ext (Prod.ext (sComp_id _) ((mul_one _).trans (pathMap_id _ _)))

theorem compPath_assoc {W : CyclePoint k} (p : (paths W X).obj d) (q : (paths X Y).obj d)
    (r : (paths Y Z).obj d) : compPath (compPath p q) r = compPath p (compPath q r) := by
  refine Subtype.ext (Prod.ext (sComp_assoc _ _ _) ?_)
  refine (congrArg (· * _) (map_mul _ _ _)).trans ((mul_assoc _ _ _).trans (congrArg (· * _) ?_))
  exact (pathMap_comp _ _ _).symm

theorem compPath_map (θ : d ⟶ d') (p : (paths X Y).obj d) (q : (paths Y Z).obj d) :
    (paths X Z).map θ (compPath p q) = compPath ((paths X Y).map θ p) ((paths Y Z).map θ q) := by
  refine Subtype.ext (Prod.ext (sComp_map θ _ _) ?_)
  refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
  refine (pathMap_comp _ _ _).symm.trans (Eq.trans ?_ (pathMap_comp _ _ _))
  refine congrArg (fun φ => pathMap φ p.1.2) ?_
  refine (q.1.1.1.naturality θ (𝟙 d)).symm.trans ?_
  exact congrArg (fun t => (tensorForms Y.alg.1).map θ ≫ q.1.1.1.app d' t)
    ((Category.id_comp θ).trans (Category.comp_id θ).symm)

instance : EnrichedCategory SSet.{u} (CyclePoint k) where
  Hom := paths
  id X :=
    { app := fun d => ↾fun _ => idPath X d
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Prod.ext ?_ (map_one _).symm)
        exact NatTrans.naturality_apply (eId SSet X.alg) θ PUnit.unit }
  comp X Y Z :=
    { app := fun d => ↾fun p => compPath p.1 p.2
      naturality := fun d d' θ => by
        ext p
        exact (compPath_map θ p.1 p.2).symm }
  id_comp X Y := by
    ext d p
    exact idPath_comp p
  comp_id X Y := by
    ext d p
    exact comp_idPath p
  assoc W X Y Z := by
    ext d ⟨p, q, r⟩
    exact compPath_assoc p q r

end CyclePoint

end LanglandsStatement
