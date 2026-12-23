import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.HigherFusion.Condensation.Shape
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve

/-!
# Strict arrows and triangles of an n-uple simplicial space

A point of the level `(1, 0, …, 0)` with prescribed ends is a strict morphism between them, and a
point of the level `(2, 0, …, 0)` a strict triangle.  A map out of a suspension gives a map into
the strict morphisms between the images of its two objects.

## Main definitions and results

* `HigherFusion.Condensation.strictArrow`, `strictTriangle`.
* `HigherFusion.Condensation.suspensionHom`: the map into strict morphisms.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Simplices objectSimplex homSubcomplex identity face)

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A point of the level `(m, 0, …, 0)` as a simplex in the first direction. -/
def strictLevel (X : NUpleSimplicialSpace.{u} (n + 1)) (m : ℕ)
    (σ : (X.obj (op (firstIndex n ⦋m⦌))) _⦋0⦌) : Simplices X m :=
  (((sliceIso X).inv.app (op ⦋m⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) σ

/-- The faces of a point of the level `(m + 1, 0, …, 0)`. -/
theorem face_strictLevel {m : ℕ} (i : Fin (m + 2))
    (σ : (X.obj (op (firstIndex n ⦋m + 1⦌))) _⦋0⦌) :
    face i (strictLevel X (m + 1) σ) =
      strictLevel X m ((X.map (firstHom n (SimplexCategory.δ i)).op).app (op ⦋0⦌) σ) :=
  (congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) σ)
    ((sliceIso X).inv.naturality (SimplexCategory.δ i).op)).symm

/-- The map to the zero multi-index followed by a vertex is the constant map in the first
entry. -/
theorem toZero_comp_firstVertex (n : ℕ) {a : SimplexCategory} (v : Fin (a.len + 1)) :
    toZero (firstIndex n ⦋0⦌) ≫ firstVertex n v =
      firstHom n (SimplexCategory.const ⦋0⦌ a v) := by
  funext i
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- An end of a point of the level `(1, 0, …, 0)` over an object is that object in the slice. -/
theorem slice_map_strictLevel_eq_objectSimplex {σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌}
    {x : X.Obj} {v : Fin 2}
    (h : (X.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌) σ = x) :
    (((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op (zeroIndex n))).app (op ⦋0⦌) (strictLevel X 1 σ) =
      objectSimplex x (zeroIndex n) := by
  refine ((congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) σ)
    ((sliceIso X).inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm).trans ?_
  change (X.map _).app (op ⦋0⦌) ((X.map (firstHom n (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op).app
    (op ⦋0⦌) σ) = (X.map _).app (op ⦋0⦌) x
  rw [← toZero_comp_firstVertex, op_comp, X.map_comp, ← h]
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) _ = _
  rw [← X.map_comp]
  congr 4

/-- A point of the level `(1, 0, …, 0)` as a strict morphism between its ends. -/
def strictArrow (σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌) {a b : X.Obj}
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = b) :
    (Canon.MultiSimplicialSpace.Hom a b).Object :=
  ⟨strictLevel X 1 σ, by
    refine ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩,
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩⟩
    · refine (Functor.map_id_apply _ _ _).trans
        ((slice_map_strictLevel_eq_objectSimplex h₀).symm.trans ?_)
      rw [← SimplexCategory.δ_one_eq_const]
      rfl
    · refine (Functor.map_id_apply _ _ _).trans
        ((slice_map_strictLevel_eq_objectSimplex h₁).symm.trans ?_)
      rw [← SimplexCategory.δ_zero_eq_const]
      rfl⟩

/-- The degenerate arrow of an object is the identity morphism. -/
theorem strictArrow_toZero (x : X.Obj)
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌)
      ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x) = x)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌)
      ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x) = x) :
    strictArrow ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x) h₀ h₁ = identity x := by
  refine Subtype.ext ?_
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = (X.map _).app (op ⦋0⦌) x
  rw [← X.map_comp]
  congr 4

/-- A vertex of a face of a point of the level `(2, 0, …, 0)`. -/
theorem map_firstVertex_firstHom (σ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌) {x : X.Obj}
    (i : Fin 3) (v : Fin 2) {w : Fin 3} (hw : i.succAbove v = w)
    (h : (X.map (firstVertex n (a := ⦋2⦌) w).op).app (op ⦋0⦌) σ = x) :
    (X.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌)
      ((X.map (firstHom n (SimplexCategory.δ i)).op).app (op ⦋0⦌) σ) = x := by
  refine Eq.trans ?_ h
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) σ = _
  rw [← X.map_comp, ← op_comp, firstVertex_comp_firstHom, ← hw]
  rfl

/-- The long side of a point of the level `(2, 0, …, 0)`, as a strict morphism. -/
def strictLongSide (σ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌) {a c : X.Obj}
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) σ = c) :
    (Canon.MultiSimplicialSpace.Hom a c).Object :=
  strictArrow _ (map_firstVertex_firstHom σ 1 0 rfl h₀) (map_firstVertex_firstHom σ 1 1 rfl h₂)

/-- A point of the level `(2, 0, …, 0)` as a strict triangle. -/
def strictTriangle (σ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌) {a b c : X.Obj}
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) σ = b)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) σ = c) : (triSpace a b c).Obj :=
  triObj (strictLevel X 2 σ)
    (f := strictArrow _ (map_firstVertex_firstHom σ 2 0 rfl h₀)
      (map_firstVertex_firstHom σ 2 1 rfl h₁))
    (g := strictArrow _ (map_firstVertex_firstHom σ 0 0 rfl h₁)
      (map_firstVertex_firstHom σ 0 1 rfl h₂))
    (h := strictLongSide σ h₀ h₂)
    ⟨face_strictLevel 2 σ, face_strictLevel 0 σ, face_strictLevel 1 σ⟩

/-- The composite arrow of a strict triangle is its long side. -/
theorem objMap_compComposite_strictTriangle (σ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    {a b c : X.Obj}
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) σ = a)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) σ = b)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) σ = c) :
    objMap (X.compComposite a b c) (objMap (triTo a b c) (strictTriangle σ h₀ h₁ h₂)) =
      objMap (homTo X a c) (strictLongSide σ h₀ h₂) :=
  (congrArg (fun g => objMap g (strictTriangle σ h₀ h₁ h₂)) (triTo_comp_compComposite a b c)).trans
    (congrArg (objMap (homTo X a c)) (objMap_triFace₁_triObj _ _))

variable {P : NUpleSimplicialSpace.{u} n}

/-- An end of the arrows in the image of a suspension is constant at the image of the object. -/
theorem suspensionEdge_comp_end (f : suspension.obj P ⟶ X) (v : Fin 2) {a : X.Obj}
    (h : objMap f (suspensionPt P v) = a) (k : Fin n → SimplexCategory) :
    (suspensionEdge P ≫ (curryMap f).app (op ⦋1⦌) ≫ (sliceIso X).inv.app (op ⦋1⦌) ≫
        (Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op k) =
      (toTerminal P).app (op k) ≫ SSet.const (objectSimplex a k) := by
  have e : suspensionEdge P ≫
      (suspension.obj P).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
        toTerminal P ≫ (suspension.obj P).objPoint (suspensionPt P v) := by
    fin_cases v
    · simpa using congrArg (· ≫ fst _ _) (suspensionEdge_ends P)
    · simpa using congrArg (· ≫ snd _ _) (suspensionEdge_ends P)
  rw [← (sliceIso X).inv.naturality, ← (curryMap f).naturality_assoc, ← Category.assoc
      (suspensionEdge P), e,
    Category.assoc, ← Category.assoc ((suspension.obj P).objPoint _), objPoint_comp_curryMap, h]
  refine congrArg ((toTerminal P).app (op k) ≫ ·) ?_
  rw [NatTrans.comp_app, ← const_objectSimplex_comp_sliceIso, Category.assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, NatTrans.id_app]
  exact Category.comp_id _

/-- The map into strict morphisms given by a map out of a suspension. -/
def suspensionHom (f : suspension.obj P ⟶ X) {a b : X.Obj}
    (h₀ : objMap f (suspensionPt P 0) = a) (h₁ : objMap f (suspensionPt P 1) = b) :
    P ⟶ Canon.MultiSimplicialSpace.Hom a b :=
  liftHom (suspensionEdge P ≫ (curryMap f).app (op ⦋1⦌) ≫ (sliceIso X).inv.app (op ⦋1⦌)) a b
    fun k m σ => by
      refine ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
          ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩,
        (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩⟩
      · have h := congrArg (fun t => t.app m σ) (suspensionEdge_comp_end f 0 h₀ k.unop)
        rw [← SimplexCategory.δ_one_eq_const] at h
        exact h.symm
      · have h := congrArg (fun t => t.app m σ) (suspensionEdge_comp_end f 1 h₁ k.unop)
        rw [← SimplexCategory.δ_zero_eq_const] at h
        exact h.symm

end HigherFusion.Condensation
