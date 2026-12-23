/-
Simplicial spaces of families of cells with equations between their faces.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Systems of cells

Let `Z` be a diagram on `J` of diagrams of simplicial sets, and let `x` be an object of its value at
`o`. A system names cells of given types in `J`, equations between faces of two of them, and faces
that are degenerate images of `x`. The families of cells of `Z` that satisfy these equations are
again a diagram of simplicial sets, and a map to it is a family of maps that satisfy the equations.

## Main definitions

* `AdditionalLemmas.CircleCore.CellSystem`: the cells and the equations.
* `AdditionalLemmas.CircleCore.CellSystem.space`: the families of cells that satisfy the equations, with
  their members `CellSystem.proj` and the maps `CellSystem.lift` to them.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
open scoped Prod

namespace AdditionalLemmas.CircleCore

/-- Cells with equations between their faces, and with faces that are degenerate images of an object
of type `o`. -/
structure CellSystem (J : Type*) [Category* J] (o : J) where
  /-- The names of the cells. -/
  ι : Type
  /-- The types of the cells. -/
  c : ι → J
  /-- The names of the equations between two cells. -/
  κ : Type
  /-- The first cell of an equation. -/
  s : κ → ι
  /-- The second cell of an equation. -/
  t : κ → ι
  /-- The type of the common face. -/
  d : κ → J
  /-- The face of the first cell. -/
  f : ∀ k, c (s k) ⟶ d k
  /-- The face of the second cell. -/
  g : ∀ k, c (t k) ⟶ d k
  /-- The names of the equations with the fixed object. -/
  μ : Type
  /-- The cell of such an equation. -/
  r : μ → ι
  /-- The type of its face. -/
  e : μ → J
  /-- The face. -/
  p : ∀ m, c (r m) ⟶ e m
  /-- The degenerate image. -/
  q : ∀ m, o ⟶ e m

namespace CellSystem

variable {J : Type*} [Category* J] {o : J} (S : CellSystem J o) {E : Type*} [Category* E]
  (Z : J ⥤ E ⥤ SSet.{u}) (x : (Functor.const E).obj (Δ[0] : SSet.{u}) ⟶ Z.obj o)

/-- The families of cells of `Z` that satisfy the equations. -/
def space : E ⥤ SSet.{u} where
  obj e :=
    { obj l := {v : ∀ i, ((Z.obj (S.c i)).obj e).obj l //
        (∀ k, ((Z.map (S.f k)).app e).app l (v (S.s k)) =
          ((Z.map (S.g k)).app e).app l (v (S.t k))) ∧
        ∀ m, ((Z.map (S.p m)).app e).app l (v (S.r m)) =
          (((toPoint (Z.obj (S.c (S.r m))) ≫ x ≫ Z.map (S.q m)).app e).app l (v (S.r m)))}
      map θ := ↾fun v => ⟨fun i => ((Z.obj (S.c i)).obj e).map θ (v.1 i), fun k =>
        (NatTrans.naturality_apply ((Z.map (S.f k)).app e) θ _).trans
          ((congrArg (((Z.obj (S.d k)).obj e).map θ) (v.2.1 k)).trans
            (NatTrans.naturality_apply ((Z.map (S.g k)).app e) θ _).symm), fun m =>
        (NatTrans.naturality_apply ((Z.map (S.p m)).app e) θ _).trans
          ((congrArg (((Z.obj (S.e m)).obj e).map θ) (v.2.2 m)).trans
            (NatTrans.naturality_apply ((toPoint _ ≫ x ≫ Z.map (S.q m)).app e) θ _).symm)⟩
      map_id l := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (funext fun i =>
        Functor.map_id_apply _ _ _)
      map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (funext fun i =>
        Functor.map_comp_apply _ _ _ _) }
  map f :=
    { app l := ↾fun v => ⟨fun i => ((Z.obj (S.c i)).map f).app l (v.1 i), fun k =>
        (congrArg (fun q => q.app l (v.1 (S.s k))) ((Z.map (S.f k)).naturality f)).trans
          ((congrArg (((Z.obj (S.d k)).map f).app l) (v.2.1 k)).trans
            (congrArg (fun q => q.app l (v.1 (S.t k))) ((Z.map (S.g k)).naturality f)).symm),
        fun m => (congrArg (fun q => q.app l (v.1 (S.r m))) ((Z.map (S.p m)).naturality f)).trans
          ((congrArg (((Z.obj (S.e m)).map f).app l) (v.2.2 m)).trans
            (congrArg (fun q => q.app l (v.1 (S.r m)))
              ((toPoint _ ≫ x ≫ Z.map (S.q m)).naturality f)).symm)⟩
      naturality l l' θ := by
        ext v i
        exact NatTrans.naturality_apply ((Z.obj (S.c i)).map f) θ (v.1 i) }
  map_id e := by
    ext l v i
    exact congrArg (fun q => q.app l (v.1 i)) ((Z.obj (S.c i)).map_id e)
  map_comp f g := by
    ext l v i
    exact congrArg (fun q => q.app l (v.1 i)) ((Z.obj (S.c i)).map_comp f g)

/-- One of the cells. -/
def proj (i : S.ι) : S.space Z x ⟶ Z.obj (S.c i) where
  app e := { app l := ↾fun v => v.1 i }

variable {S Z x}

theorem hom_ext {Y : E ⥤ SSet.{u}} {f g : Y ⟶ S.space Z x}
    (h : ∀ i, f ≫ S.proj Z x i = g ≫ S.proj Z x i) : f = g := by
  ext e l y
  exact Subtype.ext (funext fun i => congrArg (fun q => (q.app e).app l y) (h i))

theorem condition (k : S.κ) :
    S.proj Z x (S.s k) ≫ Z.map (S.f k) = S.proj Z x (S.t k) ≫ Z.map (S.g k) := by
  ext e l v
  exact v.2.1 k

theorem condition_const (m : S.μ) :
    S.proj Z x (S.r m) ≫ Z.map (S.p m) = toPoint _ ≫ x ≫ Z.map (S.q m) := by
  ext e l v
  exact v.2.2 m

/-- A family of maps that satisfies the equations. -/
def lift {Y : E ⥤ SSet.{u}} (v : ∀ i, Y ⟶ Z.obj (S.c i))
    (h : ∀ k, v (S.s k) ≫ Z.map (S.f k) = v (S.t k) ≫ Z.map (S.g k))
    (h' : ∀ m, v (S.r m) ≫ Z.map (S.p m) = toPoint _ ≫ x ≫ Z.map (S.q m)) : Y ⟶ S.space Z x where
  app e :=
    { app l := ↾fun y => ⟨fun i => ((v i).app e).app l y, fun k =>
        congrArg (fun q => (q.app e).app l y) (h k), fun m =>
        congrArg (fun q => (q.app e).app l y) (h' m)⟩
      naturality l l' θ := by
        ext y
        refine Subtype.ext (funext fun i => ?_)
        exact NatTrans.naturality_apply ((v i).app e) θ y }
  naturality e e' f := by
    ext l y
    refine Subtype.ext (funext fun i => ?_)
    exact congrArg (fun q => q.app l y) ((v i).naturality f)

end CellSystem

/-- Cells with any number of columns and given labels and steps, with equations between their faces.
In its labels a cell `i` has a place `ξ i` for an object `x`, or none, and its lines in the first
direction are degenerate images of `x` put in there, as are the faces `p m`. -/
structure ColumnSystem where
  /-- The names of the cells. -/
  ι : Type
  /-- Their labels and steps. -/
  c : ι → SegalGamma × SimplexCategoryᵒᵖ
  /-- The place of the object. -/
  ξ : ∀ i, @Quiver.Hom SegalGamma _ (1 : ℕ) (c i).1
  /-- The names of the equations between two cells. -/
  κ : Type
  /-- The first cell of an equation. -/
  s : κ → ι
  /-- The second cell of an equation. -/
  t : κ → ι
  /-- The type of the common face. -/
  d : κ → SegalGamma × SimplexCategoryᵒᵖ
  /-- The face of the first cell. -/
  f : ∀ k, c (s k) ⟶ d k
  /-- The face of the second cell. -/
  g : ∀ k, c (t k) ⟶ d k
  /-- The names of the degenerate faces. -/
  μ : Type
  /-- The cell of such a face. -/
  r : μ → ι
  /-- The type of the face. -/
  e : μ → SegalGamma × SimplexCategoryᵒᵖ
  /-- The face. -/
  p : ∀ m, c (r m) ⟶ e m

namespace ColumnSystem

/-- The system of cells with `a` columns. -/
def toCellSystem (S : ColumnSystem) (a : SimplexCategory) :
    CellSystem (SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ((1 : ℕ), op ⦋0⦌, op ⦋0⦌) where
  ι := S.ι
  c i := ((S.c i).1, op a, (S.c i).2)
  κ := S.κ
  s := S.s
  t := S.t
  d k := ((S.d k).1, op a, (S.d k).2)
  f k := (S.f k).1 ×ₘ 𝟙 _ ×ₘ (S.f k).2
  g k := (S.g k).1 ×ₘ 𝟙 _ ×ₘ (S.g k).2
  μ := S.μ ⊕ S.ι × (⦋0⦌ ⟶ a)
  r := Sum.elim S.r Prod.fst
  e := Sum.elim (fun m => ((S.e m).1, op a, (S.e m).2)) fun i => ((S.c i.1).1, op ⦋0⦌, (S.c i.1).2)
  p := Sum.rec (fun m => (S.p m).1 ×ₘ 𝟙 _ ×ₘ (S.p m).2) fun i => 𝟙 _ ×ₘ i.2.op ×ₘ 𝟙 _
  q := Sum.rec
    (fun m => (S.ξ (S.r m) ≫ (S.p m).1) ×ₘ (SimplexCategory.const _ _ 0).op ×ₘ
      (SimplexCategory.const _ _ 0).op)
    fun i => S.ξ i.1 ×ₘ 𝟙 _ ×ₘ (SimplexCategory.const _ _ 0).op

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- The degenerate images of an object, as a map from the point. -/
def gridPoint (x : (R.obj (1 : ℕ)).Obj) :
    (Functor.const _).obj (Δ[0] : SSet.{u}) ⟶ (grids R).obj ((1 : ℕ), op ⦋0⦌, op ⦋0⦌) where
  app M := SSet.const (((R.obj (1 : ℕ)).map (toZero _).op).app (op ⦋0⦌) x)
  naturality M M' φ := by
    let ψ := ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
      ((consFunctor n).map (Prod.mkHom (𝟙 ⦋0⦌) φ.unop)))).op
    have h : (toZero _).op ≫ ψ = (toZero _).op := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    exact (Category.id_comp _).trans (Eq.trans (congrArg (fun t => SSet.const (t.app (op ⦋0⦌) x))
      ((congrArg (R.obj (1 : ℕ)).map h).symm.trans ((R.obj (1 : ℕ)).map_comp _ _)))
        (SSet.const_comp _ ((R.obj (1 : ℕ)).map ψ)).symm)

/-- The families of cells with `a` columns that satisfy the equations. -/
abbrev space (S : ColumnSystem) (x : (R.obj (1 : ℕ)).Obj) (a : SimplexCategory) :
    NUpleSimplicialSpace.{u} n :=
  (S.toCellSystem a).space (grids R) (gridPoint x)

end ColumnSystem

end AdditionalLemmas.CircleCore
