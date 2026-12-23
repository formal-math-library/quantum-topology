import Canon.Bordism.Higher.Framed
import Canon.Lemmas.HigherCat.ZigzagDuals

/-!
# Tuples of framed bordisms as points of simplicial spaces

A tuple of one-dimensional framed bordisms with `k + 1` intervals is a point of the level `k` of a
simplicial space. Its faces select intervals, and the maps of `Γ` unite entries of the tuple.

## Main definitions and results

* `AdditionalLemmas.FramedCurves.cell`: the point.
* `AdditionalLemmas.FramedCurves.isZigzag_cell`: a zigzag of framed bordisms, in terms of tuples.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.FramedCurves

/-- The identity between the two names of an index with one entry. -/
def indexHom (k : ℕ) : (consFunctor 0).obj (⦋k⦌, zeroIndex 0) ⟶ fun _ => ⦋k⦌ :=
  Fin.cases (𝟙 _) fun i => i.elim0

theorem consFunctor_map_comp_indexHom {k k' : ℕ} (g : ⦋k⦌ ⟶ ⦋k'⦌) :
    (consFunctor 0).map (X := (⦋k⦌, zeroIndex 0)) (Y := (⦋k'⦌, zeroIndex 0)) (g, 𝟙 _) ≫
      indexHom k' = indexHom k ≫ fun _ => g := by
  refine funext fun i => ?_
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact (Category.comp_id g).trans (Category.id_comp g).symm

/-- Tuples of one-dimensional framed bordisms with `k + 1` intervals. -/
abbrev FrTuple (m k l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 m
    (fun _ => k) l

variable {m m' k k' : ℕ}

/-- A tuple of framed bordisms as a point of the simplicial space of tuples. -/
def cell (a : FrTuple m k 0) :
    (NUpleSimplicialSpace.zeroSlice (n := 0) ((PBordFrGamma 1 1).obj m) _⦋k⦌) _⦋0⦌ :=
  (((PBordFrGamma 1 1).obj m).map (indexHom k).op).app (op ⦋0⦌) a

/-- The faces of a tuple select intervals. -/
theorem zeroSlice_map_cell (g : ⦋k⦌ ⟶ ⦋k'⦌) (a : FrTuple m k' 0) :
    ((NUpleSimplicialSpace.zeroSlice (n := 0) ((PBordFrGamma 1 1).obj m)).map g.op).app (op ⦋0⦌)
      (cell a) = cell (a.reindex fun _ => g.toOrderHom) := by
  have h := congrArg (fun f : (consFunctor 0).obj (⦋k⦌, zeroIndex 0) ⟶ fun _ => ⦋k'⦌ =>
    (((PBordFrGamma 1 1).obj m).map f.op).app (op ⦋0⦌) a) (consFunctor_map_comp_indexHom g)
  simp only [op_comp, Functor.map_comp] at h
  exact h

/-- The maps of `Γ` unite entries of a tuple. -/
theorem push_cell (d : @Quiver.Hom SegalGamma _ m m') (a : FrTuple m k 0) :
    push (X := (PBordFrGamma 1 1).obj m) (Y := (PBordFrGamma 1 1).obj m')
      ((PBordFrGamma 1 1).map d) (cell a) = cell (a.gamma d.hom.toFun) :=
  congrArg (fun f => f.app (op ⦋0⦌) a) (((PBordFrGamma 1 1).map d).naturality (indexHom k).op)

/-- A tuple of objects as a point of the simplicial space is the object itself. -/
theorem objZero_eq_cell (a : FrTuple m 0 0) :
    NUpleSimplicialSpace.objZero (n := 0) ((PBordFrGamma 1 1).obj m) a = cell a := by
  have h : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) = indexHom 0 :=
    funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))
  exact congrArg (fun f : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ zeroIndex 1 =>
    (((PBordFrGamma 1 1).obj m).map f.op).app (op ⦋0⦌) a) h

/-- The empty bordism comes from the value at `⟨0⟩`. -/
theorem exists_cell_eq_push {a : FrTuple 1 k 0} (h : a.1.2 = fun _ => ∅) :
    ∃ e, cell a = push (X := (PBordFrGamma 1 1).obj (0 : ℕ)) (Y := (PBordFrGamma 1 1).obj (1 : ℕ))
      ((PBordFrGamma 1 1).map gammaFromZero) e := by
  refine ⟨cell (a.gamma (gammaToZero 1).hom.toFun), ?_⟩
  rw [push_cell]
  refine congrArg cell (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
  rw [h]
  exact (Set.iUnion_of_empty _).symm

/-- A framed bordism is joined by paths to one with equal intervals. -/
def IsCylinder (a : FrTuple 1 1 0) : Prop :=
  ∃ b : FrTuple 1 0 0,
    SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) a =
      SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌))
        (b.reindex fun _ => OrderHom.const _ 0)

theorem IsCylinder.isStrand {a : FrTuple 1 1 0} (h : IsCylinder a) : IsStrand _ (cell a) := by
  obtain ⟨b, h⟩ := h
  refine ⟨cell b, (congrArg (SSet.mapπ₀ (((PBordFrGamma 1 1).obj (1 : ℕ)).map
    (indexHom 1).op)) h).trans (congrArg SSet.π₀.mk ?_)⟩
  refine Eq.trans ?_ (zeroSlice_map_cell (SimplexCategory.σ 0) b).symm
  have e : (OrderHom.const (Fin (1 + 1)) 0 : Fin (1 + 1) →o Fin (0 + 1)) =
      (SimplexCategory.σ (0 : Fin 1)).toOrderHom :=
    OrderHom.ext _ _ (funext fun _ => (Fin.fin_one_eq_zero _).symm)
  exact congrArg (fun c : Fin (1 + 1) →o Fin (0 + 1) => cell (b.reindex fun _ => c)) e

/-- **Zigzags of framed bordisms.** Two pairs of bordisms form a zigzag if the entry `i` of the
first and the other entry of the second are cylinders, the remaining entries begin and end at the
empty manifold, and the two unions are the halves of a bordism that is a cylinder. -/
theorem isZigzag_cell {w : FrTuple m 0 0} {u v : @Quiver.Hom SegalGamma _ m (2 : ℕ)} {i : Fin 2}
    {f g : FrTuple 2 1 0} (t : FrTuple 1 2 0)
    (hf : (f.reindex fun _ => OrderHom.const _ 1) = w.gamma u.hom.toFun)
    (hg : (g.reindex fun _ => OrderHom.const _ 0) = w.gamma v.hom.toFun)
    (cf : IsCylinder (f.gamma (SegalGamma.segalMorphism 2 i).hom.toFun))
    (cg : IsCylinder (g.gamma (SegalGamma.segalMorphism 2 i.rev).hom.toFun))
    (ht₂ : (t.reindex fun _ => (SimplexCategory.δ 2).toOrderHom) = f.gamma gammaFold.hom.toFun)
    (ht₀ : (t.reindex fun _ => (SimplexCategory.δ 0).toOrderHom) = g.gamma gammaFold.hom.toFun)
    (ht₁ : IsCylinder (t.reindex fun _ => (SimplexCategory.δ 1).toOrderHom))
    (ef : ((f.gamma (SegalGamma.segalMorphism 2 i.rev).hom.toFun).reindex (k' := fun _ => 0)
      fun _ => OrderHom.const _ 0).1.2 = fun _ => ∅)
    (eg : ((g.gamma (SegalGamma.segalMorphism 2 i).hom.toFun).reindex (k' := fun _ => 0)
      fun _ => OrderHom.const _ 1).1.2 = fun _ => ∅) :
    IsZigzag (PBordFrGamma 1 1) (cell w) u v i (cell f) (cell g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (zeroSlice_map_cell _ f).trans ((congrArg cell hf).trans (push_cell u w).symm)
  · exact (zeroSlice_map_cell _ g).trans ((congrArg cell hg).trans (push_cell v w).symm)
  · rw [push_cell]
    exact cf.isStrand
  · rw [push_cell]
    exact cg.isStrand
  · refine ⟨cell t, ?_, ?_, ?_⟩
    · exact (zeroSlice_map_cell _ t).trans ((congrArg cell ht₂).trans (push_cell _ f).symm)
    · exact (zeroSlice_map_cell _ t).trans ((congrArg cell ht₀).trans (push_cell _ g).symm)
    · exact (congrArg (IsStrand _) (zeroSlice_map_cell _ t)).mpr ht₁.isStrand
  · rw [push_cell]
    exact (exists_cell_eq_push ef).imp fun _ he => (zeroSlice_map_cell _ _).trans he
  · rw [push_cell]
    exact (exists_cell_eq_push eg).imp fun _ he => (zeroSlice_map_cell _ _).trans he

end AdditionalLemmas.FramedCurves
