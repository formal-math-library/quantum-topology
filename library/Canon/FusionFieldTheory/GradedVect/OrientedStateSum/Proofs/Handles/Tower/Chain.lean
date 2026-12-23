/-
The morphisms between the levels of a chain of closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitEnds
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.NoAdjointGenerator

/-!
# Chains of closed cells

A cell with unit faces of `m` steps in the last direction has `m + 1` objects as vertices and a
morphism of the homotopy category from each to each later one, the class of the face between
them. They compose, so the long side is the composite of the steps.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_chainHoms`: **the objects and morphisms of a chain.**
* `FusionFieldTheory.Handles.Tower.exists_unitObject_of_empty`: a level without points is a unit.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.NoAdjointGenerator (toObj objZero_toObj objZero_objMap)

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {m : ℕ}

/-- A face of a chain in the last direction. -/
abbrev chainFace {K : SimplexCategory} (f : K ⟶ ⦋m⦌)
    (t : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌) :
    ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))))) _⦋0⦌ :=
  ((F.obj (1 : ℕ)).map (loopedMap f).op).app (op ⦋0⦌) t

/-- A vertex of a face of a simplicial space is the vertex at its image. -/
theorem map_const_map {X : SimplicialObject SSet.{w}} {K : SimplexCategory} (f : K ⟶ ⦋m⦌)
    (z : (X _⦋m⦌) _⦋0⦌) (i : Fin (K.len + 1)) :
    (X.map (SimplexCategory.const ⦋0⦌ K i).op).app (op ⦋0⦌) ((X.map f.op).app (op ⦋0⦌) z) =
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (f.toOrderHom i)).op).app (op ⦋0⦌) z := by
  simp only [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp]

/-- **The objects and morphisms of a chain.** The vertices of a chain are objects, the faces
between two of them morphisms, and these compose. -/
theorem exists_chainHoms
    (t : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t) :
    ∃ (x : Fin (m + 1) → (closedCells 2 (n := 1) F).Obj)
      (a : ∀ i j, i ≤ j → (hoCat.mk (x i) ⟶ hoCat.mk (x j))),
      (∀ i, ((closedCells 2 (n := 1) F).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) (loopedCell F ⦋m⦌ t h) =
        (closedCells 2 (n := 1) F).objZero (x i)) ∧
      (∀ i j (hij : i ≤ j), ∃ hs ht, a i j hij =
        loopedHom (chainFace (SimplexCategory.mkOfLe i j hij) t) (h.map_loopIndexMap _) hs ht) ∧
      ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
        a i j hij ≫ a j l hjl = a i l (hij.trans hjl) := by
  let Y := closedCells 2 (n := 1) F
  let x : Fin (m + 1) → Y.Obj := fun i => toObj Y
    ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) (loopedCell F ⦋m⦌ t h))
  have hx : ∀ i, (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌)
      (loopedCell F ⦋m⦌ t h) = Y.objZero (x i) := fun i => (objZero_toObj Y _).symm
  have hv : ∀ {K : SimplexCategory} (f : K ⟶ ⦋m⦌) (i : Fin (K.len + 1)),
      (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ K i).op).app (op ⦋0⦌)
        (loopedCell F K (chainFace f t) (h.map_loopIndexMap _)) =
      Y.objZero (x (f.toOrderHom i)) := fun f i => by
    rw [show loopedCell F _ (chainFace f t) (h.map_loopIndexMap _) =
      (Y.zeroSlice.map f.op).app (op ⦋0⦌) (loopedCell F ⦋m⦌ t h) from
        (loopedCell_map F f t h).symm, map_const_map]
    exact hx _
  refine ⟨x, fun i j hij => loopedHom (chainFace (SimplexCategory.mkOfLe i j hij) t)
    (h.map_loopIndexMap _) (hv (SimplexCategory.mkOfLe i j hij) 0)
    (hv (SimplexCategory.mkOfLe i j hij) 1), hx, fun i j hij => ⟨_, _, rfl⟩,
    fun i j l hij hjl => ?_⟩
  let d := SimplexCategory.mkOfLeComp i j l hij hjl
  have hd : ∀ (c : Fin 3) (a b : Fin (m + 1)) (hab : a ≤ b),
      SimplexCategory.δ c ≫ d = SimplexCategory.mkOfLe a b hab →
      ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ c)).op).app (op ⦋0⦌) (chainFace d t) =
        chainFace (SimplexCategory.mkOfLe a b hab) t := by
    intro c a b hab e
    rw [← e, chainFace, chainFace, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun f => ((F.obj (1 : ℕ)).map (Quiver.Hom.op f)).app (op ⦋0⦌) t)
      (by unfold loopedMap; rw [← loopIndexMap_comp, ← Functor.map_comp]; rfl)
  exact loopedHom_comp (h.map_loopIndexMap _) (hv d 0) (hv d 1) (hv d 2)
    (hd 0 j l hjl (by ext c; fin_cases c <;> rfl))
    (hd 1 i l (hij.trans hjl) (by ext c; fin_cases c <;> rfl))
    (hd 2 i j hij (by ext c; fin_cases c <;> rfl))
    _ _ _ _ _ _ _ _ _

/-- A vertex of a chain that is a cell of the unit part is a unit object. -/
theorem exists_unitObject_of_eq
    (t : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    (j : Fin (m + 1))
    (u : ((F.obj (0 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) _⦋0⦌)
    (he : chainFace (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) t =
      ((F.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) u) :
    ∃ d, ((closedCells 2 (n := 1) F).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op).app (op ⦋0⦌) (loopedCell F ⦋m⦌ t h) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d) := by
  refine ⟨toObj _ ((onesCells.ofCell 2 (n := 1) (F.obj (0 : ℕ))
    ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌) u), ?_⟩
  refine (loopedCell_map F _ t h).trans ?_
  symm
  refine ((objZero_objMap (W := onesCells 2 (n := 1) (F.obj (0 : ℕ)))
    (W' := closedCells 2 (n := 1) F) (closedCells.ofZero 2 (n := 1) F) _).symm.trans
    (congrArg _ (objZero_toObj _ _))).trans ?_
  refine (closedCells.ofZero_app_app 2 (n := 1) F _ _).trans ?_
  refine closedCells.ofCell_congr 2 (n := 1) F _ _ _ ?_
  exact (congrArg _ (congrArg (fun v => v.app (op ⦋0⦌) u)
    (onesCells.ofCell_toCell 2 (n := 1) (F.obj (0 : ℕ))
      ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))).trans he.symm

section Empty

open HigherBord

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A level of a chain of bordisms without points is a unit object. -/
theorem exists_unitObject_of_empty
    (t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    (j : Fin (m + 1))
    (he : (chainFace (F := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) t).1.2 0 = ∅) :
    ∃ d, ((closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op).app (op ⦋0⦌) (loopedCell _ ⦋m⦌ t h) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero
        (unitObject _ d) :=
  exists_unitObject_of_eq t h j (StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0 _)
    ((StableStrTuple.eq_empty_of_eq_empty _ he).trans (StableStrTuple.empty_gamma 3 _ _).symm)

end Empty

end FusionFieldTheory.Handles.Tower
