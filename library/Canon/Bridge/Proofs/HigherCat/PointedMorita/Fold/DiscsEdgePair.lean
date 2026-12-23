import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Faces

/-!
# The points before the fold

When all vertices lie in the lower set no cell is on the fold, so the points are the pairs of
edges in two copies, one for each sign: a map onto the cells at `⟨2⟩` whose composite with the
fold of `⟨2⟩` onto `⟨1⟩` is the folding of the points onto the edges.

## Main definitions

* `Canon.FoldGrid.sideTag`, `Canon.FoldGrid.signFold`
* `Canon.FoldGrid.copyLabel`, `Canon.FoldGrid.edgeLabel`, `Canon.FoldGrid.pairLabel`

## Main results

* `Canon.FoldGrid.pairLabel_comp_signFold`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Canon.FoldGrid

open Planar

/-- The copy of a sign: the first for the positive one. -/
def sideTag (b : Bool) : SegalGamma.mk 1 ⟶ SegalGamma.mk 2 :=
  ⟨fun _ ↦ some (cond b (0 : Fin 2) (1 : Fin 2))⟩

/-- The fold of the two copies. -/
def signFold : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := ⟨fun _ ↦ some (0 : Fin 1)⟩

section

variable {C : Type} [SmallCategory C] (K : C ⥤ FoldGrid) (G : C ⥤ SegalGamma)
  (e : ∀ c, (K.obj c).Cell → Fin (G.obj c).card)
  (he : ∀ {c d : C} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) = (G.map g).toFun (e c q))
  (hK : ∀ c (q : (K.obj c).Cell), q.1 ∈ (K.obj c).inner)

/-- Points of cells off the fold onto two copies of their edges, by their signs. -/
def signedPointsTo :
    K ⋙ count ⟶ ((Functor.const C).obj (SegalGamma.mk 2)).prod' G ⋙ SegalGamma.smash where
  app c := ⟨fun i ↦ some (finProdFinEquiv (cond ((K.obj c).index.symm i).1.2 (0 : Fin 2)
    (1 : Fin 2), e c ((K.obj c).index.symm i).1.1))⟩
  naturality c d g := SegalGamma.Hom.ext (funext fun i ↦ by
    obtain ⟨p, rfl⟩ := (K.obj c).index.surjective i
    show ((pointMap (K.map g) ((K.obj c).index.symm ((K.obj c).index p))).map
        (K.obj d).index).bind (fun j ↦ some (finProdFinEquiv (cond ((K.obj d).index.symm j).1.2
          (0 : Fin 2) (1 : Fin 2), e d ((K.obj d).index.symm j).1.1))) =
      (fun u : Fin 2 × Fin (G.obj c).card ↦ (some u.1).bind fun v ↦
        ((G.map g).toFun u.2).map fun w ↦ finProdFinEquiv (v, w))
          (finProdFinEquiv.symm (finProdFinEquiv (cond ((K.obj c).index.symm
            ((K.obj c).index p)).1.2 (0 : Fin 2) (1 : Fin 2),
              e c ((K.obj c).index.symm ((K.obj c).index p)).1.1)))
    simp only [Equiv.symm_apply_apply, Option.bind_some, ← he, pointMap, Option.map_map]
    cases (K.map g).toFun p.1.1 with
    | none => rfl
    | some t => simp [hK d t])

theorem signedPointsTo_comp_signFold (c : C) :
    (signedPointsTo K G e he hK).app c ≫ SegalGamma.smash.map
        ((signFold, 𝟙 (G.obj c)) : (SegalGamma.mk 2, G.obj c) ⟶ (SegalGamma.mk 1, G.obj c)) =
      (pointsTo K G e he).app c ≫ SegalGamma.oneSmashInv _ := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show (fun u : Fin 2 × Fin (G.obj c).card ↦ (signFold.toFun u.1).bind fun v ↦
      (some u.2).map fun w ↦ finProdFinEquiv (v, w))
        (finProdFinEquiv.symm (finProdFinEquiv (cond ((K.obj c).index.symm i).1.2
          (0 : Fin 2) (1 : Fin 2), e c ((K.obj c).index.symm i).1.1))) =
    some (Fin.cast _ (e c ((K.obj c).index.symm i).1.1))
  simp only [Equiv.symm_apply_apply]
  exact congrArg some (Fin.ext (by simp))

end

variable {k : MultiSimplex 2} (U : LowerSet (∀ i, Fin ((k i).len + 1)))

/-- Points sent to pairs of edges, on one copy of them. -/
def copyLabel {K : (Over k)ᵒᵖ ⥤ FoldGrid}
    (η : K ⋙ count ⟶ (Over.forget k).op ⋙ SegalGamma.ofSimplices 2) :
    K ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 1) 2 where
  app c := η.app c ≫ SegalGamma.oneSmashInv _
  naturality c c' f := by
    have key : ∀ {X Y : SegalGamma} (g : X ⟶ Y), SegalGamma.oneSmashInv X ≫
        SegalGamma.smash.map ((𝟙 (SegalGamma.mk 1), g) :
          (SegalGamma.mk 1, X) ⟶ (SegalGamma.mk 1, Y)) = g ≫ SegalGamma.oneSmashInv Y :=
      fun {X Y} g ↦ by
        refine (Category.comp_id _).symm.trans ?_
        rw [← SegalGamma.oneSmash_inv Y, Category.assoc, ← Category.assoc (SegalGamma.smash.map _),
          SegalGamma.oneSmash_naturality, ← Category.assoc, ← Category.assoc,
          SegalGamma.oneSmashInv_oneSmash, Category.id_comp]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ SegalGamma.oneSmashInv _) (η.naturality f))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (η.app c ≫ ·)
      (key ((SegalGamma.ofSimplices 2).map ((Over.forget k).op.map f))).symm).trans
        (Category.assoc _ _ _).symm)

/-- The folding of the points onto one copy of the pairs of edges. -/
def edgeLabel : ofLower U ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 1) 2 :=
  copyLabel (foldEdges U)

theorem mem_inner_of_forall (hU : ∀ x, x ∈ U) (c : (Over k)ᵒᵖ) (q : ((ofLower U).obj c).Cell) :
    q.1 ∈ ((ofLower U).obj c).inner :=
  (mem_inner_iff (q : (lowerGrid U c.unop).Cell)).2 (hU _)

variable (hU : ∀ x, x ∈ U)

/-- The points onto two copies of the pairs of edges, by their signs. -/
def pairLabel : ofLower U ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 2) 2 :=
  signedPointsTo (ofLower U) ((Over.forget k).op ⋙ SegalGamma.ofSimplices 2) (fun _ ↦ cellEdge)
    (fun g q ↦ map_lowerMap U g q) (mem_inner_of_forall U hU)

/-- **The fold of the two copies folds the points onto their edges.** -/
theorem pairLabel_comp_signFold (c : (Over k)ᵒᵖ) :
    (pairLabel U hU).app c ≫ levelPush signFold c.unop.left = (edgeLabel U).app c := by
  refine Eq.trans ?_ (signedPointsTo_comp_signFold (ofLower U)
    ((Over.forget k).op ⋙ SegalGamma.ofSimplices 2) (fun _ ↦ cellEdge)
    (fun g q ↦ map_lowerMap U g q) (mem_inner_of_forall U hU) c)
  rw [levelPush, CategoryTheory.Functor.map_id]
  rfl

end Canon.FoldGrid
