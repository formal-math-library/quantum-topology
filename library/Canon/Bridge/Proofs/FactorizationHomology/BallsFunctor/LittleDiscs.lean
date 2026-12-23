import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.BallsInBalls
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Pointwise
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs

/-!
# Little discs as families of balls

A tuple of discs goes to the family of as many copies of the ball, and a family of rectilinear
embeddings to the family of affine maps of balls with their paths of scalar matrices.  This is a
strict simplicial functor from little discs to families of pieces.

## Main definitions and results

* `Canon.RectilinearFamily.toBalls_comp`: the morphisms of balls compose.
* `Canon.LittleDiscs.toFrFam`, `Canon.LittleDiscs.toFrOp`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
open FactorizationHomology (FrFam Piece Emb1)

noncomputable section

namespace Canon

variable {n : ℕ}

namespace RectilinearFamily

variable {X Y Z : SegalGamma} {l : ℕ}

theorem toBalls_of_none (f : RectilinearFamily n X Y l) (s : TopologicalSimplex l) {i : Fin X.card}
    (h : f.map.toFun i = none) : (f.toBalls s).1 i = Sum.inl PUnit.unit := by
  change FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) (f.map.toFun i) _ = _
  rw [h]
  rfl

theorem toBalls_of_some (f : RectilinearFamily n X Y l) (s : TopologicalSimplex l) {i : Fin X.card}
    {j : Fin Y.card} (h : f.map.toFun i = some j) :
    (f.toBalls s).1 i = Sum.inr ⟨j, Emb1.ballAffine (f.ballMap i j h s)⟩ := by
  change FrFam.Slot.ofOption (Y := SegalGamma.balls n Y) (f.map.toFun i) _ = _
  rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (Y := SegalGamma.balls n Y) (f.ballEmb_eq i s j h)

theorem index_toBalls (f : RectilinearFamily n X Y l) (s : TopologicalSimplex l) :
    FrFam.Hom.index (f.toBalls s) = f.map.toFun :=
  funext fun i ↦ FrFam.Slot.index_ofOption _ _ fun j h ↦ by
    rw [f.ballEmb_eq i s j h]
    exact Option.some_ne_none _

theorem toBalls_id (X : SegalGamma) (s : TopologicalSimplex l) :
    (id n X l).toBalls s = 𝟙 (SegalGamma.balls n X) :=
  Subtype.ext (funext fun i ↦ ((id n X l).toBalls_of_some s (j := i) rfl).trans
    (congrArg (fun e ↦ (Sum.inr ⟨i, e⟩ :
      FrFam.Slot ((SegalGamma.balls n X).piece i) (SegalGamma.balls n X))) Emb1.ballAffine_id))

theorem toBalls_comp (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (s : TopologicalSimplex l) : (f.comp g).toBalls s = f.toBalls s ≫ g.toBalls s := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [FrFam.comp_val]
  rcases hi : f.map.toFun i with - | j
  · rw [f.toBalls_of_none s hi, FrFam.Slot.comp_inl]
    refine toBalls_of_none _ s ?_
    show (f.map.toFun i).bind g.map.toFun = none
    rw [hi]
    rfl
  have hm : (f.comp g).map.toFun i = g.map.toFun j := by
    show (f.map.toFun i).bind g.map.toFun = _
    rw [hi]
    rfl
  rw [f.toBalls_of_some s hi]
  rcases hj : g.map.toFun j with - | c
  · exact ((f.comp g).toBalls_of_none s (hm.trans hj)).trans (FrFam.Slot.comp_inr_inl
      (Y := SegalGamma.balls n Y) (Z := SegalGamma.balls n Z) _ j _
      (g.toBalls_of_none s hj)).symm
  · refine ((f.comp g).toBalls_of_some s (hm.trans hj)).trans (Eq.trans ?_
      (FrFam.Slot.comp_inr_inr (Y := SegalGamma.balls n Y) (Z := SegalGamma.balls n Z) _ j _
        (g.toBalls_of_some s hj)).symm)
    refine congrArg (fun e ↦ (Sum.inr ⟨c, e⟩ :
      FrFam.Slot ((SegalGamma.balls n X).piece i) (SegalGamma.balls n Z)))
      (Emb1.ballAffine_comp _ _ _ ?_ ?_).symm
    · simp [ballMap, comp, compCentre, hi, hj]
    · simp [ballMap, comp, compRadius, hi, hj]

end RectilinearFamily

namespace LittleDiscs

/-- The continuous family of morphisms of families of balls of a simplex of little discs. -/
def frFamMap {X Y : LittleDiscs n} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L) :
    C(stdSimplex ℝ (Fin (L.unop.len + 1)),
      FrFam.of (fun _ : Fin ((projection n).obj X).card ↦
        (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n)) ⟶
      FrFam.of.{0} (fun _ : Fin ((projection n).obj Y).card ↦
        (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n))) :=
  ⟨RectilinearFamily.toBalls f, RectilinearFamily.continuous_toBalls f⟩

/-- Little discs as families of balls, a strict simplicial functor. -/
def toFrFam (n : ℕ) : EnrichedFunctor SSet.{0} (LittleDiscs n) (FrFam.{0} n) :=
  FrFam.pointwiseFunctor (fun X : LittleDiscs n ↦ FrFam.of fun _ : Fin ((projection n).obj X).card ↦
      (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n))
    frFamMap (fun _ _ _ ↦ rfl) (fun X _ t ↦ RectilinearFamily.toBalls_id X.index t)
    (fun f g t ↦ RectilinearFamily.toBalls_comp f g t)

theorem toFrFam_simplexMap {X Y : LittleDiscs n} {L : SimplexCategoryᵒᵖ}
    (f : (X ⟶[SSet.{0}] Y).obj L) (t : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    FrFam.simplexMap (((toFrFam n).map X Y).app L f) t = RectilinearFamily.toBalls f t :=
  DFunLike.congr_fun (FrFam.pointwiseFunctor_simplexMap
    (fun X : LittleDiscs n ↦ FrFam.of fun _ : Fin ((projection n).obj X).card ↦
      (Sum.inr (FactorizationHomology.FramedManifold.ball n) : Piece n))
    frFamMap (fun _ _ _ ↦ rfl) (fun X _ t ↦ RectilinearFamily.toBalls_id X.index t)
    (fun f g t ↦ RectilinearFamily.toBalls_comp f g t) f) t

/-- Little discs in the operad of framed manifolds. -/
def toFrOp (n : ℕ) : nerve n ⟶ FactorizationHomology.FrOp.{0} n :=
  FactorizationHomology.FrOp.nerveMapOf (toFrFam n)

end LittleDiscs

end Canon
