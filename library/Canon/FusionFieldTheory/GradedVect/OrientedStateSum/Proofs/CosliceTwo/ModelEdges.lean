import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsEdges

/-!
# Squares with a degenerate side in the replacements

A family of targets over grids maps to its replacements by levelwise weak equivalences, so squares
with a degenerate side which are composable pairs in the family are so in the replacements, whether
the degenerate side is at the end of the cell or at the end of the grid.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_modelEdges`
* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_modelEdges_flip`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
  (m : ℕ) (r : SimplexCategory) (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory))

/-- The replacements of a family over grids, read at two indices. -/
abbrev readModel : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  readGrid (G ⋙ modelFunctor ⋙ Functor.curry) m r L

/-- A family read at two indices maps to its replacements. -/
def readModelMap : readGrid G m r L ⟶ readModel G m r L where
  app s := Functor.whiskerLeft L.op (Codiagonal.toLevels (G.obj ((withFirst r).op.obj s)) m)
  naturality _ _ f := NatTrans.ext (funext fun b ↦
    (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
      (Functor.uncurry.map (G.map ((withFirst r).op.map f)))) (Index.mk m (L.obj b.unop))).symm)

/-- The comparison with the replacements is a weak equivalence. -/
theorem isWeakEquivalence_readModelMap (s b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((readModelMap G m r L).app s).app b) :=
  Codiagonal.isWeakEquivalence_toLevels (G.obj ((withFirst r).op.obj s)) m (L.op.obj b)

variable {G m r} {a : SimplexCategory} (hG : ∀ q, IsTarget (G.obj q))

include hG

/-- The family and its replacements are read in Kan complexes. -/
theorem kanComplex_readModel (s b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((readModel G m r L).obj s).obj b) :=
  Codiagonal.kanComplex_level (hG ((withFirst r).op.obj s)) _

/-- Squares with a degenerate side which are composable pairs in a family of targets are so in
their replacements. -/
theorem isHomotopyPullback_modelEdges
    (h : HasEdgesPullback (readGrid G m r (withFirst a))) :
    let side (s : SimplexCategory) (j : Fin 2) :=
      (levelEvalMap m (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (G.obj (op (pairIndex r s)))
    let along {s s' : SimplexCategory} (f : s' ⟶ s) (b : SimplexCategory) :=
      (levelEval m a b).map (G.map (pairHom (𝟙 r) f).op)
    IsHomotopyPullback
      (hoPullback.fst (side ⦋1⦌ 1) (along (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫ side ⦋1⦌ 0)
      (hoPullback.fst (side ⦋1⦌ 1) (along (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫
        along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋1⦌)
      (along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌) (side ⦋0⦌ 0) :=
  (hasEdgesPullback_iff_of_isWeakEquivalence
    (fun s b ↦ (hG ((withFirst r).op.obj s)).kan ((m : SegalGamma), (withFirst a).op.obj b))
    (kanComplex_readModel _ hG) (readModelMap G m r (withFirst a))
    (isWeakEquivalence_readModelMap G m r _)).1 h

/-- Squares with a degenerate side at the end of the grid which are composable pairs in a family
of targets are so in their replacements: they are the pairs of the side at the start of the grid
and the side at the end of the cell. -/
theorem isHomotopyPullback_modelEdges_flip
    (h : HasEdgesPullback (readGrid G m r (withFirst a)).flip) :
    let side (s : SimplexCategory) (j : Fin 2) :=
      (levelEvalMap m (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (G.obj (op (pairIndex r s)))
    let deg := (levelEvalMap m (𝟙 a) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app
      (G.obj (op (pairIndex r ⦋0⦌)))
    let along (j : Fin 2) (b : SimplexCategory) :=
      (levelEval m a b).map (G.map (pairHom (𝟙 r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op)
    IsHomotopyPullback (hoPullback.fst (along 1 ⦋1⦌) deg ≫ along 0 ⦋1⦌)
      (hoPullback.fst (along 1 ⦋1⦌) deg ≫ side ⦋1⦌ 1) (side ⦋0⦌ 1) (along 0 ⦋0⦌) :=
  (hasEdgesPullback_iff_of_isWeakEquivalence
    (fun b s ↦ (hG ((withFirst r).op.obj s)).kan ((m : SegalGamma), (withFirst a).op.obj b))
    (fun b s ↦ kanComplex_readModel _ hG s b)
    ((flipFunctor _ _ _).map (readModelMap G m r (withFirst a)))
    (fun b s ↦ isWeakEquivalence_readModelMap G m r _ s b)).1 h

end FusionFieldTheory.CosliceTwo
