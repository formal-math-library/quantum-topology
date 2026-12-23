/-
Lines with ends exactly at a point, read through the pins of pairs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideComparison
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EdgePins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.MovingEnds

/-!
# Constant pins of lifted arrows

A line of the hom space at a point whose ends are exactly the point, read through the pins of
pairs, is the constant family of pins at the edge the line names.

## Main results

* `FusionFieldTheory.Handles.lift_pairPins`: the pins of a lifted line.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (objMark pairPins)
open FusionFieldTheory.CosliceTwo (constantPins)
open CartesianMonoidalCategory (lift toUnit)

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {x : X.Obj} {K : SSet.{0}}
  {z : K ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex (n + 1)))} {b : K ⟶ Δ[0]}
  (hz : z ≫ X.ends.app (op (zeroIndex (n + 1))) =
    b ≫ (lift (X.objPoint x) (X.objPoint x)).app (op (zeroIndex (n + 1))))

/-- The pins of pairs of a line with ends exactly at a point are constant. -/
theorem lift_pairPins (σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
    (hσ : σ = hoPullback.lift hz) (e : K ⟶ ((X.cells 1) _⦋1⦌).obj (op ⦋0⦌))
    (he : z ≫ (X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      (Dualizable.placeInv X (op ⦋1⦌)).app (op ⦋0⦌) = e)
    (he' : ∀ v : Fin 2,
      e ≫ ((X.cells 1).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) =
        SSet.const (degeneratePoint (op ⦋0⦌) (objMark X x))) :
    σ ≫ objLevel _ ≫ (pairPins X x x).app (op ⦋0⦌) = pinFamily (constantPins e _ he') := by
  subst hσ he
  dsimp only [pairPins, objLevel, homSpace, hoPullbackFunctor, hoPullbackFunctor.map]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (hoPullback.lift_map hz _ _ _ _ _))).trans ?_
  refine (hoPullback.lift_map _ _ _ _ _ _).trans ?_
  unfold pinFamily
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.lift_fst, hoPullback.mk_fst]
    exact Category.assoc _ _ _
  · rw [hoPullback.lift_snd, hoPullback.mk_snd]
    refine vertexPower.hom_ext fun v : Fin 2 ↦ ?_
    fin_cases v <;>
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _))
  · rw [hoPullback.lift_path, hoPullback.mk_path]
    rw [← Category.assoc, pathSpace.const, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ((CartesianMonoidalCategory.whiskerLeft_snd _ _).trans
      (vertexPower.hom_ext fun v : Fin 2 ↦ ?_))
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)).trans (SSet.comp_const _ _)
    exact (congrArg (_ ≫ ·) rfl).trans ((Category.assoc _ _ _).trans (he' v))

end FusionFieldTheory.Handles
