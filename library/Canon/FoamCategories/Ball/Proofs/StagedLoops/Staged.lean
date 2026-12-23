/-
Staged loops of closed braids.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.DoubleBump
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Loops
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.NegativeStep
import Canon.FoamCategories.Ball.Proofs.StagedLoops.TriangleStep
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Assembly
import Canon.Lemmas.FloerLinks.Reidemeister.StandardMoves
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveModel
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard

/-!
# Staged loops of closed braids

Every closed braid is drawn at a rest.  At a turn the bumped step is a first move, at a critical
point a second one, at a positive double point a third one, and at a negative double point a pair
is made, passed by a positive third move and removed.  So every closed braid has a staged loop.

## Main results

* `FloerLinks.Sweep.hasStagedLoops`: **staged loops** in two or more colours.
-/

noncomputable section

open FoamCat Knot
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Staged loops of closed braids** in two or more colours. -/
theorem hasStagedLoops (hN : 2 ≤ N) (n : ℕ) : HasStagedLoops N n k :=
  have hmaps : MovePlacement.HasMoveMaps N :=
    MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle
      (zero_lt_two.trans_le hN)
      (ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1))
  hasStagedLoops_of hN hmaps
    fun {_ _ _ _ _ _ _ _ _} h {_} hσ {_ _} _ {_ _} hAT {_ _ _} hoff hd hl hT =>
      h.exists_bump_of_double
        (fun hj hl' hp hlt hpos _ => h.exists_bump_of_positive hN hσ hj hl' hp hlt hpos hAT)
        (fun hj hl' hp hlt hneg hT' =>
          h.exists_bump_of_negative hN hmaps hσ hAT hj hl' hp hlt hneg hT') hoff hd hl hT

end FloerLinks.Sweep
