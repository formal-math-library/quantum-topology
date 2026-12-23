/-
All that the functor on linked balls needs, from one map for every movie and turned arcs.
-/
import Canon.FoamCategories.Ball.Proofs.Assembly
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Assembly
import Canon.Lemmas.FloerLinks.Ball.FullTurn
import Canon.Lemmas.FloerLinks.Ball.Proofs.RespectsComposites
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleLoops
import Canon.Lemmas.FloerLinks.BallCoordinates.HasCoordinates

/-!
# What the functor on linked balls needs

The maps of links in space do not depend on the point at infinity, on full turns or on the
coordinates chosen on a cobordism, and respect composites.

## Main results

* `FloerLinks.TopInputs.exists_ball_inputs`: all that the functor on linked balls needs.
-/

noncomputable section

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

namespace FloerLinks.TopInputs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **All that the functor on linked balls needs**, from one map for every movie and turned
arcs. -/
theorem exists_ball_inputs {N : ℕ} {k : Type} [Field k] (hN : 2 ≤ N) (hM : Ball.HasOneMovieMap N k)
    (hArcs : ∀ n, SphereLoops.HasTurnedArcs (Ball.linkFunctor (BallAssembly.hasLinkMaps hM) n)) :
    (∀ n, Lasagna.SphereBlind (Ball.linkFunctor (BallAssembly.hasLinkMaps hM) n)) ∧
      (∀ n, Lasagna.ForgetsTurns (Ball.linkFunctor (BallAssembly.hasLinkMaps hM) n)) ∧
      Ball.HasCoordinates ∧ Ball.IsCoordinateFree N k ∧ Ball.RespectsComposites N k := by
  have hL := BallAssembly.hasLinkMaps hM
  have hS : ∀ n, Lasagna.SphereBlind (Ball.linkFunctor hL n) := fun n =>
    SphereLoops.sphereBlind_of_turnedArcs (hArcs n)
  have hT := fun n => Ball.forgetsTurns_linkFunctor hM hL n
  have hind := Ball.isPathIndependent_of_blind hL hS hT
  have hK := Ball.hasCoordinates
  exact ⟨hS, hT, hK, Ball.isCoordinateFree hN hL Ball.hasChartPaths hind hS hT,
    Ball.respectsComposites hL Ball.hasChartPaths hind hK
      (Ball.respectsEquivalence_of_isCoordinateFree
        (Ball.isCoordinateFree hN hL Ball.hasChartPaths hind hS hT))⟩

end FloerLinks.TopInputs

end
