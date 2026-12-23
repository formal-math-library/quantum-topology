/-
One map for every movie in two or more colours, and loops of arcs that it forgets.
-/
import Canon.FoamCategories.Ball.Proofs.ApartExchange
import Canon.FoamCategories.Ball.Proofs.ApartInterchange
import Canon.FoamCategories.Ball.Proofs.ApartTwinDrawings
import Canon.FoamCategories.Ball.Proofs.Insertions.HasCyclicInsertions
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.RimSteps
import Canon.FoamCategories.Ball.Proofs.MixedTriples
import Canon.FoamCategories.Ball.Proofs.MorseGenerators
import Canon.FoamCategories.Ball.Proofs.OuterPassing
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge
import Canon.FoamCategories.Ball.Proofs.RoundMoves.RoundMoveDrawings
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Staged
import Canon.FoamCategories.Ball.Proofs.TangleAlgebra.Algebra
import Canon.FoamCategories.Ball.Proofs.TopInputs
import Canon.FoamCategories.Ball.Proofs.Transport.Enlarged
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedModelsArcs
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveModel
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard
import Canon.Lemmas.FloerLinks.Sweep.Proofs.ClosureLoops

/-!
# Maps of movies in two or more colours

Everything that one map for every movie needs is proved for two or more colours, and so is what
the loops of plane arcs in a ball and of turned arcs need.

## Main results

* `FloerLinks.TwoColours.hasOneMovieMap`: one map for every movie.
* `FloerLinks.TwoColours.hasBallLoops`: the functors of link maps forget loops of plane arcs.
* `FloerLinks.TwoColours.hasTurnedArcs`: and those of turned arcs.
-/

noncomputable section

open FoamCat

namespace FloerLinks.TwoColours

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- A model of the third move, both transports and equivalences at mixed triple points. -/
private theorem moves_and_transports (hN : 2 ≤ N) :
    (∃ S S' c r, MovePlacement.IsMoveModel N S S' c r ∧ IsMoveShape S (roundDisc c r) 0 3 3 ∧
      MovePlacement.HasTriangleType S (roundDisc c r) 0 true true true) ∧
    LocalMaps.HasSelfTransport N ∧ LocalMaps.HasTransport N ∧
      LocalMaps.HasMixedTripleEquivs N := by
  have hpos : 0 < N := zero_lt_two.trans_le hN
  have htri := ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hL : LocalMaps.HasLocalComparisons N := LocalMaps.hasLocalComparisons hN
  have hTr : LocalMaps.HasTransport N := LocalMaps.hasTransport hN hC hT hL
  exact ⟨htri, LocalMaps.hasSelfTransport hN hC hT hL, hTr, LocalMaps.hasMixedTripleEquivs
    (MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hpos htri))
    (LocalMaps.hasMovePowers hN) hC hL LocalMaps.hasAdaptedDrawings hT
    (LocalMaps.hasMissedRigidity hpos) hTr⟩

variable {k : Type} [CommRing k]

/-- **One map for every movie in two or more colours.** -/
theorem hasOneMovieMap (hN : 2 ≤ N) : Ball.HasOneMovieMap N k := by
  obtain ⟨htri, hST, hTr, hmix⟩ := moves_and_transports hN
  exact TopInputs.hasOneMovieMap (zero_lt_two.trans_le hN) htri (LocalMaps.hasLocalComparisons hN)
    (LocalMaps.hasTangleAlgebra N) hST (LocalMaps.hasInterchange LocalMaps.hasApartExchange) hTr
    (LocalMaps.hasMovePowers hN) hmix LocalMaps.hasCyclicInsertions (LocalMaps.hasOuterPassing N)
    (LocalMaps.hasRoundMovePowers hN) (LocalMaps.hasRoundMoveDrawings N)
    (LocalMaps.hasMorseGenerators hN)
    (LocalMaps.hasApartInterchange LocalMaps.hasApartExchange) LocalMaps.hasApartTwinDrawings
    (LocalMaps.hasComparisonPowers hN) (LocalMaps.hasSidedGenerators hN)
    (EventValues.hasMorseDecomposition hN)

/-- **The functors of link maps forget loops of plane arcs in a ball.** -/
theorem hasBallLoops (hN : 2 ≤ N) (hl : Ball.HasLinkMaps N k) (n : ℕ) :
    SphereLoops.HasBallLoops (Ball.linkFunctor hl n) := by
  obtain ⟨htri, hST, hTr, hmix⟩ := moves_and_transports hN
  exact TopInputs.hasBallLoops (zero_lt_two.trans_le hN) htri (LocalMaps.hasLocalComparisons hN)
    (LocalMaps.hasTangleAlgebra N) hST (LocalMaps.hasInterchange LocalMaps.hasApartExchange) hTr
    (LocalMaps.hasMovePowers hN) hmix LocalMaps.hasCyclicInsertions (LocalMaps.hasOuterPassing N)
    (LocalMaps.hasRoundMovePowers hN) (LocalMaps.hasRoundMoveDrawings N)
    (LocalMaps.hasMorseGenerators hN)
    (LocalMaps.hasApartInterchange LocalMaps.hasApartExchange) LocalMaps.hasApartTwinDrawings
    (LocalMaps.hasComparisonPowers hN) (LocalMaps.hasSidedGenerators hN)
    (EventValues.hasMorseDecomposition hN) hl n

/-- **The functors of link maps forget loops of turned arcs**, by the staged loops of closed
braids. -/
theorem hasTurnedArcs (hN : 2 ≤ N) (hl : Ball.HasLinkMaps N k) (n : ℕ) :
    SphereLoops.HasTurnedArcs (Ball.linkFunctor hl n) :=
  SphereLoops.hasTurnedArcs_of_models (Sweep.hasTurnedModels_of_stagedLoops
    (one_le_two.trans hN) (hasOneMovieMap hN) hl (Sweep.hasStagedLoops hN n))

end FloerLinks.TwoColours

end
