/-
One map for every movie, from the statements on maps of moves, comparisons and rigidity.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.FoamCategories.Ball.Proofs.FlatEventValues
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.MorseLocal
import Canon.FoamCategories.Ball.Proofs.MovieCoreAssembly
import Canon.FoamCategories.Ball.Proofs.Rounding
import Canon.FoamCategories.Ball.Proofs.WindowValues
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.Steps
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.StepMaps

/-!
# One map for every movie, from its inputs

The column theory of tangle maps gives one map for every cobordism between drawn links once
drawings of one link are joined by maps, positive third moves and saddles have maps, tangle maps
compose and are rigid over the columns of events and windows.

## Main results

* `FloerLinks.CoreInputs.hasOneMovieMap`: one map for every movie.
-/

noncomputable section

open FoamCat Knot CategoryTheory

namespace FloerLinks.CoreInputs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- **One map for every movie**, from the statements that remain. -/
theorem hasOneMovieMap (hcyl : MovieExist.HasSameLinkMaps N k)
    (hpos : CyclicThird.HasPositiveStepMaps N k)
    (hsaddle : MovieExist.HasStepMaps N k .saddle)
    (hC : LocalMaps.HasComparisons N) (hL : LocalMaps.HasLocalComparisons N)
    (hA : LocalMaps.HasAdaptedDrawings) (hT : LocalMaps.HasTangleAlgebra N)
    (hR : LocalMaps.HasMissedRigidity N) (hTr : LocalMaps.HasTransport N)
    (hMG : LocalMaps.HasMorseGenerators N) (hMR : LocalMaps.HasMorseRigidity N)
    (hVG : LocalMaps.HasMoveGenerators N) (hVR : LocalMaps.HasWindowRigidity N)
    (hRP : LocalMaps.HasRoundMovePairs N) (hRR : LocalMaps.HasRoundMoveRigidity N)
    (hX : LocalMaps.HasTwinExtensions) (hO : LocalMaps.HasApartHeld N)
    (hW : LocalMaps.HasHeldRigidity N) (hF : LocalMaps.HasFlatEquality N)
    (hdec : EventValues.HasMorseDecomposition N k) :
    Ball.HasOneMovieMap N k := by
  have hd := LocalMaps.isLawfulData hC hL hA LocalMaps.hasCarriers hR
  have hc := LocalMaps.isLocalClosed hC hL hA hT LocalMaps.hasCarriers hR
  have he := LocalMaps.hasEventMaps hC hTr hMG hMR hVG hVR
  have hiso : MovieExist.HasStepMaps N k .isotopy :=
    PlanarStep.hasStepMaps_isotopy N k fun _ _ _ hP =>
      Picture.exists_drawnLink_of_isProjectionOf hP
  refine MovieCoreAssembly.hasOneMovieMap (Θ := EventValues.mapTheory N)
    (read := LocalMaps.read hC) hcyl (fun K hK => ?_) (ColumnRule.isLawful_theory hd)
    (fun _ _ _ hG => ColumnRule.hasSmallValues_theory hd he hG)
    (fun _ _ _ hG => ColumnRule.columnsAbsorb_theory hd hc hG)
    (LocalMaps.eq_of_windowStep hC hL hA hT hR he hX hO hW hF)
    (EventValues.hasEventValues hd he hc hL (LocalMaps.hasMoveLocal hC hTr hRP hRR)
      (EventValues.hasRounding N k) (EventValues.hasStableMap_flat hd hL
        (LocalMaps.hasMorseLocal hC hTr hMR) hdec))
  cases K
  case isotopy => exact absurd rfl hK
  case reidemeister =>
    exact CyclicThird.holdsOnSteps_reidemeister MovieExist.isStackClosed_hasMovieMap
      Picture.hasDrawnSlices hcyl hiso hpos
  case birth => exact MorseFlat.hasStepMaps_birth
  case death => exact MorseFlat.hasStepMaps_death
  case saddle => exact hsaddle

end FloerLinks.CoreInputs

end
