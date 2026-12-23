/-
One map for every movie, and the loops it forgets, from the inputs about local maps.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.ApartDrawings
import Canon.FoamCategories.Ball.Proofs.ApartHeld
import Canon.FoamCategories.Ball.Proofs.ApartPassing
import Canon.FoamCategories.Ball.Proofs.CoreInputs
import Canon.FoamCategories.Ball.Proofs.DiscLoops
import Canon.FoamCategories.Ball.Proofs.FlatEventValues
import Canon.FoamCategories.Ball.Proofs.FlatPowerLocality
import Canon.FoamCategories.Ball.Proofs.FlatRigidity
import Canon.FoamCategories.Ball.Proofs.FlatWindowValues
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Assembly
import Canon.FoamCategories.Ball.Proofs.HeldRigidity
import Canon.FoamCategories.Ball.Proofs.Insertions.HasInsertions
import Canon.FoamCategories.Ball.Proofs.LocalMapsMissed
import Canon.FoamCategories.Ball.Proofs.MorseRigidity
import Canon.FoamCategories.Ball.Proofs.NestedDrawings
import Canon.FoamCategories.Ball.Proofs.RenumberEquivs
import Canon.FoamCategories.Ball.Proofs.RigidCrossingless
import Canon.FoamCategories.Ball.Proofs.RigidCyclic
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs
import Canon.FoamCategories.Ball.Proofs.SmallMoves
import Canon.FoamCategories.Ball.Proofs.Spliced.Windows
import Canon.FoamCategories.Ball.Proofs.Straightenings
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.FoamCategories.Ball.Proofs.WindowRigidity
import Canon.FoamCategories.SweepAround.Proofs.LoopInputs
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.BallLoops
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleLoops
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleEvent
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Assembly
import Canon.Lemmas.FloerLinks.MoveStep.Proofs.ReidemeisterStep
import Canon.Lemmas.FloerLinks.Reidemeister.StandardMoves
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Assembly
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence

/-!
# The results on linked balls, from their open inputs

Everything that is proved is put in: what is left are the model of one third move, statements
about tangle maps and the columns of events and windows, and turned arcs.

## Main results

* `FloerLinks.TopInputs.hasOneMovieMap`: one map for every movie.
* `FloerLinks.TopInputs.sweepAround_map_id`: the loops of the sweep-around property give one.
-/

noncomputable section

open FoamCat Knot CategoryTheory
open scoped Manifold ContDiff

namespace FloerLinks.TopInputs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]
variable (hN : 0 < N)
  (htri : ∃ S S' c r, MovePlacement.IsMoveModel N S S' c r ∧
    IsMoveShape S (roundDisc c r) 0 3 3 ∧
    MovePlacement.HasTriangleType S (roundDisc c r) 0 true true true)
  (hL : LocalMaps.HasLocalComparisons N) (hT : LocalMaps.HasTangleAlgebra N)
  (hST : LocalMaps.HasSelfTransport N) (hIC : TangleMaps.HasInterchange N)
  (hTr : LocalMaps.HasTransport N) (hMP : LocalMaps.HasMovePowers N)
  (hmix : LocalMaps.HasMixedTripleEquivs N)
  (hcyc : LocalMaps.HasCyclicInsertions) (hOP : LocalMaps.HasOuterPassing N)
  (hPW : LocalMaps.HasRoundMovePowers N) (hRD : LocalMaps.HasRoundMoveDrawings N)
  (hMG : LocalMaps.HasMorseGenerators N)
  (hAI : LocalMaps.HasApartInterchange N) (hAT : LocalMaps.HasApartTwinDrawings)
  (hQ : LocalMaps.HasComparisonPowers N) (hSG : LocalMaps.HasSidedGenerators N)
  (hdec : EventValues.HasMorseDecomposition N k)

include hN htri hTr hMP hmix in
/-- Small columns about moves have equivalences, from the open statements. -/
theorem hasSmallMoveEquivs : LocalMaps.HasSmallMoveEquivs N :=
  LocalMaps.hasSmallMoveEquivs
    (MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hN htri)) hMP
    (TraceMatching.hasComparisons N) hTr hmix

include hN htri hL hT hTr hMP hmix in
/-- All small columns about moves have equivalences. -/
theorem hasMoveEquivs : LocalMaps.HasMoveEquivs N :=
  LocalMaps.hasMoveEquivs_of_hasSmallMoveEquivs (TraceMatching.hasComparisons N) hL
    LocalMaps.hasAdaptedDrawings hT (LocalMaps.hasMissedRigidity hN)
    (hasSmallMoveEquivs hN htri hTr hMP hmix)

include hN htri hL hT hTr hMP hmix hST hIC in
/-- Descending slices are rigid. -/
theorem isRigidSlice_of_descendingArcs {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ}
    (arcs : W.link.DescendingArcs c r n) : LocalMaps.IsRigidSlice N W c r :=
  LocalMaps.isRigidSlice_of_descendingArcs (TraceMatching.hasComparisons N) hL
    LocalMaps.hasAdaptedDrawings hT (LocalMaps.hasMissedRigidity hN) hST hIC
    (LocalMaps.hasRenumberEquivs N) LocalMaps.hasApartDrawings
    (hasMoveEquivs hN htri hL hT hTr hMP hmix) LocalMaps.hasInsertions LocalMaps.hasStraightenings
    LocalMaps.hasNestedDrawings (LocalMaps.hasCrossinglessRigidity hN) arcs

include hN htri hL hT hTr hMP hmix hST hIC hOP hAI hAT in
/-- Windows have generators and are rigid, also held. -/
theorem hasWindowInputs : LocalMaps.HasMoveGenerators N ∧ LocalMaps.HasWindowRigidity N ∧
    LocalMaps.HasHeldRigidity N :=
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hA : LocalMaps.HasAdaptedDrawings := LocalMaps.hasAdaptedDrawings
  have hR : LocalMaps.HasMissedRigidity N := LocalMaps.hasMissedRigidity hN
  ⟨LocalMaps.hasMoveGenerators_of_hasMoveEquivs hA (hasMoveEquivs hN htri hL hT hTr hMP hmix),
    LocalMaps.hasWindowRigidity hC hL hA hT hR (hasSmallMoveEquivs hN htri hTr hMP hmix)
      (isRigidSlice_of_descendingArcs hN htri hL hT hST hIC hTr hMP hmix),
    LocalMaps.hasHeldRigidity hC hL hA hT hR (hasMoveEquivs hN htri hL hT hTr hMP hmix)
      LocalMaps.hasSplicedWindows
      (isRigidSlice_of_descendingArcs hN htri hL hT hST hIC hTr hMP hmix)
      (LocalMaps.hasLayeredRigidity hC hL hA hT hR (hasMoveEquivs hN htri hL hT hTr hMP hmix) hN
        (LocalMaps.hasApartPassing hC hTr (LocalMaps.hasPowerLocality hN) hOP hAI hAT))⟩

include hN htri hL hT hTr hMP hmix hST hIC hcyc hOP hPW hRD hQ in
/-- Round moves have pairs and are rigid. -/
theorem hasRoundMoveInputs :
    LocalMaps.HasRoundMovePairs N ∧ LocalMaps.HasRoundMoveRigidity N :=
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  ⟨LocalMaps.hasRoundMovePairs hC hQ hT hOP hPW hRD,
    LocalMaps.hasRoundMoveRigidity hT (LocalMaps.hasRoundMoveEquivs hC hQ hT hOP hPW hRD)
      (isRigidSlice_of_descendingArcs hN htri hL hT hST hIC hTr hMP hmix)
      (LocalMaps.isRigidSlice_of_cyclicArcs hC hL LocalMaps.hasAdaptedDrawings hT
        (LocalMaps.hasMissedRigidity hN) hST hIC (LocalMaps.hasRenumberEquivs N)
        LocalMaps.hasApartDrawings (hasMoveEquivs hN htri hL hT hTr hMP hmix)
        LocalMaps.hasInsertions LocalMaps.hasStraightenings LocalMaps.hasNestedDrawings
        (LocalMaps.hasCrossinglessRigidity hN) hcyc)⟩

include hN htri hL hT hTr hMP hmix hST hIC hOP hMG hQ hSG hAI hAT in
/-- Values of two windows that differ in a step agree, from the open statements. -/
theorem eq_of_windowStep :
    ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
      G'.IsFine → Canon.LinkCobordism.WindowStep G G' → ∀ φ φ',
        (EventValues.mapTheory N).HasValue G 0 X 1 Y φ →
        (EventValues.mapTheory N).HasValue G' 0 X 1 Y φ' → φ = φ' := by
  have hA : LocalMaps.HasAdaptedDrawings := LocalMaps.hasAdaptedDrawings
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  obtain ⟨hVG, hVR, hW⟩ := hasWindowInputs hN htri hL hT hST hIC hTr hMP hmix hOP hAI hAT
  have hPL : LocalMaps.HasPowerLocality N := LocalMaps.hasPowerLocality hN
  have hMR : LocalMaps.HasMorseRigidity N := LocalMaps.hasMorseRigidity hA hN
  have hAP : LocalMaps.HasApartPassing N := LocalMaps.hasApartPassing hC hTr hPL hOP hAI hAT
  have hR : LocalMaps.HasMissedRigidity N := LocalMaps.hasMissedRigidity hN
  have hX : LocalMaps.HasTwinExtensions := LocalMaps.hasTwinExtensions
  have hFL : LocalMaps.HasFlatPowerLocality N := LocalMaps.hasFlatPowerLocality hN
  have he := LocalMaps.hasEventMaps hC hTr hMG hMR hVG hVR
  exact LocalMaps.eq_of_windowStep hC hL hA hT hR he hX
    (LocalMaps.hasApartHeld hC hL hA hT hR he hMR hVR hPL hAP) hW
    (LocalMaps.hasFlatEquality hC hL hA hT hR he hX hTr hQ hSG
      (LocalMaps.hasApartHeldBy_flatPower hC hL hA hT hR he hMR hVR hFL hAP)
      (LocalMaps.hasFlatRigidity hN))

include hN htri hL hT hTr hMP hmix hST hIC hcyc hOP hPW hRD hMG hQ hSG hAI hAT hdec

/-- **One map for every movie**, from the open statements. -/
theorem hasOneMovieMap : Ball.HasOneMovieMap N k := by
  have hA : LocalMaps.HasAdaptedDrawings := LocalMaps.hasAdaptedDrawings
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  obtain ⟨hVG, hVR, hW⟩ := hasWindowInputs hN htri hL hT hST hIC hTr hMP hmix hOP hAI hAT
  have hPL : LocalMaps.HasPowerLocality N := LocalMaps.hasPowerLocality hN
  have hMR : LocalMaps.HasMorseRigidity N := LocalMaps.hasMorseRigidity hA hN
  have hAP : LocalMaps.HasApartPassing N := LocalMaps.hasApartPassing hC hTr hPL hOP hAI hAT
  have hR : LocalMaps.HasMissedRigidity N := LocalMaps.hasMissedRigidity hN
  have hX : LocalMaps.HasTwinExtensions := LocalMaps.hasTwinExtensions
  have he := LocalMaps.hasEventMaps hC hTr hMG hMR hVG hVR
  obtain ⟨hRP, hRR⟩ := hasRoundMoveInputs hN htri hL hT hST hIC hTr hMP hmix hcyc hOP hPW hRD hQ
  have hFL : LocalMaps.HasFlatPowerLocality N := LocalMaps.hasFlatPowerLocality hN
  have hcyl : MovieExist.HasSameLinkMaps N k := SameLink.hasSameLinkMaps N k
  have hmodels : MovePlacement.HasMoveModels N := MovePlacement.hasMoveModels_of_triangle hN htri
  exact CoreInputs.hasOneMovieMap hcyl
    (MoveStep.hasPositiveStepMaps (MovePlacement.hasMoveMaps_of_models hmodels))
    (MorseFlat.hasStepMaps_saddle hcyl) hC hL hA hT hR hTr hMG hMR hVG hVR hRP hRR hX
    (LocalMaps.hasApartHeld hC hL hA hT hR he hMR hVR hPL hAP) hW
    (LocalMaps.hasFlatEquality hC hL hA hT hR he hX hTr hQ hSG
      (LocalMaps.hasApartHeldBy_flatPower hC hL hA hT hR he hMR hVR hFL hAP)
      (LocalMaps.hasFlatRigidity hN))
    hdec

/-- **The functors of link maps forget the loops of plane arcs in a ball.** -/
theorem hasBallLoops (hl : Ball.HasLinkMaps N k) (n : ℕ) :
    SphereLoops.HasBallLoops (Ball.linkFunctor hl n) := by
  have hA : LocalMaps.HasAdaptedDrawings := LocalMaps.hasAdaptedDrawings
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  obtain ⟨hVG, hVR, hW⟩ := hasWindowInputs hN htri hL hT hST hIC hTr hMP hmix hOP hAI hAT
  have hPL : LocalMaps.HasPowerLocality N := LocalMaps.hasPowerLocality hN
  have hMR : LocalMaps.HasMorseRigidity N := LocalMaps.hasMorseRigidity hA hN
  have hAP : LocalMaps.HasApartPassing N := LocalMaps.hasApartPassing hC hTr hPL hOP hAI hAT
  have hR : LocalMaps.HasMissedRigidity N := LocalMaps.hasMissedRigidity hN
  have hd := LocalMaps.isLawfulData hC hL hA LocalMaps.hasCarriers hR
  have hc := LocalMaps.isLocalClosed hC hL hA hT LocalMaps.hasCarriers hR
  obtain ⟨hRP, hRR⟩ := hasRoundMoveInputs hN htri hL hT hST hIC hTr hMP hmix hcyc hOP hPW hRD hQ
  have he := LocalMaps.hasEventMaps hC hTr hMG hMR hVG hVR
  exact SphereLoops.hasBallLoops_of_discLoops _ (DiscLoops.hasDiscLoops hC hL hVR hd he hc
    (eq_of_windowStep hN htri hL hT hST hIC hTr hMP hmix hOP hMG hAI hAT hQ hSG)
    (EventValues.hasEventValues hd he hc hL (LocalMaps.hasMoveLocal hC hTr hRP hRR)
      (EventValues.hasRounding N k) (EventValues.hasStableMap_flat hd hL
        (LocalMaps.hasMorseLocal hC hTr hMR) hdec))
    (hasOneMovieMap hN htri hL hT hST hIC hTr hMP hmix hcyc hOP hPW hRD hMG hAI hAT hQ
      hSG hdec)
    hl n)

omit hN htri hL hT hTr hMP hmix hST hIC hcyc hOP hPW hRD hMG hQ hSG hAI hAT hdec

/-- **Sweep-around loops give the identity**, from one map for every movie, the loops of plane
arcs and turned arcs. -/
theorem sweepAround_map_id {N : ℕ} (hM : Ball.HasOneMovieMap N ℤ)
    (hB : ∀ (hL : Ball.HasLinkMaps N ℤ) n, SphereLoops.HasBallLoops (Ball.linkFunctor hL n))
    (hArcs : ∀ (hL : Ball.HasLinkMaps N ℤ) n,
      SphereLoops.HasTurnedArcs (Ball.linkFunctor hL n))
    {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (c : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (f : Knot.Link.Isotopy L L) (hf : IsSweepAround c R f) :
    Nonempty (LinkPicture L) ∧
    (∀ P : LinkPicture L, Function.Bijective (LinkKhR.eval (N := N) (k := ℤ) P)) ∧
    (∃ S : Knot.LinkCobordism L L, S.IsTrackOf f) ∧
    ∀ S : Knot.LinkCobordism L L, S.IsTrackOf f →
      IsKhRMap N ℤ S (LinearMap.id : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L) ∧
        ∀ g : LinkKhR N ℤ L →ₗ[ℤ] LinkKhR N ℤ L, IsKhRMap N ℤ S g → g = LinearMap.id :=
  SweepAssembly.sweepAround_isKhRMap_id_of_loops hM
    (fun hL n => SphereLoops.sphereBlind_of_turnedArcs (hArcs hL n)) hB L c R f hf

end FloerLinks.TopInputs

end
