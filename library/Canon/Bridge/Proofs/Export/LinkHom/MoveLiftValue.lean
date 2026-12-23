/-
Maps of a move with a common reading, as lifts of value one between left colourings.
-/
import Canon.BarNatan.ReidemeisterFrame
import Canon.Bridge.Proofs.Export.LinkHom.ColourValuePairing
import Canon.Bridge.Proofs.Export.LinkHom.CommonReadings
import Canon.Bridge.Proofs.Export.LinkHom.InverseLift
import Canon.Bridge.Proofs.Export.LinkHom.ReadingLifts

/-!
# Maps of moves between left colourings

If a Reidemeister move has a common reading, then between comparisons of the codes coloured and
twisted by left colourings that its readings keep every map of the move is homotopic to a lift of
the formal map by the inverse of its value between these colours.

## Main results

* `Export.exists_lift_valueOne`: a step with a common reading.
* `Export.act_entry_eq_zero_of_stateHeight_ne`: a move keeps the homological degree.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep OrientedPlanarArcCode LocalStep Cob3l withActive
  withActiveString)
open Canon.ClarkMorrisonWalker (plainFunctor gaussianUnitI IsComparisonAt)
open Canon.LinkHomology (DressedStep)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

namespace Export

variable {X Y : OrientedTangleDiagram []}

/-- The formal map of a Reidemeister move inside a diagram keeps the homological degree. -/
theorem act_entry_eq_zero_of_stateHeight_ne {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (step : LocalStep L L') (hstep : step.IsReidemeister)
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J')
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State)
    (h : (D.composite (withActive L' T) J' ν' hJ').toCode.1.stateHeight
        (D.composite (withActive L' T) J' ν' hJ').toCode.2 a' ≠
      (D.composite (withActive L T) J ν hJ).toCode.1.stateHeight
        (D.composite (withActive L T) J ν hJ).toCode.2 a) :
    (MovieStep.act D step T J ν hJ J' ν' hJ').entry a a' = 0 := by
  obtain ⟨E, hE⟩ := hstep.exists_localEquiv
  rw [stateHeight_toCode, stateHeight_toCode] at h
  exact actEntry_eq_zero_of_degree_ne D T J ν hJ J' ν' hJ' step.entry
    (fun b b' hb => hE ▸ E.support b b' hb) a a' (Ne.symm h)

/-- **The maps of a step with a common reading are lifts of value one.**  Between comparisons
coloured and twisted by left colourings that its readings keep, every map of the step is homotopic
to a unit times the lift of the formal map, the unit times the value of this map between the
colours being one. -/
theorem exists_lift_valueOne {σ : MovieStep X Y} (hσ : HasCommonReading σ)
    (hsupp : ∀ a a', Y.toCode.1.stateHeight Y.toCode.2 a' ≠
      X.toCode.1.stateHeight X.toCode.2 a → σ.entry a a' = 0)
    {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    {k : CodePoint X.toCode → Bool} {k' : CodePoint Y.toCode → Bool}
    (hl : X.linkCode.IsLeftColouring fun p => k (codePoint X p))
    (hl' : Y.linkCode.IsLeftColouring fun p => k' (codePoint Y p))
    (hkeep : ∀ μ : DressedStep X.linkCode Y.linkCode, μ.Underlies σ.toKnot →
      μ.Compat X.leftColour Y.leftColour →
        μ.Compat (fun p => k (codePoint X p)) fun p => k' (codePoint Y p))
    {κ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.linkCode)
      (plainFunctor GaussianInt gaussianUnitI) hX}
    {κ' : Canon.ClarkMorrisonWalker.FormalComparison (D := Y.linkCode)
      (plainFunctor GaussianInt gaussianUnitI) hY}
    (hκ : IsComparisonAt hl.isCanonicalColour κ) (hκ' : IsComparisonAt hl'.isCanonicalColour κ')
    (φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y)
    (hφ : IsStepMap σ φ) :
    ∃ (u : GaussianIntˣ)
      (Φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y),
      Nonempty (Homotopy φ Φ) ∧
        (∀ a a', chainEntry Φ a a' = (u : GaussianInt) • ((stateComparisonIso X κ a).inv ≫
          (Cob3l.toDotted GaussianInt 0 ⋙ alternatingFunctor GaussianInt gaussianI).map
              (σ.entry a a') ≫ (stateComparisonIso Y κ' a').hom)) ∧
        ∀ z, (Cob3l.quotient 0).map z = σ.entry (X.toCode.1.orientedState X.toCode.2)
            (Y.toCode.1.orientedState Y.toCode.2) →
          (u : GaussianInt) *
            colourValue (loopColour X (X.toCode.1.orientedState X.toCode.2) k)
              (loopColour Y (Y.toCode.1.orientedState Y.toCode.2) k') z = 1 := by
  let so : LinearOrder X.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder Y.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨μ, hu, ho, hc, hg, hread⟩ := hσ hX hY so so'
  obtain ⟨ψ, hψ, e⟩ := hread φ hφ
  obtain ⟨u, Φ, e', hent, hval⟩ :=
    exists_unit_lift_of_isReadMap hl hl' hκ hκ' μ ho (hkeep μ hu hc) hg hψ
  refine ⟨u, Φ, ⟨HomotopyCategory.homotopyOfEq _ _ (e.trans e')⟩, fun a a' => ?_, fun z hz => ?_⟩
  · by_cases h : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
    · exact hent a a' h
    · rw [hsupp a a' h, Functor.map_zero, Limits.zero_comp, Limits.comp_zero, smul_zero]
      exact chainEntry_eq_zero Φ h
  · rw [colourValue_eq_colourPairing hl.isCanonicalColour hl'.isCanonicalColour
      (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so')) z fun hs ht =>
        (codeMap_map_apply σ so so' hX hY 0 _ _ hs ht).trans
          (congrArg (OrientedTangleDiagram.codeEntry hX hY) hz.symm)]
    exact hval

end Export

end
