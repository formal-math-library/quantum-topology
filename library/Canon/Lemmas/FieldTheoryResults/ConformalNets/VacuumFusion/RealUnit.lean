/-
Real units for chosen operations.
-/
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TurnedGapUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.Conversion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.JunctionTwists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen

/-!
# Real units for chosen operations

A gap unit that is the quarter turn of the chosen operations followed by a canonical unitary is a
real unit, and it has the same positive vectors as the quarter turn.

## Main results

* `FieldTheoryResults.ConformalNets.isPositiveVector_congr`: canonical unitaries keep positive vectors.
* `FieldTheoryResults.ConformalNets.Operations.exists_isRealUnit`: every finite net has a real unit.
* `FieldTheoryResults.ConformalNets.Operations.exists_turnedPresentation`: the positive presentation for the
  quarter turn.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- **A canonical unitary on the standard space that gives the middle space its cone does not change
the positive vectors.** -/
theorem isPositiveVector_congr {A B : Net} {D : BicolouredNet A B} {H : Sector D D}
    {S : StandardForm (B.alg gluingInterval).alg}
    {SD : StandardForm (D.alg BiInterval.standard).alg}
    {T : StandardForm ((BicolouredNet.identity B).alg BiInterval.standard).alg}
    {τ : NormalStarAlgHom ((BicolouredNet.identity B).alg BiInterval.standard).alg
      ((BicolouredNet.identity B).alg BiInterval.standard).alg}
    (hτ : Function.Bijective τ.toStarAlgHom) {G : T.space ≃ₗᵢ[ℂ] T.space}
    (hG : IsCanonicalUnitary T T τ G) {U V : S.space ≃ₗᵢ[ℂ] T.space} (hV : ∀ v, V v = G (U v))
    (uH : SD.space ≃ₗᵢ[ℂ] H.space) (ξ : S.boundedVectors H.firstBimodule) :
    IsPositiveVector V uH ξ ↔ IsPositiveVector U uH ξ :=
  isConeMap_congr hτ Function.bijective_id hG (isCanonicalUnitary_id SD) fun v => by
    have e : V.symm (G v) = U.symm v :=
      V.injective (by rw [V.apply_symm_apply, hV, U.apply_symm_apply])
    exact congrArg (fun w => uH.symm (ξ.1 w)) e

/-- **Every finite net has a real unit** that is its quarter turn, followed by a canonical
unitary. -/
theorem Operations.exists_isRealUnit (O : Operations) (B : FiniteNet) :
    ∃ (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space)
      (W : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space)
      (τ : NormalStarAlgHom ((Defect.identity B).net.alg BiInterval.standard).alg
        ((Defect.identity B).net.alg BiInterval.standard).alg)
      (G : (O.standard (Defect.identity B)).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space),
      O.IsRealUnit B U ∧ IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) W ∧
        Function.Bijective τ.toStarAlgHom ∧
        IsCanonicalUnitary (O.standard (Defect.identity B)) (O.standard (Defect.identity B)) τ G ∧
        ∀ v, O.middleRead B U v = G (W v) := by
  obtain ⟨G⟩ := nonempty_gapShift
  obtain ⟨-, -, ε, hε, -, -⟩ := G.isLeftCollapse
  obtain ⟨K⟩ := nonempty_conversion (φ := fun y => G.left (y + 1 / 3))
    (G.isLeftCollapse.1.comp (contDiff_id.add contDiff_const))
    (fun x => by rw [deriv_comp_add_const]; exact G.isLeftCollapse.2.1 _) G.margin_pos G.margin_lt
    (fun y hy => G.left_translation hy)
    (fun y hy => by
      show G.left (y + 1 / 3) = y
      rw [G.left_hi _ (by linarith)]
      ring)
  obtain ⟨U, U', hU, -, hturn, -⟩ := exists_real_gapUnits O K.isGapCollapse_collapse K.collapse_id
    K.isGapCollapse_collapse K.collapse_id
  obtain ⟨W, τ, F, h⟩ := hturn B
  exact ⟨U B, W, τ, F, (hU B).1, h⟩

/-- **The positive presentation for the quarter turn**: it is positive on a total set, so it is
the only one, and it respects the modular conjugations. -/
theorem Operations.exists_turnedPresentation {O : Operations} {A B C : FiniteNet} (D : Defect A B)
    (E : Defect B C) {W : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}
    (hW : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) W)
    (R : RelativeTensorProduct (O.middle B) (O.vacuum D).sector.firstBimodule
      (O.vacuum E).sector.secondBimodule) :
    ∃ (p : R.toBimodule.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space)
      (hp : IsHorizontalFusionUnitary (O.fusion D E) (O.fusion D E) (O.vacuum (O.comp D E)).sector
        (⟨O.middle B, R⟩ : Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector) p),
      IsPositivePresentation W (O.vacuumIso D) (O.vacuumIso E) (O.vacuumIso (O.comp D E))
          ⟨R, p, hp⟩ ∧
        Dense (Submodule.span ℂ (positiveTensors W (O.vacuumIso D) (O.vacuumIso E) R) :
          Set R.toBimodule.space) ∧
          FusesConjugations W (O.vacuumIso D) (O.vacuumIso E) (O.vacuumIso (O.comp D E))
            ⟨R, p, hp⟩ := by
  obtain ⟨U, W', τ, G, hU, hW', hτ, hG, hUG⟩ := O.exists_isRealUnit B
  obtain rfl := hW'.unique B.isConformal hW
  obtain ⟨p, hp, hpos, hd, -, hJ⟩ := dense_positiveTensors hU R
  have hξ := isPositiveVector_congr hτ hG (V := O.middleRead B U) hUG (O.vacuumIso D)
  refine ⟨p, hp, fun ξ k h h' => hpos ξ k ((hξ ξ).2 h) h', ?_, fun ξ η => ?_⟩
  · refine hd.mono (Submodule.span_mono ?_)
    rintro _ ⟨ξ, k, h, h', rfl⟩
    exact ⟨ξ, k, (hξ ξ).1 h, h', rfl⟩
  · obtain ⟨ξ', h, h'⟩ := hJ ξ η
    refine ⟨ξ', fun v => ?_, h'⟩
    rw [← h, hUG, ← hG.map_J]
    refine congrArg ξ'.1 ((O.middleRead B U).injective ?_)
    rw [(O.middleRead B U).apply_symm_apply, hUG, W'.apply_symm_apply]

end FieldTheoryResults.ConformalNets

end
