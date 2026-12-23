import Canon.Export.CGP.ValueFullTwist.Statements
import Canon.Lemmas.Export.CGP.ValueSubstitution

/-!
# Proof of the effect of a full twist on a projective strand
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

noncomputable section

namespace Export

/-- Proof of `Export.value_fullTwist_single`.

Route: the older theorem is `Canon.SpaceRibbonGraph.value_fullTwist_single`.  As there, it is the
substitution in a cube with the straight strand and the twisted one as parts (`Export.exists_value_fullTwist`, from
`Export.exists_value_and_sum_mul_eq_zero`); the twist and its inverse evaluate to `θ` and `θ⁻¹`
times the identity, also for `θ = 0`, which forces the colour to vanish. -/
theorem value_fullTwist_single_proved {r : ℕ} [NeZero r] (hr : 2 ≤ r) {U : WeightModuleB r}
    (hU : Projective U) {θ : ℂ} (hθ : (WeightModuleB.twist r).hom.app U = θ • 𝟙 U)
    (T T' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (positive : Bool)
    (hT : IsDrawnInSpaceCube ε
      ![RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)),
        if positive then RibbonDiagramB.twist (FreeMonoidalCategory.of (U, true))
        else RibbonDiagramB.twistInv (FreeMonoidalCategory.of (U, true))]
      ![T, T']) :
    (∃ x, CGP.IsRenormalizedValue r T x) ∧ (∃ x, CGP.IsRenormalizedValue r T' x) ∧
      ∀ x x' : ℂ, CGP.IsRenormalizedValue r T x → CGP.IsRenormalizedValue r T' x' →
        x' = (if positive then θ else θ⁻¹) * x := by
  choose E E' hdef hfig hin using hT.2.1
  have key := exists_value_fullTwist (ε := ε) (T := ![T, T']) (E := E) hr hU hθ positive
    (fun i => ⟨E' i, hdef i, by cases positive <;> exact hfig i⟩) ⟨hT.1, hin, hT.2.2⟩
  refine ⟨key.1 0, key.1 1, fun x x' hx hx' => ?_⟩
  cases positive <;> exact key.2 x x' hx hx'

end Export

end
