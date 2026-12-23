/-
The core of the Casson invariant on the Johnson kernel of a closed surface: a proof.
-/
import Canon.FurtherTheorems.CassonCore.Proofs.ClosedCore
import Canon.FurtherTheorems.CassonCore.Statements

/-!
# The core of the Casson invariant and two filtrations: proof

The theorem follows from the closed half of Morita's theorem `Surface.morita_coreCassonInvariant`
and from the comparison of its homomorphism `d₁` with the homomorphisms that have the values of the
core.

## Main results

* `FurtherTheorems.CassonCore.johnsonFiltration_three_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}

/-- **The core of the Casson invariant tells the two filtrations of the Torelli group apart.**

Route: the closed half of Morita's theorem (`Surface.morita_coreCassonInvariant_proved`).  Johnson's
theorem that the separating twists generate the second term of his filtration is
`FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure`, and an invariant homomorphism
that tells the two third terms apart is constructed in
`FiniteTypeFoundations.MoritaCore.exists_closedFiltration`.  Every homomorphism with the values of
the core has a non-zero power in common with it
(`FurtherTheorems.CassonCore.exists_zpow_eq_of_isCassonCore`).
Departures: that the core is not trivial on the third term of the Johnson filtration is read off
from an explicit element (`FiniteTypeFoundations.MoritaCore.exists_thirdTerm_apply_ne_zero`), not
from the Casson invariant of homology spheres. -/
theorem johnsonFiltration_three_proved (hS : Surface.IsOfType S g 0 0) (hg : 3 ≤ g) (x₀ : S) :
    Surface.outerJohnsonFiltration o x₀ 3 ≤ Surface.separatingTwistSubgroup o ∧
    (Surface.torelliGroup o).lowerCentralSeries 2 ≤ Surface.outerJohnsonFiltration o x₀ 3 ∧
    (∃ d₁, FiniteTypeFoundations.IsCassonCore o d₁) ∧
    (∀ d₁, FiniteTypeFoundations.IsCassonCore o d₁ →
      (∃ a : Surface.separatingTwistSubgroup o,
        (a : Surface.Mod o (∅ : Set S)) ∈ Surface.outerJohnsonFiltration o x₀ 3 ∧ d₁ a ≠ 1) ∧
      ∀ a : Surface.separatingTwistSubgroup o,
        (a : Surface.Mod o (∅ : Set S)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2 →
          d₁ a = 1) ∧
    ((Surface.torelliGroup o).lowerCentralSeries 2).relIndex
      (Surface.outerJohnsonFiltration o x₀ 3) = 0 := by
  replace hg : 2 ≤ g := by omega
  obtain ⟨-, -, -, -, -, -, -, hM, -, -, hI, hindex⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS x₀
  exact ⟨hM, hI, exists_isCassonCore hg hS, fun _ hd =>
    ⟨exists_ne_one_of_isCassonCore hg hS x₀ hd, fun _ => eq_one_of_isCassonCore hg hS hd⟩, hindex⟩

end FurtherTheorems.CassonCore
