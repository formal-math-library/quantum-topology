/-
Hitchin's theorem: the proof.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin.Statements
import Canon.FockGoncharov.HigherTeichmuller.Positive.Proofs.CellComponent

/-!
# Hitchin's theorem: proof

The proof of `FockGoncharov.hitchinComponent_homeomorph_cell` through positive representations.
-/

open GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FockGoncharov

/-- **Hitchin's theorem.**

Route: departure: not Hitchin's proof with Higgs bundles and harmonic metrics, but Fock and
Goncharov's through positivity.  An injective homomorphism with discrete image in `PGL₂(ℝ)` lands
in `PSL₂(ℝ)` (`GarsideBaxter.HigherTeichmuller.exists_pslToPGL_comp_eq_fundamentalGroup`), so its
principal image is positive.  Positive homomorphisms are open and closed among all homomorphisms
(`GarsideBaxter.HigherTeichmuller.isClopen_setOf_isPositiveRep`) and are reductive
(`GarsideBaxter.HigherTeichmuller.isAdReductive_of_isPositiveRep`), and the coordinates of a
surface cut along one closed geodesic identify their classes with a convex cell
(`GarsideBaxter.HigherTeichmuller.connectedComponent_isPositiveRep_fundamentalGroup`,
`GarsideBaxter.HigherTeichmuller.nonempty_cellParam_homeomorph`). -/
theorem hitchinComponent_homeomorph_cell_proved {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) {m : ℕ} (hm : 2 ≤ m)
    (ρ₀ : FundamentalGroup S x₀ →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ₀) :
    ∃ h : IsAdReductive (fuchsianLift m ρ₀),
      Nonempty (connectedComponent (conjClass (P := IsAdReductive) (fuchsianLift m ρ₀) h) ≃ₜ
        EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * g - 2)))) := by
  obtain ⟨ρ₁, h₁⟩ := exists_isDiscreteFaithful_fundamentalGroup hS hg x₀
  obtain ⟨ρ, rfl, hρ⟩ := exists_pslToPGL_comp_eq_fundamentalGroup hS (by omega) x₀ ρ₀ h₀ h₁
  have hred := fun σ (hσ : IsPositiveRep (m := m) ρ σ) =>
    isAdReductive_of_isPositiveRep_fundamentalGroup hS (by omega) x₀ hρ hσ
  exact ⟨_, (connectedComponent_isPositiveRep_fundamentalGroup hS hg x₀ hm hρ hred _
    (isPositiveRep_fuchsianLift m ρ)).2⟩

end FockGoncharov
