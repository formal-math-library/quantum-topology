/-
Hitchin's theorem: statement.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Surface.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Hitchin's theorem

The Hitchin component of the space of reductive representations of a closed surface group in
`PGL_m(ℝ)`, up to conjugation, is a cell.
-/

namespace FockGoncharov

/-- **Hitchin's theorem.**  Let `S` be a closed connected orientable surface of genus `g ≥ 2`, let
`m ≥ 2` and let `ρ₀` be an injective homomorphism of the fundamental group to `PGL₂(ℝ)` with
discrete image.  Its composite with the principal homomorphism is reductive, and the connected
component of its class, in the space of reductive homomorphisms to `PGL_m(ℝ)` up to conjugation,
is homeomorphic to `ℝ ^ ((m² - 1) (2 g - 2))`.

Catalogue: qt-thm-w-hitchin-s-theorem-the-hitchin-component-for-pgl
First proved or stated (we believe): Hitchin (1992), Lie groups and Teichmüller space. -/
theorem hitchinComponent_homeomorph_cell {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S) {m : ℕ} (hm : 2 ≤ m)
    (ρ₀ : FundamentalGroup S x₀ →* RealPGL 2) (h₀ : IsDiscreteFaithful ρ₀) :
    ∃ h : IsAdReductive (fuchsianLift m ρ₀),
      Nonempty (connectedComponent (conjClass (P := IsAdReductive) (fuchsianLift m ρ₀) h) ≃ₜ
        EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * g - 2)))) :=
  sorry

end FockGoncharov
