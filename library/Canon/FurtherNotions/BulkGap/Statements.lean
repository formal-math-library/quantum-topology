/-
The bulk gap of a ground state is a gap of the spectrum of its bulk Hamiltonian: statement.
-/
import Canon.Published.QuantumLattice.HeisenbergEvolution
import Canon.Quantum.Lattice.KuboHall.BulkHamiltonian

/-!
# The bulk gap and the spectrum of the bulk Hamiltonian

For bounded interactions of finite range the gap of a ground state, written as an inequality on
local elements, is the gap of the spectrum of its bulk Hamiltonian above `0`.
-/

open Filter Topology Quantum.Lattice Published.QuantumLattice

namespace ComparisonTheorems.BulkGap

/-- **The bulk gap is a gap of the spectrum.**  Let `Φ` be a uniformly bounded interaction of finite
range.  Its derivation `D = [H, ·]` is defined on all local elements and maps them to local
elements.  It has exactly one dynamics `τ`, the limit of the evolutions
`a ↦ exp (i t H_Λ) a exp (-i t H_Λ)` of the finite volumes.  The generator of `τ` is `i D` on local
elements, and these are analytic for `τ`.

Let `φ` be a ground state of `τ` with a GNS triple `(𝓗, π, Ω)`.  It has exactly one bulk Hamiltonian
`H`.  For local `a` the vector `ξ = π a Ω` is in the domain of `H`, with `H ξ = π (D a) Ω`,
`φ (a* D a) = ⟨ξ, H ξ⟩` and `φ ((D a)* D a) = ‖H ξ‖²`, and these vectors form a core of `H`.  For
`γ > 0` the spectrum of `H` apart from `0` lies in `[γ, ∞)` if and only if
`γ Re φ (a* D a) ≤ Re φ ((D a)* D a)` for every local `a`, and if and only if `φ` has the bulk gap
`γ`.  So `φ` is a unique gapped ground state with the gap `γ` if and only if it is the only ground
state and has the bulk gap `γ`.

Catalogue: qt-thm-w-std-bridge-3-14-has-bulk-gap
Convention: the sites form a metric space in which the balls of each radius have a bounded number of points, as the square lattice does; without this bound a uniformly bounded interaction of finite range need not have a dynamics.
First proved or stated (we believe): Standard. -/
theorem hasSpectralGap_iff_hasBulkGap {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ x : V, (Metric.closedBall x r).encard ≤ N)
    {d : V → ℕ} {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) {Φ : ∀ X : Finset V, VolumeOp d X}
    (hΦ : IsBoundedFiniteRange Φ) :
    (interactionDerivation hι Φ).domain = (localAlgebra hι).toSubmodule ∧
    (∀ a, interactionDerivation hι Φ a ∈ localAlgebra hι) ∧
    (∃! τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ) ∧
    ∀ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι Φ τ),
      (∀ t a, Tendsto (fun Λ => heisenbergEvolution (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop
        (𝓝 (τ t a))) ∧
      Complex.I • interactionDerivation hι Φ ≤ dynamicsGenerator hτ ∧
      (∀ a ∈ localAlgebra hι, AnalyticOnNhd ℝ (fun t => τ t a) Set.univ) ∧
      ∀ (φ : A →ₗ[ℂ] ℂ) (hφ : IsGroundStateOf hτ φ) (𝓗 : Type*) [NormedAddCommGroup 𝓗]
        [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗)
        (hπ : π.IsGNSTriple φ Ω),
        (∃! H : 𝓗 →ₗ.[ℂ] 𝓗, IsBulkHamiltonian hφ hπ H) ∧
        ∀ (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsBulkHamiltonian hφ hπ H),
          (∀ a : (interactionDerivation hι Φ).domain, ∃ ξ : H.domain, ξ = π a Ω ∧
            H ξ = π (interactionDerivation hι Φ a) Ω ∧
            φ (star (a : A) * interactionDerivation hι Φ a) = inner ℂ (ξ : 𝓗) (H ξ) ∧
            φ (star (interactionDerivation hι Φ a) * interactionDerivation hι Φ a) = ‖H ξ‖ ^ 2) ∧
          H.HasCore (Submodule.span ℂ ((fun a => π a Ω) '' localAlgebra hι)) ∧
          ∀ γ : ℝ, 0 < γ →
            (operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔
              ∀ a : (interactionDerivation hι Φ).domain,
                γ * (φ (star (a : A) * interactionDerivation hι Φ a)).re ≤
                  (φ (star (interactionDerivation hι Φ a) * interactionDerivation hι Φ a)).re) ∧
            (operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔ HasBulkGap ι Φ φ γ) ∧
            (HasSpectralGap hH γ ↔ (∀ ψ, IsGroundStateOf hτ ψ → ψ = φ) ∧ HasBulkGap ι Φ φ γ) :=
  sorry

end ComparisonTheorems.BulkGap
