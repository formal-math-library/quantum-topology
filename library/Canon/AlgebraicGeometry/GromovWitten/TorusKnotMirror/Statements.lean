/-
Mirror symmetry for the torus-knot branes of the resolved conifold: the statement.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirror
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero

/-!
# Topological recursion for the branes of torus knots

The statement of the theorem of Fang and Zong: the open Gromov–Witten potentials of the brane of a
torus knot are the divisible parts of the potentials of the recursion on the mirror curve.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open TopologicalRecursion StatementNotions.TorusKnotMirror

/-- **Fang–Zong.**  For coprime positive `P`, `Q` and all small `q = exp τ₁ ≠ 0` the open potential
`F_(g,n)` of the brane of the `(P, Q)` torus knot is `(-1)^(g-1+n) Q^n` times the part of
`W_(g,n)` in which every exponent of `η` is divisible by `Q`, under `X = η^Q`.  Here the spectral
curve has `x = -log X`, as `X = e^(-x)`, and `y = log Y`, the function in `Φ = log Y dX/X`; its
two ramification points, the conjugations at them, the coordinate `η` and the invariants exist.
For `2g - 2 + n > 0` the potential is the integral of `ω_(g,n)`; `(0,1)` has the page's disc
potential, the integral of `log Y dX/X` with its singular part left out, and `(0,2)` the annulus
potential.

Catalogue: qt-thm-w-fangzong-topological-recursion-for-torus-knot-la
First proved or stated (we believe): Fang, Zong (2016), Topological recursion for the conifold transition of a torus knot.
See more: fang-zong-topological-recursion-conifold p.4
See more: fang-zong-topological-recursion-conifold p.23
See more: fang-zong-topological-recursion-conifold p.24
Convention: `x = -log X`; `y = log Y`, as in `Φ` and `W₀,₁`, not `e^(-y) = Y`; so the printed kernel, as we read it, differs from ours by a reversal: with it the sign fails for odd `n`. `(0,2)`: bidifferential less its double pole, as we read the text; with `C` read otherwise, the claim as we formalise it fails. `τ₀ = 0`, `τ₁` any log of small `q ≠ 0`; sums in `τ₁`, then `d`. -/
theorem openPotential_eq_topologicalRecursion (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P.Coprime Q) (γ δ : ℤ) (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := fun U => -logDeriv (mirrorX P Q q) U
      let dy := logDeriv (mirrorY γ δ q)
      ∃ R : Finset ℂ, R.card = 2 ∧
        (∀ U, U ∈ R ↔ U ≠ 0 ∧ 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 ∧ dx U = 0) ∧
        (∃ σ : ℂ → ℂ → ℂ, ∀ a ∈ R, IsDeckInvolution dx a (σ a)) ∧
        (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
        ∀ σ : ℂ → ℂ → ℂ, (∀ a ∈ R, IsDeckInvolution dx a (σ a)) →
          (∃ ω, IsGenusZeroInvariants dx dy R σ ω) ∧
          ∀ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, ∀ hρ : IsMirrorCoordinate P Q q ρ,
            let F : (g n : ℕ) → (Fin n → ℕ) → ℕ → ℕ → ℂ := fun g n μ d ℓ =>
              ((MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
                (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
                  (openPotential P Q g n))) : ℚ) : ℂ)
            let Sums : (g n : ℕ) → (Fin n → ℕ) → ℂ → Prop := fun g n μ S =>
              ∀ τ : ℂ, Complex.exp τ = q →
                ∃ f : ℕ → ℂ, (∀ d, HasSum (fun ℓ => F g n μ d ℓ * τ ^ ℓ) (f d)) ∧ HasSum f S
            (∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧
              ∀ μ : Fin 1 → ℕ, Sums 0 1 μ ((-1) ^ ((0 : ℤ) - 1 + 1) * (Q : ℂ) * a μ)) ∧
            (∃ a, HasDivisiblePart Q (annulusPotential ⟨ρ, hρ⟩) a ∧
              ∀ μ : Fin 2 → ℕ, Sums 0 2 μ ((-1) ^ ((0 : ℤ) - 1 + 2) * (Q : ℂ) ^ 2 * a μ)) ∧
            ∀ g n : ℕ, 0 < n → 2 < 2 * g + n →
              ∃ a, HasDivisiblePart Q (fun η => potential (ω g n) fun i => ρ (η i)) a ∧
                ∀ μ : Fin n → ℕ,
                  Sums g n μ ((-1) ^ ((g : ℤ) - 1 + n) * (Q : ℂ) ^ n * a μ) := by
  sorry

end GromovWitten.TorusKnotBrane
