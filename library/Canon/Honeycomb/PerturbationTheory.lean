import Canon.Honeycomb.Model
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Perturbation theory of the honeycomb model with dominant `J_z`

For `|J_z|` much larger than `|J_x|` and `|J_y|`, Kitaev treats the part `V` of the honeycomb
Hamiltonian with `J_z = 0` as a perturbation of its main part `H₀ = -J_z ∑ σᶻσᶻ`. The effective
Hamiltonian on the ground states of `H₀`, which are the states of the effective spins, is
`H_eff = E₀ + Σ(E₀)`, where the self-energy `Σ(E)` is the series (36) of the paper,
`Σ(E) = Υ† (V + V G₀′(E) V + V G₀′(E) V G₀′(E) V + ⋯) Υ`. This file defines the term
`H_eff^(n)` of each order `n` in `V`.
-/

namespace Honeycomb

variable (L : ℕ) [NeZero L]

/-- The term `H_eff^(n)` of order `n` in the perturbation `V` of the effective Hamiltonian
`H_eff = E₀ + Σ(E₀)` of the honeycomb model with dominant `J_z`, an operator on the effective
spins. The term of order `0` is the ground state energy `E₀` of the main part `H₀`. The term of
order `n ≥ 1` is the term with `n` factors `V` of the series (36) of Kitaev's paper for the
self-energy, `Σ(E) = Υ† (V + V G₀′(E) V + V G₀′(E) V G₀′(E) V + ⋯) Υ`, taken at `E = E₀`:
`H_eff^(1) = Υ† V Υ`, `H_eff^(2) = Υ† V G₀′ V Υ`, `H_eff^(3) = Υ† V G₀′ V G₀′ V Υ`, and so on.
Here `Υ` is the embedding of the effective spins onto the ground states of `H₀`, the perturbation
`V` is the Hamiltonian with `J_z = 0`, and `G₀′ = G₀′(E₀)` is the Green function of `H₀` on its
excited states.

See more: kitaev-anyons p.20
Convention: periodic lattice, spins and both signs of `J_z` as in `Honeycomb.hamiltonian`, `Honeycomb.embedding`, `Honeycomb.excitedGreen`; the Green function is taken at the energy `E₀`; at `J_z = 0`, outside the source's regime, `E₀` and `G₀′` are `0` and every term is `0`. -/
noncomputable def perturbationTerm (Jx Jy Jz : ℝ) :
    ℕ → (EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))
  | 0 => groundEnergy L Jz • 1
  | n + 1 =>
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
      ((hamiltonian L Jx Jy 0 *
        (excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0) ^ n).comp
          (embedding L Jz))

end Honeycomb
