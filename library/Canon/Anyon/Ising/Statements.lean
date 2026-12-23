/-
Kitaev's sixteen-fold way for the Ising anyons: the statement.
-/
import Canon.Anyon.Basic
import Canon.Anyon.Invariants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.ModEq

/-!
# Kitaev's sixteen-fold way: statement

The Ising associativity and braiding data with parameters `(θ, α, κ)` satisfy the pentagon and
hexagon equations for exactly eight triples, which are parametrised by the odd integers `ν`
modulo 16 through the topological spin `θ_σ = e^{iπν/8}` of the vortex.
-/

namespace Anyon.Ising

open Complex Real

/-- **Kitaev's sixteen-fold way** (Kitaev, *Anyons in an exactly solved model and beyond*,
§8.5–8.6, Eqs. (91)–(96)).

Let `S` be the set of solutions: the triples `(θ, α, κ)` with `|θ| = 1` and `α, κ ∈ {1, -1}` for
which the Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` satisfy the pentagon and
the hexagon equations. Then:

* every assignment `R` of exchanges that satisfies the hexagon equations with `kitaevF κ`,
  `κ = ±1`, has the form (92): it agrees on the admissible triples with `kitaevR θ α κ` for some
  solution `(θ, α, κ)`;
* `(θ, α, κ)` is a solution if and only if `θ² = κ e^{iαπ/4}`;
* `S` is the set of the eight triples of Kitaev's table (93), and has eight elements;
* for every solution `θ⁸ = -1`, the braiding of two vortices has the form (92), and the
  topological spin of `σ` is `θ_σ = θ`;
* the quantum dimension and the Frobenius–Schur indicator of `σ` are `d_σ = √2`, `κ_σ = κ`;
* for an odd integer `ν`, the only solution with `θ_σ = e^{iπν/8}` is
  `θ = e^{iπν/8}`, `α = (-1)^((ν-1)/2)`, `κ = (-1)^((ν²-1)/8)`;
* every solution arises in this way from an odd `ν`, and two odd integers give the same solution
  exactly when they are congruent modulo 16.

Catalogue: qt-thm-kitaev-s-16-fold-way-ising-tqft-data-determined-by-the-chern
First proved or stated (we believe): Vecsernyés (1994), On the quantum symmetry of the chiral Ising model [classification]; Kitaev (2006), Anyons in an exactly solved model and beyond [this list]. -/
theorem kitaev_sixteenfold_way :
    let S : Set (ℂ × ℂ × ℂ) := {(θ, α, κ) : ℂ × ℂ × ℂ |
      ‖θ‖ = 1 ∧ (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧
        Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)}
    (∀ θ α κ : ℂ, ‖θ‖ = 1 → (α = 1 ∨ α = -1) → (κ = 1 ∨ κ = -1) →
      ((Pentagon fusion (kitaevF κ) ∧ Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) ↔
        θ ^ 2 = κ * cexp (I * α * π / 4))) ∧
    (∀ κ : ℂ, (κ = 1 ∨ κ = -1) → ∀ R : Ising → Ising → Ising → ℂ,
      Hexagon fusion (kitaevF κ) R →
        ∃ θ α : ℂ, (θ, α, κ) ∈ S ∧
          ∀ a b c, fusion a b c → R a b c = kitaevR θ α κ a b c) ∧
    S = {(cexp (I * π * (-7) / 8), 1, 1), (cexp (I * π * (-5) / 8), -1, -1),
         (cexp (I * π * (-3) / 8), 1, -1), (cexp (I * π * (-1) / 8), -1, 1),
         (cexp (I * π * 1 / 8), 1, 1), (cexp (I * π * 3 / 8), -1, -1),
         (cexp (I * π * 5 / 8), 1, -1), (cexp (I * π * 7 / 8), -1, 1)} ∧
    S.ncard = 8 ∧
    (∀ θ α κ : ℂ, (θ, α, κ) ∈ S →
      θ ^ 8 = -1 ∧
      kitaevR θ α κ σ σ one = θ * cexp (-(I * α * π / 4)) ∧
      kitaevR θ α κ σ σ ε = θ * cexp (I * α * π / 4) ∧
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ = θ) ∧
    (∀ κ : ℂ, (κ = 1 ∨ κ = -1) →
      quantumDim fusion (kitaevF κ) one id σ = √2 ∧
        frobeniusSchur fusion (kitaevF κ) one id σ = κ) ∧
    (∀ ν : ℤ, Odd ν → ∀ θ α κ : ℂ,
      ((θ, α, κ) ∈ S ∧
          topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ =
            cexp (I * π * ν / 8)) ↔
        (θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧ κ = (-1) ^ ((ν ^ 2 - 1) / 8))) ∧
    (∀ θ α κ : ℂ, (θ, α, κ) ∈ S →
      ∃ ν : ℤ, Odd ν ∧
        θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧ κ = (-1) ^ ((ν ^ 2 - 1) / 8)) ∧
    (∀ ν ν' : ℤ, Odd ν → Odd ν' →
      ((cexp (I * π * ν / 8) = cexp (I * π * ν' / 8) ∧
          ((-1 : ℂ) ^ ((ν - 1) / 2) = (-1) ^ ((ν' - 1) / 2)) ∧
          ((-1 : ℂ) ^ ((ν ^ 2 - 1) / 8) = (-1) ^ ((ν' ^ 2 - 1) / 8))) ↔
        ν ≡ ν' [ZMOD 16])) := sorry

end Anyon.Ising
