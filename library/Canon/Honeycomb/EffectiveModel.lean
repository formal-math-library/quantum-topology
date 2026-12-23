import Canon.Quantum.Pauli

/-!
# The effective spin model of the Kitaev honeycomb model with dominant `J_z`

When `|J_z|` is much larger than `|J_x|` and `|J_y|`, the two spins at the ends of each `z`-link of
the honeycomb lattice are aligned and form one effective spin. Kitaev's fourth-order perturbation
theory gives a Hamiltonian on these effective spins, a sum over the hexagons `p` of four-spin
operators `Q_p` (formula (37) of the paper). This file defines `Q_p` and that Hamiltonian on a
periodic lattice.

## Coordinates

With the `z`-links drawn vertically, the centres of the `z`-links form a lattice `Λ` with basis
`n₁`, `n₂` (pointing up and to the right, and up and to the left). Put `m₁ = n₁ - n₂`, which is
horizontal, and `m₂ = n₁ + n₂`, which is vertical; then `m₁` and `n₂` also form a basis of `Λ`, and
`m₂ = m₁ + 2 n₂`. The effective spin with coordinates `(a, c)` stands at `a m₁ + c n₂`. The lattice
is taken periodic with periods `L m₁` and `L m₂`, so that the effective spins are indexed by
`ZMod L × ZMod (2 * L)`.

A hexagon has two `z`-links as its left and right sides, and touches one `z`-link above and one
below. A hexagon is named by its left `z`-link `p`; its right, upper and lower `z`-links are then
`p + m₁ = p + (1, 0)`, `p + n₁ = p + (1, 1)` and `p - n₂ = p - (0, 1)`.
-/

namespace Honeycomb

variable (L : ℕ) [NeZero L]

/-- The four-spin operator `Q_p = σʸ_left(p) σʸ_right(p) σᶻ_up(p) σᶻ_down(p)` of the hexagon `p`
in the effective spin model of the honeycomb model: `σʸ` on the two `z`-links that are the left and
right sides of the hexagon, `σᶻ` on the `z`-links that touch it from above and from below. On the
smallest torus, `L = 1`, the left and right `z`-links of a hexagon coincide, as do the upper and
lower ones, and `Q_p` is the identity.

See more: kitaev-anyons p.21
Convention: the effective spin `(a, c)` stands at `a m₁ + c n₂`, `m₁ = n₁ - n₂`; the hexagon named by its left z-link `p` has right, upper, lower z-links `p + m₁ = p + (1, 0)`, `p + n₁ = p + (1, 1)`, `p - n₂ = p - (0, 1)`; periods `L m₁` and `L m₂`, `m₂ = n₁ + n₂`. -/
noncomputable def hexagonOp (p : ZMod L × ZMod (2 * L)) :
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) :=
  Quantum.pauliY p * Quantum.pauliY (p + (1, 0)) *
    Quantum.pauliZ (p + (1, 1)) * Quantum.pauliZ (p - (0, 1))

/-- The effective Hamiltonian `H_eff = -(J_x² J_y² / (16 |J_z|³)) ∑_p Q_p` of the honeycomb model
with couplings `J_x`, `J_y`, `J_z`, the sum running over all hexagons `p` of the periodic lattice:
formula (37) of Kitaev's paper, which he obtains in fourth-order perturbation theory for `|J_z|`
much larger than `|J_x|` and `|J_y|`. The formula is used for all real couplings; for `J_z = 0`,
outside the regime of the source, the coefficient is `0`, by the convention `x / 0 = 0`.

See more: kitaev-anyons p.21
Convention: the formula is taken for all real couplings; at J_z = 0, outside the regime of the source (|J_z| much larger than |J_x|, |J_y|), the coefficient is 0, the value of a division by zero. -/
noncomputable def effectiveHamiltonian (Jx Jy Jz : ℝ) :
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) :=
  -((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) • ∑ p : ZMod L × ZMod (2 * L), hexagonOp L p)

end Honeycomb
