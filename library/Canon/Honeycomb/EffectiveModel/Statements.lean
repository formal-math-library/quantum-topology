import Canon.Honeycomb.EffectiveModel
import Canon.Honeycomb.LinkEquiv
import Canon.Honeycomb.LinkRotation
import Canon.Honeycomb.Model
import Canon.Honeycomb.PerturbationTheory
import Canon.Quantum.Relabel
import Canon.ToricCode
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The honeycomb model with dominant `J_z` is the toric code: statement

Kitaev's perturbation theory for the honeycomb model with `|J_z|` much larger than `|J_x|` and
`|J_y|`, and his formulas (37)–(39). The term of fourth order in the perturbation is, up to a
constant, the effective Hamiltonian `-J_eff ∑_p Q_p`, where `Q_p` is the plaquette operator `W_p`
of the honeycomb model read on the effective spins and `J_eff = J_x² J_y² / (16 |J_z|³)`; and on
the links of the square lattice `Λ′` a product of one-spin rotations, one rotation for the
horizontal links and one for the vertical links, conjugates the effective Hamiltonian into the
toric code Hamiltonian with both couplings equal to `J_eff`.
-/

namespace Honeycomb

/-- The toric code as the limit of the honeycomb model with dominant `J_z`, on the periodic
lattice with `2 L²` `z`-links. Here `Υ` is the embedding of the effective spins onto the ground
states of the main part `H₀` of the honeycomb Hamiltonian, `V` is the perturbation (the
Hamiltonian with `J_z = 0`), and `G₀′ = G₀′(E₀)` is the Green function of `H₀` on its excited
states, taken at the ground state energy `E₀` of `H₀`.

* The hexagon operator `Q_p = σʸσʸσᶻσᶻ` is the effective spin representation of the plaquette
  operator `W_p` of the honeycomb model: `W_p Υ = Υ Q_p`.
* For `L ≥ 3`, the term `H_eff^(4) = Υ† V G₀′ V G₀′ V G₀′ V Υ` of fourth order in `V` of the
  perturbation theory is a constant plus the effective Hamiltonian `H_eff = -J_eff ∑_p Q_p`, with
  `J_eff = J_x² J_y² / (16 |J_z|³)`.
* `H_eff`, carried to the links of the `L × L` square lattice `Λ′` by the identification of the
  effective spins with these links, is conjugated into the toric code: there are two rotations
  `X` and `Y` in `SU(2)` such that the transformation `U` of formula (38), the product of the
  one-spin rotations `X` on every horizontal link and `Y` on every vertical link, is unitary and
  `U H_eff U† = -J_eff (∑_s A_s + ∑_p B_p)`, the toric code Hamiltonian with both couplings equal
  to `J_eff`.

Catalogue: qt-prop-toric-code
Convention: periodic lattice with periods `L m₁`, `L m₂`; at `J_z = 0`, outside the source's regime, `J_eff` is `0`, the value of a division by zero, and `G₀′` is `0`; the fourth-order formula is stated for `L ≥ 3`: on smaller tori products of four link terms that wind around the torus add terms.
First proved or stated (we believe): Kitaev (2006), Anyons in an exactly solved model and beyond. -/
theorem fourthOrder_effectiveHamiltonian_toricCode (L : ℕ) [NeZero L] (Jx Jy Jz : ℝ) :
    (∀ p, (plaquetteOp L p).comp (embedding L Jz) = (embedding L Jz).comp (hexagonOp L p)) ∧
    (3 ≤ L → ∃ c : ℝ, perturbationTerm L Jx Jy Jz 4 = c • 1 + effectiveHamiltonian L Jx Jy Jz) ∧
    ∃ X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ,
      linkRotation L X Y ∈ unitary _ ∧
      linkRotation L X Y * Quantum.relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
          star (linkRotation L X Y) =
        ToricCode.hamiltonian L (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))
          (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) :=
  sorry

end Honeycomb
