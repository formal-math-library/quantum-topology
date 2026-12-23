import Canon.Honeycomb.EffectiveModel.Statements
import Canon.Lemmas.Honeycomb.FourthOrder
import Canon.Lemmas.Honeycomb.ToricRotation

/-!
# The honeycomb model with dominant `J_z` is the toric code: proof

The term of fourth order is the product `Υ† V G₀′ V G₀′ V G₀′ V Υ`, which is computed in
`Canon.Lemmas.Honeycomb.FourthOrder` as a sum over four-tuples of links. The conjugation into the
toric code by the transformation `Honeycomb.linkRotation` of formula (38) is proved in
`Canon.Lemmas.Honeycomb.ToricRotation` for every pair of rotations of which the one on the
horizontal links carries `σʸ` to `σˣ` and fixes `σᶻ`, and the one on the vertical links carries
`σᶻ` to `σˣ` and `σʸ` to `σᶻ`: a hexagon whose left `z`-link sits on a horizontal link becomes a
vertex operator, and one whose left `z`-link sits on a vertical link becomes a face operator. Here
the rotations are the quarter turn about the `z` axis and the third of a turn about the diagonal
axis.
-/

namespace Honeycomb

open Quantum

/-- Kitaev's formulas (37)–(39): the effective Hamiltonian of the honeycomb model, carried to the
links of the square lattice `Λ′`, is conjugated into the toric code Hamiltonian by a product of
one-spin rotations, one for the horizontal links and one for the vertical links: the quarter turn
about the `z` axis and the third of a turn about the diagonal axis. -/
theorem exists_rotations_conj_effectiveHamiltonian (L : ℕ) [NeZero L] (Jx Jy Jz : ℝ) :
    ∃ X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ,
      linkRotation L X Y ∈ unitary _ ∧
      linkRotation L X Y * Quantum.relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
          star (linkRotation L X Y) =
        ToricCode.hamiltonian L (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))
          (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) :=
  ⟨⟨quarterTurnZ, quarterTurnZ_mem⟩, ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩,
    linkRotation_mem_unitary L _ _,
    conj_linkRotation_relabel_effectiveHamiltonian L ⟨quarterTurnZ, quarterTurnZ_mem⟩
      ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ quarterTurnZ_conj_sigmaY quarterTurnZ_conj_sigmaZ
      thirdTurnDiagonal_conj_sigmaZ thirdTurnDiagonal_conj_sigmaY Jx Jy Jz⟩

/-- The term of fourth order of the perturbation theory is the product
`Υ† V G₀′ V G₀′ V G₀′ V Υ`. -/
theorem perturbationTerm_four_eq_comp (L : ℕ) [NeZero L] (Jx Jy Jz : ℝ) :
    perturbationTerm L Jx Jy Jz 4 =
      (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) := by
  simp only [perturbationTerm, pow_succ, pow_zero, one_mul, mul_assoc]

/-- The toric code as the limit of the honeycomb model with dominant `J_z`: the hexagon operator
represents the plaquette operator on the effective spins, the term of fourth order of the
perturbation theory is a constant plus the effective Hamiltonian for `L ≥ 3`, and rotations of the
spins conjugate the effective Hamiltonian into the toric code Hamiltonian.

Route: the source computes the fourth order by summing the 24 terms of each hexagon and cites no
other result. Here the term of fourth order is the product `Υ† V G₀′ V G₀′ V G₀′ V Υ`
(`Honeycomb.perturbationTerm_four_eq_comp`), the perturbation is a sum of link operators
(`Honeycomb.hamiltonian_eq_sum_linkOp`) and the fourth-order term a sum over four-tuples of links
(`Honeycomb.adjoint_comp_fourthOrder_sum`, the two outer Green functions having the value
`-1 / (4 |J_z|)` by `Honeycomb.adjoint_comp_linkOp_green_eq`); a four-tuple that brings the ground
states back to ground states consists of two pairs of equal links or of the four links around a
hexagon (`Honeycomb.pairedOrHex_of_linkDefect_eq_zero`, where `L ≥ 3` is used); the former give
constants (`Honeycomb.isScalar_fourTerm`), and the four-tuples of one hexagon add up to a constant
and a multiple of `Q_p` (`Honeycomb.adjoint_comp_midOrder_hexagon`, from the commutation relations
of the four link operators in `Honeycomb.hex_core` and their product
`Honeycomb.adjoint_comp_hexagon_links`); the sum is assembled in
`Honeycomb.exists_fourthOrder_eq_effectiveHamiltonian`. `W_p Υ = Υ Q_p` is
`Honeycomb.plaquetteOp_comp_embedding`, and the reduction to the toric code, formulas (37)–(39), is
`Honeycomb.exists_rotations_conj_effectiveHamiltonian`, from
`Honeycomb.conj_linkRotation_relabel_effectiveHamiltonian`. As in the source, both signs of `J_z`
are treated and the constant is not computed. Departure: a periodic lattice of finite size, with
`L ≥ 3` for the fourth order. -/
theorem fourthOrder_effectiveHamiltonian_toricCode_proved (L : ℕ) [NeZero L] (Jx Jy Jz : ℝ) :
    (∀ p, (plaquetteOp L p).comp (embedding L Jz) = (embedding L Jz).comp (hexagonOp L p)) ∧
    (3 ≤ L → ∃ c : ℝ, perturbationTerm L Jx Jy Jz 4 = c • 1 + effectiveHamiltonian L Jx Jy Jz) ∧
    ∃ X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ,
      linkRotation L X Y ∈ unitary _ ∧
      linkRotation L X Y * Quantum.relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
          star (linkRotation L X Y) =
        ToricCode.hamiltonian L (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))
          (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) :=
  ⟨fun p => plaquetteOp_comp_embedding L Jz p,
    fun hL => by
      rw [perturbationTerm_four_eq_comp]
      exact exists_fourthOrder_eq_effectiveHamiltonian L hL Jx Jy Jz,
    exists_rotations_conj_effectiveHamiltonian L Jx Jy Jz⟩

end Honeycomb
