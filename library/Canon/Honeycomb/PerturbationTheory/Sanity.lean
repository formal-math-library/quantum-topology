import Canon.Honeycomb.EffectiveModel
import Canon.Honeycomb.Model.Sanity
import Canon.Honeycomb.PerturbationTheory
import Canon.Lemmas.Honeycomb.FourthOrder
import Canon.Lemmas.Honeycomb.LowOrders
import Canon.Lemmas.Honeycomb.SelfEnergy

/-!
# Tests for the terms of the perturbation theory of the honeycomb model

The terms `H_eff^(n)` are tested against the items of Kitaev's calculation: the zeroth order is
the ground state energy `E₀ = -N |J_z|` of the main part `H₀`, which `H₀` has on the ground
states; the first and third orders vanish, and so does every odd order; the second order is the
constant `-N (J_x² + J_y²) / (4 |J_z|)` on a torus with `L ≥ 2`; and the fourth order is the
product `Υ† V G₀′ V G₀′ V G₀′ V Υ`, a constant plus the effective Hamiltonian on a torus with
`L ≥ 3`. The matrix elements of the first two orders are those of the source: the second order
is the sum over the excited states of `⟨a|V|j⟩ ⟨j|V|b⟩ / (E₀ - E_j)`. The term of order `n` is
homogeneous of degree `n` in the couplings `J_x`, `J_y` of the perturbation. At `J_z = 0` every
term vanishes.

The terms of orders `n ≥ 1` are the terms of the series (36) for the self-energy `Σ(E)` at
`E = E₀`. The series is tested against the Hamiltonian `H` itself, for `J_z ≠ 0` and
`‖G₀′(E) V‖ < 1`, which holds for small `J_x`, `J_y` and makes the series converge. For an energy
`E` that is not an excited level of `H₀`, the Green function `Υ† (E - H)⁻¹ Υ` is the inverse of
`E - E₀ - Σ(E)`, and an energy at which `E - E₀ - Σ(E)` is degenerate is an eigenvalue of `H`. At
`E = E₀` these say: the Green function is the inverse of minus the sum `Σ(E₀)` of the terms of
all orders `n ≥ 1`; if `Σ(E₀)` kills a non-zero vector then `E₀` is an eigenvalue of `H`; the wave
operator `Ψ = (1 + G₀′ V + (G₀′ V)² + ⋯) Υ` satisfies the Dyson equation `(H - E₀) Ψ = Υ Σ(E₀)`;
and the sum of the terms of all orders is the compression `Υ† H Ψ`.
-/

namespace Honeycomb

namespace PerturbationTheoryTest

open Quantum

variable (L : ℕ) [NeZero L]

/-! ### The zeroth order -/

/-- The zeroth order is the constant `E₀ = -N |J_z|`, where `N = 2 L²` is the number of
`z`-links. -/
theorem perturbationTerm_zero (Jx Jy Jz : ℝ) :
    perturbationTerm L Jx Jy Jz 0 = (-(2 * (L : ℝ) ^ 2 * |Jz|)) • 1 :=
  rfl

/-- The zeroth order is the main part `H₀` of the Hamiltonian on its ground states:
`H₀ Υ = Υ H_eff^(0)`. -/
theorem hamiltonian_main_comp_embedding_eq (Jx Jy Jz : ℝ) :
    (hamiltonian L 0 0 Jz).comp (embedding L Jz) =
      (embedding L Jz).comp (perturbationTerm L Jx Jy Jz 0) := by
  rw [ModelTest.hamiltonian_main_comp_embedding]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [perturbationTerm]

/-! ### The odd orders -/

/-- Item 1 of the calculation: the first order `Υ† V Υ` is `0`. -/
theorem perturbationTerm_one (Jx Jy Jz : ℝ) : perturbationTerm L Jx Jy Jz 1 = 0 := by
  simpa only [perturbationTerm, mul_zero] using adjoint_comp_oddOrder L Jx Jy Jz 0

/-- Item 3 of the calculation: the third order `Υ† V G₀′ V G₀′ V Υ` is `0`. -/
theorem perturbationTerm_three (Jx Jy Jz : ℝ) : perturbationTerm L Jx Jy Jz 3 = 0 := by
  simpa only [perturbationTerm, mul_one] using adjoint_comp_oddOrder L Jx Jy Jz 1

/-- Every term of odd order is `0`. -/
theorem perturbationTerm_odd (Jx Jy Jz : ℝ) (k : ℕ) :
    perturbationTerm L Jx Jy Jz (2 * k + 1) = 0 :=
  adjoint_comp_oddOrder L Jx Jy Jz k

/-! ### The second order -/

/-- Item 2 of the calculation: on a torus with `L ≥ 2` the second order `Υ† V G₀′ V Υ` is the
constant `-N (J_x² + J_y²) / (4 |J_z|)`, where `N = 2 L²` is the number of `z`-links. -/
theorem perturbationTerm_two (hL : 2 ≤ L) (Jx Jy Jz : ℝ) :
    perturbationTerm L Jx Jy Jz 2 =
      (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|)))) • 1 := by
  rw [← adjoint_comp_secondOrder L hL Jx Jy Jz]
  simp only [perturbationTerm, pow_one, mul_assoc]

/-- The value of the source: for `J_z > 0` the second order is `-N (J_x² + J_y²) / (4 J_z)`. -/
theorem perturbationTerm_two_of_pos (hL : 2 ≤ L) (Jx Jy : ℝ) {Jz : ℝ} (hJz : 0 < Jz) :
    perturbationTerm L Jx Jy Jz 2 = (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * Jz)))) • 1 := by
  rw [perturbationTerm_two L hL, abs_of_pos hJz]

/-- The case `J_z < 0` of the source: the second order is the same with `J_z` replaced by
`|J_z| = -J_z`. -/
theorem perturbationTerm_two_of_neg (hL : 2 ≤ L) (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz < 0) :
    perturbationTerm L Jx Jy Jz 2 =
      (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * -Jz)))) • 1 := by
  rw [perturbationTerm_two L hL, abs_of_neg hJz]

/-- An example: on the `2 × 2` torus, which has eight `z`-links, with `J_x = J_y = 1` and
`J_z = 4` the second order is the constant `-1`. -/
theorem perturbationTerm_two_example : perturbationTerm 2 1 1 4 2 = (-1 : ℝ) • 1 := by
  rw [perturbationTerm_two 2 le_rfl]
  norm_num

/-! ### Matrix elements

The formulas of the source for the matrix elements of the first two orders between basis vectors
`|a⟩`, `|b⟩` of the effective spins: `⟨a|H_eff^(1)|b⟩ = ⟨a|V|b⟩` and
`⟨a|H_eff^(2)|b⟩ = ∑′_j ⟨a|V|j⟩ ⟨j|V|b⟩ / (E₀ - E_j)`, where `|a⟩` and `|b⟩` stand for the ground
states `Υ|a⟩` and `Υ|b⟩` and the sum is over the excited basis states `|j⟩` of the main part. -/

/-- The matrix elements of the first order are those of the perturbation between the ground
states: `⟨a|H_eff^(1)|b⟩ = ⟨Υ a|V|Υ b⟩`. -/
theorem inner_perturbationTerm_one (Jx Jy Jz : ℝ) (a b : ZMod L × ZMod (2 * L) → ZMod 2) :
    inner ℂ (EuclideanSpace.single a (1 : ℂ))
        (perturbationTerm L Jx Jy Jz 1 (EuclideanSpace.single b 1)) =
      inner ℂ (embedding L Jz (EuclideanSpace.single a 1))
        (hamiltonian L Jx Jy 0 (embedding L Jz (EuclideanSpace.single b 1))) := by
  simp only [perturbationTerm, pow_zero, mul_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- The matrix elements of the second order are the sum over the excited basis states `|s⟩` of the
main part, of energy `E_s ≠ E₀`, of `⟨Υ a|V|s⟩ ⟨s|V|Υ b⟩ / (E₀ - E_s)`. -/
theorem inner_perturbationTerm_two (Jx Jy Jz : ℝ) (a b : ZMod L × ZMod (2 * L) → ZMod 2) :
    inner ℂ (EuclideanSpace.single a (1 : ℂ))
        (perturbationTerm L Jx Jy Jz 2 (EuclideanSpace.single b 1)) =
      ∑ s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2,
        if mainEnergy L Jz s = groundEnergy L Jz then 0
        else
          inner ℂ (embedding L Jz (EuclideanSpace.single a 1))
              (hamiltonian L Jx Jy 0 (EuclideanSpace.single s 1)) *
            inner ℂ (EuclideanSpace.single s (1 : ℂ))
              (hamiltonian L Jx Jy 0 (embedding L Jz (EuclideanSpace.single b 1))) /
            ((groundEnergy L Jz - mainEnergy L Jz s : ℝ) : ℂ) := by
  have h1 : inner ℂ (EuclideanSpace.single a (1 : ℂ))
      (perturbationTerm L Jx Jy Jz 2 (EuclideanSpace.single b 1)) =
      inner ℂ (ContinuousLinearMap.adjoint (hamiltonian L Jx Jy 0)
          (embedding L Jz (EuclideanSpace.single a 1)))
        (excitedGreen L Jz (groundEnergy L Jz)
          (hamiltonian L Jx Jy 0 (embedding L Jz (EuclideanSpace.single b 1)))) := by
    simp only [perturbationTerm, pow_one, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hG : (excitedGreen L Jz (groundEnergy L Jz)
      (hamiltonian L Jx Jy 0 (embedding L Jz (EuclideanSpace.single b 1)))).ofLp s =
      (if mainEnergy L Jz s = groundEnergy L Jz then (0 : ℂ)
        else ((groundEnergy L Jz - mainEnergy L Jz s : ℝ) : ℂ)⁻¹) *
        (hamiltonian L Jx Jy 0 (embedding L Jz (EuclideanSpace.single b 1))).ofLp s := by
    simp only [excitedGreen, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [hG, ← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left]
  split_ifs
  · simp
  · simp only [RCLike.inner_apply, map_one, one_mul, div_eq_mul_inv]
    ring

/-! ### The fourth order -/

/-- The fourth order is the product `Υ† V G₀′ V G₀′ V G₀′ V Υ` of item 4 of the calculation. -/
theorem perturbationTerm_four_eq (Jx Jy Jz : ℝ) :
    perturbationTerm L Jx Jy Jz 4 =
      (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) := by
  simp only [perturbationTerm, pow_succ, pow_zero, one_mul, mul_assoc]

/-- Item 4 of the calculation: on a torus with `L ≥ 3` the fourth order is a constant plus the
effective Hamiltonian `-J_eff ∑_p Q_p`. -/
theorem perturbationTerm_four (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, perturbationTerm L Jx Jy Jz 4 = c • 1 + effectiveHamiltonian L Jx Jy Jz := by
  rw [perturbationTerm_four_eq]
  exact exists_fourthOrder_eq_effectiveHamiltonian L hL Jx Jy Jz

/-- Item 4 of the calculation and formula (37), written out: on a torus with `L ≥ 3` the fourth
order is `const - (J_x² J_y² / (16 |J_z|³)) ∑_p Q_p`, where `Q_p` is `σʸ σʸ σᶻ σᶻ` on the
`z`-links to the left, to the right, above and below the hexagon `p`. -/
theorem perturbationTerm_four_sum (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, perturbationTerm L Jx Jy Jz 4 =
      c • 1 - (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) • ∑ p : ZMod L × ZMod (2 * L),
        pauliY p * pauliY (p + (1, 0)) * pauliZ (p + (1, 1)) * pauliZ (p - (0, 1)) := by
  obtain ⟨c, hc⟩ := perturbationTerm_four L hL Jx Jy Jz
  refine ⟨c, ?_⟩
  rw [hc, effectiveHamiltonian, sub_eq_add_neg]
  rfl

/-! ### The order in the perturbation -/

/-- The perturbation is linear in its couplings: scaling `J_x` and `J_y` by `t` scales `V`. -/
theorem hamiltonian_smul (t Jx Jy : ℝ) :
    hamiltonian L (t * Jx) (t * Jy) 0 = t • hamiltonian L Jx Jy 0 := by
  unfold hamiltonian
  module

omit [NeZero L] in
/-- Scaling `v` by `c` multiplies the product `v (g v)ⁿ` by `cⁿ⁺¹`. -/
theorem smul_mul_pow {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (c : ℂ) (v g : R) (n : ℕ) :
    c • v * (g * c • v) ^ n = c ^ (n + 1) • (v * (g * v) ^ n) := by
  rw [mul_smul_comm, smul_pow, smul_mul_smul_comm, ← pow_succ']

/-- The term of order `n` is of order `n` in the perturbation: scaling the couplings `J_x` and
`J_y` of `V` by `t` multiplies it by `tⁿ`. -/
theorem perturbationTerm_smul (t Jx Jy Jz : ℝ) (n : ℕ) :
    perturbationTerm L (t * Jx) (t * Jy) Jz n = t ^ n • perturbationTerm L Jx Jy Jz n := by
  cases n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n =>
    have h : hamiltonian L (t * Jx) (t * Jy) 0 = (t : ℂ) • hamiltonian L Jx Jy 0 :=
      (hamiltonian_smul L t Jx Jy).trans (Complex.coe_smul t (hamiltonian L Jx Jy 0)).symm
    simp only [perturbationTerm]
    rw [h, smul_mul_pow (t : ℂ) (hamiltonian L Jx Jy 0) (excitedGreen L Jz (groundEnergy L Jz)) n,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Complex.ofReal_pow]
    exact Complex.coe_smul (t ^ (n + 1)) (perturbationTerm L Jx Jy Jz (n + 1))

/-! ### The case `J_z = 0` -/

/-- For `J_z = 0` the ground state energy `E₀` and the Green function `G₀′` are `0`, and every
term is `0`. -/
theorem perturbationTerm_zero_coupling (Jx Jy : ℝ) (n : ℕ) : perturbationTerm L Jx Jy 0 n = 0 := by
  have h : excitedGreen L 0 (groundEnergy L 0) = 0 := by
    simp [excitedGreen, mainEnergy, groundEnergy]
  match n with
  | 0 =>
    have h0 : groundEnergy L 0 = 0 := by simp [groundEnergy]
    simp only [perturbationTerm, h0]
    exact zero_smul ℝ (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))
  | 1 => exact perturbationTerm_one L Jx Jy 0
  | n + 2 => simp [perturbationTerm, h, pow_succ]

/-! ### The self-energy and the Green function -/

/-- For `J_z ≠ 0` and an energy `E` that is not an excited level of `H₀`, the Green function
inverts `E - H₀` on the orthogonal complement of the ground states:
`(E - H₀) G₀′(E) = 1 - Υ Υ†`. -/
theorem sub_main_mul_excitedGreen {Jz : ℝ} (hJz : Jz ≠ 0) {E : ℝ}
    (hE : ∀ s, mainEnergy L Jz s = E → mainEnergy L Jz s = groundEnergy L Jz) :
    (E • 1 - hamiltonian L 0 0 Jz) * excitedGreen L Jz E =
      1 - (embedding L Jz).comp (ContinuousLinearMap.adjoint (embedding L Jz)) := by
  refine ext_single fun s => ?_
  have h1 := ModelTest.smul_one_sub_main_single L Jz E s
    ((if mainEnergy L Jz s = groundEnergy L Jz then (0 : ℂ)
      else ((E - mainEnergy L Jz s : ℝ) : ℂ)⁻¹) * 1)
  rw [mul_apply_eq_comp, excitedGreen_single, h1, _root_.sub_apply (1 : _ →L[ℂ] _),
    one_apply_eq_self, ContinuousLinearMap.comp_apply, embedding_adjoint_single L hJz]
  by_cases h : mainEnergy L Jz s = groundEnergy L Jz
  · rw [if_pos h, if_pos h, sub_self]
    ext y
    simp
  · rw [if_neg h, if_neg h, sub_zero]
    have h0 : ((E - mainEnergy L Jz s : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
      exact fun h' => h (hE s h'.symm)
    rw [mul_one, mul_inv_cancel₀ h0]

/-- For small couplings `J_x`, `J_y` of the perturbation, the regime of the source, the operator
`G₀′(E) V` has norm less than `1`: this holds for the couplings `t J_x`, `t J_y` with `|t|` below
a positive bound. -/
theorem exists_norm_excitedGreen_mul_hamiltonian_lt_one (Jx Jy Jz E : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖excitedGreen L Jz E * hamiltonian L (t * Jx) (t * Jy) 0‖ < 1 := by
  have hc : 0 < ‖excitedGreen L Jz E * hamiltonian L Jx Jy 0‖ + 1 := by positivity
  refine ⟨(‖excitedGreen L Jz E * hamiltonian L Jx Jy 0‖ + 1)⁻¹, inv_pos.mpr hc, fun t ht => ?_⟩
  rw [hamiltonian_smul, ← ofReal_smul_eq_smul, mul_smul_comm, norm_smul, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : |t| * (‖excitedGreen L Jz E * hamiltonian L Jx Jy 0‖ + 1) < 1 := by
    have h := mul_lt_mul_of_pos_right ht hc
    rwa [inv_mul_cancel₀ hc.ne'] at h
  nlinarith [abs_nonneg t, norm_nonneg (excitedGreen L Jz E * hamiltonian L Jx Jy 0)]

/-- For `‖G₀′(E₀) V‖ < 1` the series of the terms of orders `n ≥ 1`, the self-energy `Σ(E₀)`,
converges. -/
theorem summable_perturbationTerm (Jx Jy Jz : ℝ)
    (hV : ‖excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0‖ < 1) :
    Summable fun n : ℕ => perturbationTerm L Jx Jy Jz (n + 1) :=
  summable_adjoint_comp_mul_pow_comp _ _ hV

/-- In the regime of the source, small couplings `J_x`, `J_y` of the perturbation, the series of
the terms of orders `n ≥ 1` converges: it does for the couplings `t J_x`, `t J_y` with `|t|` below
a positive bound. -/
theorem exists_summable_perturbationTerm (Jx Jy Jz : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      Summable fun n : ℕ => perturbationTerm L (t * Jx) (t * Jy) Jz (n + 1) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_excitedGreen_mul_hamiltonian_lt_one L Jx Jy Jz (groundEnergy L Jz)
  exact ⟨δ, hδ, fun t ht => summable_perturbationTerm L _ _ Jz (h t ht)⟩

/-- Kitaev's formula for the Green function `Υ† (E - H)⁻¹ Υ` of the honeycomb Hamiltonian on the
effective spins: it is the inverse of `E - E₀ - Σ(E)`, where the self-energy is the series (36),
`Σ(E) = Υ† (V + V G₀′(E) V + V G₀′(E) V G₀′(E) V + ⋯) Υ`. Here `J_z ≠ 0`, the energy `E` is not an
excited level of `H₀`, the series converges because `‖G₀′(E) V‖ < 1`, and `S` is the resolvent
`(E - H)⁻¹`. -/
theorem green_mul_sub_selfEnergy (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0) {E : ℝ}
    (hE : ∀ s, mainEnergy L Jz s = E → mainEnergy L Jz s = groundEnergy L Jz)
    (hV : ‖excitedGreen L Jz E * hamiltonian L Jx Jy 0‖ < 1)
    (S : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (hS : S * (E • 1 - hamiltonian L Jx Jy Jz) = 1) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp (S.comp (embedding L Jz)) *
      ((E - groundEnergy L Jz) • 1 -
        ∑' n : ℕ, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
          ((hamiltonian L Jx Jy 0 * (excitedGreen L Jz E * hamiltonian L Jx Jy 0) ^ n).comp
            (embedding L Jz))) = 1 := by
  have hH₀ : (hamiltonian L 0 0 Jz).comp (embedding L Jz) =
      ((groundEnergy L Jz : ℝ) : ℂ) • embedding L Jz := by
    rw [ModelTest.hamiltonian_main_comp_embedding, ofReal_smul_eq_smul]
  have hS' : S * (((E : ℝ) : ℂ) • 1 - (hamiltonian L 0 0 Jz + hamiltonian L Jx Jy 0)) = 1 := by
    rw [ofReal_smul_eq_smul, ← ModelTest.hamiltonian_eq_add]
    exact hS
  have h := adjoint_resolvent_mul_sub_selfEnergy
    (ModelTest.adjoint_embedding_comp_embedding L Jz) hH₀
    (by rw [ofReal_smul_eq_smul]; exact sub_main_mul_excitedGreen L hJz hE)
    (adjoint_embedding_comp_excitedGreen L Jz E) (mul_neg_geom_series _ hV) hS'
  rw [adjoint_comp_mul_tsum_pow_comp _ _ hV, ← Complex.ofReal_sub, ofReal_smul_eq_smul] at h
  exact h

/-- The energy levels of the honeycomb Hamiltonian as the energies `E` at which `E - E₀ - Σ(E)` is
degenerate: a non-zero vector of the effective spins killed by `E - E₀ - Σ(E)`, with the
self-energy `Σ(E)` of (36), makes `E` an eigenvalue of `H`. -/
theorem hasEigenvalue_of_sub_selfEnergy_apply_eq_zero (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0) {E : ℝ}
    (hE : ∀ s, mainEnergy L Jz s = E → mainEnergy L Jz s = groundEnergy L Jz)
    (hV : ‖excitedGreen L Jz E * hamiltonian L Jx Jy 0‖ < 1)
    {φ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)} (hφ0 : φ ≠ 0)
    (hφ : ((E - groundEnergy L Jz) • (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) -
      ∑' n : ℕ, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * (excitedGreen L Jz E * hamiltonian L Jx Jy 0) ^ n).comp
          (embedding L Jz))) φ = 0) :
    Module.End.HasEigenvalue
      (hamiltonian L Jx Jy Jz : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →ₗ[ℂ]
        EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) (E : ℂ) := by
  have hH₀ : (hamiltonian L 0 0 Jz).comp (embedding L Jz) =
      ((groundEnergy L Jz : ℝ) : ℂ) • embedding L Jz := by
    rw [ModelTest.hamiltonian_main_comp_embedding, ofReal_smul_eq_smul]
  have hφ' : ((((E : ℝ) : ℂ) - ((groundEnergy L Jz : ℝ) : ℂ)) •
      (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) -
      (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 *
          ∑' n : ℕ, (excitedGreen L Jz E * hamiltonian L Jx Jy 0) ^ n).comp (embedding L Jz))) φ =
      0 := by
    rw [adjoint_comp_mul_tsum_pow_comp _ _ hV, ← Complex.ofReal_sub, ofReal_smul_eq_smul]
    exact hφ
  obtain ⟨h1, h2⟩ := waveOperator_apply_of_sub_selfEnergy_apply_eq_zero
    (ModelTest.adjoint_embedding_comp_embedding L Jz) hH₀
    (by rw [ofReal_smul_eq_smul]; exact sub_main_mul_excitedGreen L hJz hE)
    (adjoint_embedding_comp_excitedGreen L Jz E) (mul_neg_geom_series _ hV) hφ'
  rw [← ModelTest.hamiltonian_eq_add] at h1
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (∑' n : ℕ,
    (excitedGreen L Jz E * hamiltonian L Jx Jy 0) ^ n) (embedding L Jz φ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact h1
  · intro h0
    apply hφ0
    rw [← h2, h0, map_zero]

/-- At `E = E₀`, the energy of the perturbation theory: the Green function `Υ† (E₀ - H)⁻¹ Υ` of
the honeycomb Hamiltonian is the inverse of `-Σ(E₀) = E₀ - H_eff`, where the self-energy `Σ(E₀)`
is the sum of the terms `H_eff^(n)` of all orders `n ≥ 1` and `H_eff = E₀ + Σ(E₀)`. -/
theorem green_mul_tsum_perturbationTerm (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0)
    (hV : ‖excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0‖ < 1)
    (S : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (hS : S * (groundEnergy L Jz • 1 - hamiltonian L Jx Jy Jz) = 1) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp (S.comp (embedding L Jz)) *
      ∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1) = -1 := by
  have h := green_mul_sub_selfEnergy L Jx Jy hJz (fun _ h => h) hV S hS
  rw [sub_self, zero_smul, zero_sub] at h
  have h' : (ContinuousLinearMap.adjoint (embedding L Jz)).comp (S.comp (embedding L Jz)) *
      ∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1) =
      -((ContinuousLinearMap.adjoint (embedding L Jz)).comp (S.comp (embedding L Jz)) *
        -∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1)) := by
    change _ = -((ContinuousLinearMap.adjoint (embedding L Jz)).comp
      (S.comp (embedding L Jz))).comp (-∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1))
    rw [ContinuousLinearMap.comp_neg, neg_neg]
    rfl
  exact h'.trans (congrArg Neg.neg h)

/-- The Dyson equation at `E = E₀`, for `J_z ≠ 0` and `‖G₀′ V‖ < 1`: on the wave operator
`Ψ = (1 + G₀′ V + (G₀′ V)² + ⋯) Υ` the Hamiltonian acts by `(H - E₀) Ψ = Υ Σ(E₀)`, where the
self-energy `Σ(E₀)` is the sum of the terms of all orders `n ≥ 1`. -/
theorem hamiltonian_sub_comp_waveOperator (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0)
    (hV : ‖excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0‖ < 1) :
    (hamiltonian L Jx Jy Jz - groundEnergy L Jz • 1).comp
        ((∑' n : ℕ, (excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0) ^ n).comp
          (embedding L Jz)) =
      (embedding L Jz).comp (∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1)) := by
  have hH₀ : (hamiltonian L 0 0 Jz).comp (embedding L Jz) =
      ((groundEnergy L Jz : ℝ) : ℂ) • embedding L Jz := by
    rw [ModelTest.hamiltonian_main_comp_embedding, ofReal_smul_eq_smul]
  have h := dyson_comp hH₀
    (by rw [ofReal_smul_eq_smul]; exact sub_main_mul_excitedGreen L hJz (fun _ h => h))
    (mul_neg_geom_series _ hV)
  rw [adjoint_comp_mul_tsum_pow_comp _ _ hV, sub_self, zero_smul, zero_sub,
    ofReal_smul_eq_smul, ← ModelTest.hamiltonian_eq_add, ContinuousLinearMap.comp_neg] at h
  have h' := congrArg Neg.neg h
  rw [neg_neg, ← ContinuousLinearMap.neg_comp, neg_sub] at h'
  exact h'

/-- The effective Hamiltonian `H_eff = E₀ + Σ(E₀)`, the sum of the terms of all orders, is the
compression `Υ† H Ψ` of the Hamiltonian between the ground states of `H₀` and the wave operator
`Ψ = (1 + G₀′ V + (G₀′ V)² + ⋯) Υ`. -/
theorem adjoint_comp_hamiltonian_comp_waveOperator (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0)
    (hV : ‖excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0‖ < 1) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp ((hamiltonian L Jx Jy Jz).comp
        ((∑' n : ℕ, (excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0) ^ n).comp
          (embedding L Jz))) =
      perturbationTerm L Jx Jy Jz 0 + ∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun (hamiltonian_sub_comp_waveOperator L Jx Jy hJz hV) v
  have h2 := DFunLike.congr_fun (adjoint_comp_waveOperator
    (ModelTest.adjoint_embedding_comp_embedding L Jz)
    (adjoint_embedding_comp_excitedGreen L Jz (groundEnergy L Jz)) (mul_neg_geom_series _ hV)) v
  have h3 := DFunLike.congr_fun (ModelTest.adjoint_embedding_comp_embedding L Jz)
    ((∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1)) v)
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, smul_apply,
    one_apply_eq_self] at h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, _root_.add_apply, sub_eq_iff_eq_add.mp h1, map_add,
    ContinuousLinearMap.map_smul_of_tower, h3, h2, add_comm]
  rfl

/-- The energy levels of the honeycomb Hamiltonian as the energies at which `E - E₀ - Σ(E)` is
degenerate, at `E = E₀`: if the self-energy `Σ(E₀)`, the sum of the terms of all orders `n ≥ 1`,
kills a non-zero vector of the effective spins, then `E₀` is an eigenvalue of `H`. -/
theorem hasEigenvalue_of_tsum_perturbationTerm_apply_eq_zero (Jx Jy : ℝ) {Jz : ℝ} (hJz : Jz ≠ 0)
    (hV : ‖excitedGreen L Jz (groundEnergy L Jz) * hamiltonian L Jx Jy 0‖ < 1)
    {φ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)} (hφ0 : φ ≠ 0)
    (hφ : (∑' n : ℕ, perturbationTerm L Jx Jy Jz (n + 1)) φ = 0) :
    Module.End.HasEigenvalue
      (hamiltonian L Jx Jy Jz : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →ₗ[ℂ]
        EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
      ((groundEnergy L Jz : ℝ) : ℂ) := by
  refine hasEigenvalue_of_sub_selfEnergy_apply_eq_zero L Jx Jy hJz (fun _ h => h) hV hφ0 ?_
  have h0 : (groundEnergy L Jz - groundEnergy L Jz) •
      (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) = 0 := by
    rw [sub_self]
    exact zero_smul ℝ (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))
  rw [h0, zero_sub, _root_.neg_apply, neg_eq_zero]
  exact hφ

end PerturbationTheoryTest

end Honeycomb
