import Canon.Honeycomb.Model
import Canon.Lemmas.Honeycomb.FourthOrder
import Canon.Lemmas.Honeycomb.LowOrders
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliProduct
import Canon.Lemmas.Quantum.ProductOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Tests for the honeycomb model and its perturbation theory

The Hamiltonian is tested through its splitting into the main part `H₀` and the perturbation `V`,
the eigenvalues of `H₀` on the basis vectors, and the action of the `x`-link and `y`-link terms on
basis vectors, which shows which spins each kind of link joins; on a torus with `L ≥ 2` the
`x`-link and the `y`-link at a spin lead to different spins, on the smallest torus they do not.
The embedding `Υ` is computed on the basis vectors; it is an isometry into the ground states of
`H₀`. The ground state energy `E₀` is the least eigenvalue of `H₀`, the ground energy of `H₀` in
the sense of `Quantum.groundSpace`, and for `J_z > 0` it is `-N J_z` with `N` half the number of
spins. The Green function `G₀′(E)` vanishes on the ground states at every energy `E`, inverts
`E - H₀` on the excited basis vectors, is a generalised inverse of `E - H₀`, satisfies the
resolvent identity between two energies, and is computed on a basis vector with one flipped spin;
it depends on `E`, and its values at the poles and at `E = E₀` are given. The first three orders of
the perturbation theory are computed from `Υ`, `V` and `G₀′(E₀)`: the first and the third order
vanish and the second order is the constant `-N (J_x² + J_y²) / (4 |J_z|)`; the fourth order is a
constant minus `J_x² J_y² / (16 |J_z|³)` times the sum of the plaquette operators read on the
effective spins. The plaquette operator `W_p` is computed on a basis vector, and on the ground
states of `H₀` it acts as `σʸ σʸ σᶻ σᶻ` on the four effective spins around the hexagon, for either
sign of `J_z`. It is the product of the terms of the Hamiltonian on the six links of its hexagon.
The plaquette operators commute with the term of every link, hence with the Hamiltonian for all
couplings, they commute with each other and they square to the identity; here `W_p` is handled as
a Pauli string.
-/

namespace Honeycomb

namespace ModelTest

open Quantum

variable (L : ℕ) [NeZero L]

/-! ### The Hamiltonian -/

/-- The Hamiltonian is the sum of its main part `H₀` and the perturbation `V`. -/
theorem hamiltonian_eq_add (Jx Jy Jz : ℝ) :
    hamiltonian L Jx Jy Jz = hamiltonian L 0 0 Jz + hamiltonian L Jx Jy 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  unfold hamiltonian
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, smul_apply, zero_smul,
    neg_zero, sub_zero, zero_sub]
  abel

omit [NeZero L] in
/-- A sum of multiples of one basis vector. -/
theorem sum_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] (F : Finset κ) (s : ι → ZMod 2)
    (a : κ → ℂ) :
    ∑ j ∈ F, EuclideanSpace.single s (a j) = EuclideanSpace.single s (∑ j ∈ F, a j) := by
  ext y
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
  by_cases h : y = s <;> simp [h]

omit [NeZero L] in
/-- A real multiple of a multiple of a basis vector. -/
theorem real_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (s : ι → ZMod 2)
    (c : ℂ) : r • EuclideanSpace.single s c = EuclideanSpace.single s ((r : ℂ) * c) := by
  ext y
  simp only [PiLp.smul_apply, PiLp.single_apply]
  by_cases h : y = s <;> simp [h]

/-- The basis vectors are eigenvectors of the main part `H₀ = -J_z ∑ σᶻσᶻ` of the Hamiltonian:
each `z`-link with equal spins contributes `-J_z` to the energy, each `z`-link with opposite spins
contributes `J_z`. -/
theorem hamiltonian_main_single (Jz : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (c : ℂ) :
    hamiltonian L 0 0 Jz (EuclideanSpace.single s c) =
      EuclideanSpace.single s ((mainEnergy L Jz s : ℂ) * c) := by
  unfold hamiltonian mainEnergy
  simp only [_root_.sub_apply, _root_.neg_apply, smul_apply, zero_smul, neg_zero, sub_zero,
    zero_sub, sum_apply, mul_apply_eq_comp, pauliZ_single]
  have h : ∀ j : ZMod L × ZMod (2 * L),
      (if s (j, (0 : Fin 2)) = 0 then (1 : ℂ) else -1) *
        ((if s (j, (1 : Fin 2)) = 0 then (1 : ℂ) else -1) * c) =
      ((if s (j, (0 : Fin 2)) = s (j, (1 : Fin 2)) then (1 : ℝ) else -1 : ℝ) : ℂ) * c := by
    intro j
    rcases bit_eq_zero_or_one (s (j, (0 : Fin 2))) with h0 | h0 <;>
      rcases bit_eq_zero_or_one (s (j, (1 : Fin 2))) with h1 | h1 <;> simp [h0, h1]
  simp only [h]
  rw [sum_single, real_smul_single, neg_single, ← Finset.sum_mul]
  congr 1
  push_cast
  ring

/-- The perturbation with `J_y = 0` flips, in a basis vector, the two spins at the ends of one
`x`-link: the upper end of a `z`-link `j` and the lower end of the `z`-link `j + (1, 1)`. -/
theorem hamiltonian_x_single (Jx : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (c : ℂ) :
    hamiltonian L Jx 0 0 (EuclideanSpace.single s c) =
      ∑ j : ZMod L × ZMod (2 * L),
        EuclideanSpace.single (s + Pi.single (j + (1, 1), (0 : Fin 2)) 1 +
          Pi.single (j, (1 : Fin 2)) 1) (-(Jx : ℂ) * c) := by
  unfold hamiltonian
  simp only [_root_.sub_apply, _root_.neg_apply, smul_apply, zero_smul, sub_zero, sum_apply,
    mul_apply_eq_comp, pauliX_single]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_smul_single, neg_single, neg_mul]

/-- The perturbation with `J_x = 0` sends the basis vector of the bit string `0` to `J_y` times
the sum of the basis vectors with two spins flipped at the ends of one `y`-link: the upper end of
a `z`-link `j` and the lower end of the `z`-link `j + (0, 1)`. -/
theorem hamiltonian_y_single_zero (Jy : ℝ) :
    hamiltonian L 0 Jy 0 (EuclideanSpace.single 0 1) =
      ∑ j : ZMod L × ZMod (2 * L),
        EuclideanSpace.single (Pi.single (j + (0, 1), (0 : Fin 2)) 1 +
          Pi.single (j, (1 : Fin 2)) 1) (Jy : ℂ) := by
  unfold hamiltonian
  simp only [_root_.sub_apply, _root_.neg_apply, smul_apply, zero_smul, sub_zero, neg_zero,
    zero_sub, sum_apply, mul_apply_eq_comp, pauliY_single]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (Pi.single (j + (0, 1), (0 : Fin 2)) (1 : ZMod 2) :
      (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (j, (1 : Fin 2)) = 0 :=
    Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) one_ne_zero) _
  rw [real_smul_single, neg_single, zero_add, Pi.zero_apply, if_pos rfl, if_pos h1]
  congr 1
  rw [mul_one, Complex.I_mul_I]
  ring

/-- The perturbation is the sum of its `x`-link part and its `y`-link part. -/
theorem hamiltonian_perturbation_eq_add (Jx Jy : ℝ) :
    hamiltonian L Jx Jy 0 = hamiltonian L Jx 0 0 + hamiltonian L 0 Jy 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  unfold hamiltonian
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, smul_apply, zero_smul,
    neg_zero, sub_zero, zero_sub]
  abel

/-- On a torus with `L ≥ 2` the `x`-link and the `y`-link at a spin lead to different spins: the
perturbation with equal non-zero couplings does not annihilate the basis vector of the bit string
`0`. -/
theorem hamiltonian_single_zero_ne_zero (hL : 2 ≤ L) {J : ℝ} (hJ : J ≠ 0) :
    hamiltonian L J J 0 (EuclideanSpace.single 0 1) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  rw [hamiltonian_perturbation_eq_add, _root_.add_apply, hamiltonian_x_single,
    hamiltonian_y_single_zero] at h
  have h' := congrArg (fun v : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =>
    v.ofLp (Pi.single ((1, 1), (0 : Fin 2)) 1 + Pi.single ((0, 0), (1 : Fin 2)) 1)) h
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
    PiLp.zero_apply] at h'
  have hx : ∀ j : ZMod L × ZMod (2 * L),
      (Pi.single ((1, 1), (0 : Fin 2)) 1 + Pi.single ((0, 0), (1 : Fin 2)) 1 :
        (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =
      0 + Pi.single (j + (1, 1), (0 : Fin 2)) 1 + Pi.single (j, (1 : Fin 2)) 1 ↔ j = 0 := by
    intro j
    constructor
    · intro e
      have e1 := congrFun e (j, (1 : Fin 2))
      by_contra hj
      have hj' : ((j, (1 : Fin 2)) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ ((0, 0), 1) :=
        fun h => hj (congrArg Prod.fst h)
      simp [hj'] at e1
    · rintro rfl
      rw [zero_add, zero_add]
      rfl
  have hy : ∀ j : ZMod L × ZMod (2 * L),
      (Pi.single ((1, 1), (0 : Fin 2)) 1 + Pi.single ((0, 0), (1 : Fin 2)) 1 :
        (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) ≠
      Pi.single (j + (0, 1), (0 : Fin 2)) 1 + Pi.single (j, (1 : Fin 2)) 1 := by
    intro j e
    have e1 := congrFun e (j, (1 : Fin 2))
    have hj : j = 0 := by
      by_contra hj
      have hj' : ((j, (1 : Fin 2)) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ ((0, 0), 1) :=
        fun h => hj (congrArg Prod.fst h)
      simp [hj'] at e1
    subst hj
    have e2 := congrFun e (((1, 1) : ZMod L × ZMod (2 * L)), (0 : Fin 2))
    simp at e2
  simp only [hx, hy, if_false, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h'
  rw [mul_one, neg_eq_zero, Complex.ofReal_eq_zero] at h'
  exact hJ h'

/-- On the smallest torus, `L = 1`, the `x`-link and the `y`-link at a spin join the same two
spins: with equal couplings their terms cancel on the basis vector of the bit string `0`. -/
theorem hamiltonian_one_single_zero (J : ℝ) :
    hamiltonian 1 J J 0 (EuclideanSpace.single 0 1) = 0 := by
  have h : ∀ j : ZMod 1 × ZMod (2 * 1), j + (1, 1) = j + (0, 1) := by decide
  rw [hamiltonian_perturbation_eq_add, _root_.add_apply, hamiltonian_x_single,
    hamiltonian_y_single_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h j, zero_add, show (-(J : ℂ) * 1) = -(J : ℂ) from mul_one _, ← neg_single,
    neg_add_cancel]

/-! ### The embedding of the effective spins -/

/-- The bit string of the spins of the honeycomb model made from a bit string `m` of the effective
spins: the bit `m j` at the lower end of each `z`-link `j` and, at its upper end, the same bit if
`J_z > 0` and the opposite bit otherwise. -/
noncomputable def doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  fun e => if 0 < Jz ∨ e.2 = 0 then m e.1 else m e.1 + 1

/-- The embedding sends the basis vector of a bit string `m` to the basis vector of the bit string
with the bit `m j` at the lower end of each `z`-link `j` and, at its upper end, the same bit if
`J_z > 0` and the opposite bit otherwise. -/
theorem embedding_single (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) (c : ℂ) :
    embedding L Jz (EuclideanSpace.single m c) = EuclideanSpace.single (doubled L Jz m) c := by
  unfold doubled
  ext s
  simp only [embedding, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    PiLp.ofLp_single, Matrix.mulVec_single, PiLp.single_apply]
  by_cases h : s = fun e : (ZMod L × ZMod (2 * L)) × Fin 2 =>
    if 0 < Jz ∨ e.2 = 0 then m e.1 else m e.1 + 1 <;> simp [h]

/-- For `J_z > 0` the embedding doubles each spin. -/
theorem embedding_single_of_pos {Jz : ℝ} (hJz : 0 < Jz) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    embedding L Jz (EuclideanSpace.single m 1) =
      EuclideanSpace.single (fun e : (ZMod L × ZMod (2 * L)) × Fin 2 => m e.1) 1 := by
  rw [embedding_single]
  congr 1
  funext e
  simp [doubled, hJz]

/-- For `J_z < 0` the embedding puts the bit of each effective spin at the lower end of its
`z`-link and the opposite bit at the upper end. -/
theorem embedding_single_of_neg {Jz : ℝ} (hJz : Jz < 0) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    embedding L Jz (EuclideanSpace.single m 1) =
      EuclideanSpace.single (fun e : (ZMod L × ZMod (2 * L)) × Fin 2 =>
        if e.2 = 0 then m e.1 else m e.1 + 1) 1 := by
  rw [embedding_single]
  congr 1
  funext e
  simp [doubled, not_lt.mpr hJz.le]

/-- The coordinates of the adjoint of the embedding: the coordinate at `m` is the coordinate of
the vector at the image of `m`. -/
theorem adjoint_embedding_apply (Jz : ℝ)
    (v : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    (ContinuousLinearMap.adjoint (embedding L Jz) v).ofLp m = v.ofLp (doubled L Jz m) := by
  have h := ContinuousLinearMap.adjoint_inner_right (embedding L Jz) (EuclideanSpace.single m 1) v
  rw [embedding_single, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h
  simpa using h

/-- The embedding is an isometry: `Υ† Υ = 1`. -/
theorem adjoint_embedding_comp_embedding (Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp (embedding L Jz) = 1 := by
  refine ext_single fun m => ?_
  ext m'
  rw [ContinuousLinearMap.comp_apply, adjoint_embedding_apply, embedding_single,
    one_apply_eq_self, PiLp.single_apply, PiLp.single_apply]
  congr 1
  refine propext ⟨fun h => ?_, fun h => by rw [h]⟩
  funext j
  have hj := congrFun h (j, (0 : Fin 2))
  simpa [doubled] using hj

/-! ### The ground state energy -/

/-- The doubled bit strings have the ground state energy in the main part of the Hamiltonian. -/
theorem mainEnergy_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    mainEnergy L Jz (doubled L Jz m) = groundEnergy L Jz := by
  unfold mainEnergy doubled groundEnergy
  by_cases hJz : 0 < Jz
  · simp [hJz, abs_of_pos hJz, Fintype.card_prod, ZMod.card]
    ring
  · have h1 : ∀ t : ZMod 2, t ≠ t + 1 := by decide
    simp [hJz, abs_of_nonpos (not_lt.mp hJz), Fintype.card_prod, ZMod.card, h1]
    ring

/-- The embedding maps into the eigenvectors of the main part `H₀` of the Hamiltonian for the
ground state energy: `H₀ Υ = E₀ Υ`. -/
theorem hamiltonian_main_comp_embedding (Jz : ℝ) :
    (hamiltonian L 0 0 Jz).comp (embedding L Jz) = groundEnergy L Jz • embedding L Jz := by
  refine ext_single fun m => ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, embedding_single, hamiltonian_main_single,
    real_smul_single, mainEnergy_doubled]

/-- No basis vector has a smaller energy in the main part of the Hamiltonian than the ground
state energy. -/
theorem groundEnergy_le_mainEnergy (Jz : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    groundEnergy L Jz ≤ mainEnergy L Jz s := by
  unfold mainEnergy groundEnergy
  have h1 : |Jz * ∑ j : ZMod L × ZMod (2 * L),
      if s (j, (0 : Fin 2)) = s (j, (1 : Fin 2)) then (1 : ℝ) else -1| ≤
        2 * (L : ℝ) ^ 2 * |Jz| := by
    rw [abs_mul]
    have h2 : |∑ j : ZMod L × ZMod (2 * L),
        if s (j, (0 : Fin 2)) = s (j, (1 : Fin 2)) then (1 : ℝ) else -1| ≤
        ∑ _j : ZMod L × ZMod (2 * L), (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs <;> simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      mul_one] at h2
    push_cast at h2
    nlinarith [abs_nonneg Jz]
  linarith [neg_abs_le (Jz * ∑ j : ZMod L × ZMod (2 * L),
    if s (j, (0 : Fin 2)) = s (j, (1 : Fin 2)) then (1 : ℝ) else -1), abs_le.mp h1]

/-- The value of the source: for `J_z > 0` the ground state energy is `-N J_z`, where `N` is half
the number of spins. -/
theorem two_mul_groundEnergy_of_pos {Jz : ℝ} (hJz : 0 < Jz) :
    2 * groundEnergy L Jz = -(Fintype.card ((ZMod L × ZMod (2 * L)) × Fin 2) * Jz) := by
  unfold groundEnergy
  rw [abs_of_pos hJz]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- The main part `H₀` of the Hamiltonian is diagonal in the basis of the bit strings. -/
theorem hamiltonian_main_eq_diagonal (Jz : ℝ) :
    hamiltonian L 0 0 Jz =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun s => (mainEnergy L Jz s : ℂ)) := by
  refine ext_single fun s => ?_
  rw [hamiltonian_main_single]
  ext y
  rw [toEuclideanCLM_single_apply, Matrix.diagonal_apply, PiLp.single_apply]
  by_cases h : y = s
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, zero_mul]

/-- The ground state energy is the least eigenvalue of the main part `H₀` of the Hamiltonian, for
either sign of `J_z`. -/
theorem isLeast_groundEnergy (Jz : ℝ) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue
      (hamiltonian L 0 0 Jz : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →ₗ[ℂ]
        EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) (μ : ℂ)}
      (groundEnergy L Jz) := by
  have key : {μ : ℝ | Module.End.HasEigenvalue
      (hamiltonian L 0 0 Jz : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →ₗ[ℂ]
        EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) (μ : ℂ)} =
      Set.range (mainEnergy L Jz) := by
    ext μ
    rw [Set.mem_ofPred_eq, hamiltonian_main_eq_diagonal,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      hasEigenvalue_toLin_diagonal_iff]
    simp only [Complex.ofReal_inj, Set.mem_range]
  rw [key]
  exact ⟨⟨doubled L Jz 0, mainEnergy_doubled L Jz 0⟩,
    fun _ ⟨s, hs⟩ => hs ▸ groundEnergy_le_mainEnergy L Jz s⟩

/-- The ground space of the main part `H₀` of the Hamiltonian, in the sense of
`Quantum.groundSpace`, is its eigenspace for the ground state energy. -/
theorem groundSpace_hamiltonian_main (Jz : ℝ) :
    Quantum.groundSpace (hamiltonian L 0 0 Jz) =
      Module.End.eigenspace
        (hamiltonian L 0 0 Jz : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →ₗ[ℂ]
          EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) (groundEnergy L Jz : ℂ) := by
  have h : IsSelfAdjoint (hamiltonian L 0 0 Jz) := by
    rw [hamiltonian_main_eq_diagonal, IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    congr 2
    funext s
    exact Complex.conj_ofReal (mainEnergy L Jz s)
  exact groundSpace_eq_of_isLeast _ h _ (isLeast_groundEnergy L Jz)

/-! ### The Green function for the excited states -/

/-- The Green function at the energy `E` multiplies the basis vector of `s` by `(E - E_s)⁻¹`, or
by `0` if `E_s = E₀`. -/
theorem excitedGreen_single (Jz E : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (c : ℂ) :
    excitedGreen L Jz E (EuclideanSpace.single s c) =
      EuclideanSpace.single s
        ((if mainEnergy L Jz s = groundEnergy L Jz then (0 : ℂ)
          else ((E - mainEnergy L Jz s : ℝ) : ℂ)⁻¹) * c) := by
  ext y
  rw [excitedGreen, toEuclideanCLM_single_apply, Matrix.diagonal_apply, PiLp.single_apply]
  by_cases h : y = s
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h, zero_mul]

/-- The Green function vanishes on the ground states, at every energy: `G₀′(E) Υ = 0`. -/
theorem excitedGreen_comp_embedding (Jz E : ℝ) :
    (excitedGreen L Jz E).comp (embedding L Jz) = 0 := by
  refine ext_single fun m => ?_
  rw [ContinuousLinearMap.comp_apply, embedding_single, excitedGreen_single,
    if_pos (mainEnergy_doubled L Jz m), zero_mul]
  ext y
  simp

/-- The Green function at the energy `E` inverts `E - H₀` on the excited basis vectors and kills
the ground states: `G₀′(E) (E - H₀) |s⟩` is `|s⟩` if the energy `E_s` of `|s⟩` is neither `E₀` nor
`E`, and `0` otherwise. -/
theorem excitedGreen_sub_main_single (Jz E : ℝ)
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    excitedGreen L Jz E (E • EuclideanSpace.single s 1 -
        hamiltonian L 0 0 Jz (EuclideanSpace.single s 1)) =
      if mainEnergy L Jz s = groundEnergy L Jz ∨ mainEnergy L Jz s = E then 0
      else EuclideanSpace.single s 1 := by
  rw [map_sub, hamiltonian_main_single, real_smul_single, excitedGreen_single, excitedGreen_single]
  by_cases h : mainEnergy L Jz s = groundEnergy L Jz
  · rw [if_pos h, if_pos (Or.inl h)]
    ext y
    simp
  · rw [if_neg h]
    by_cases hE : mainEnergy L Jz s = E
    · rw [if_pos (Or.inr hE), hE, sub_self]
    · rw [if_neg (not_or.mpr ⟨h, hE⟩)]
      have h0 : ((E - mainEnergy L Jz s : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
        exact fun h' => hE h'.symm
      ext y
      simp only [PiLp.sub_apply, PiLp.single_apply]
      by_cases hy : y = s
      · simp only [hy, if_true]
        rw [← mul_sub, mul_one, mul_one, ← Complex.ofReal_sub, inv_mul_cancel₀ h0]
      · simp [hy]

/-- At the ground state energy, the value used in the perturbation theory, the Green function
inverts `E₀ - H₀` on all the excited basis vectors: `G₀′(E₀) (E₀ - H₀) |s⟩` is `|s⟩` if the energy
of `|s⟩` is not `E₀`, and `0` if it is. -/
theorem excitedGreen_groundEnergy_sub_main_single (Jz : ℝ)
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    excitedGreen L Jz (groundEnergy L Jz) (groundEnergy L Jz • EuclideanSpace.single s 1 -
        hamiltonian L 0 0 Jz (EuclideanSpace.single s 1)) =
      if mainEnergy L Jz s = groundEnergy L Jz then 0 else EuclideanSpace.single s 1 := by
  rw [excitedGreen_sub_main_single]
  simp only [or_self]

/-- The operator `E - H₀` multiplies the basis vector of `s` by `E - E_s`. -/
theorem smul_one_sub_main_single (Jz E : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)
    (c : ℂ) :
    (E • (1 : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)) - hamiltonian L 0 0 Jz)
        (EuclideanSpace.single s c) =
      EuclideanSpace.single s (((E - mainEnergy L Jz s : ℝ) : ℂ) * c) := by
  rw [_root_.sub_apply, smul_apply, one_apply_eq_self, hamiltonian_main_single, real_smul_single]
  ext y
  simp only [PiLp.sub_apply, PiLp.single_apply]
  by_cases hy : y = s
  · simp only [hy, if_true]
    push_cast
    ring
  · simp [hy]

/-- At every energy `E`, the poles included, the Green function is a generalised inverse of
`E - H₀`: `G₀′(E) (E - H₀) G₀′(E) = G₀′(E)`. -/
theorem excitedGreen_mul_sub_mul_excitedGreen (Jz E : ℝ) :
    excitedGreen L Jz E * (E • 1 - hamiltonian L 0 0 Jz) * excitedGreen L Jz E =
      excitedGreen L Jz E := by
  refine ext_single fun s => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, excitedGreen_single, smul_one_sub_main_single,
    excitedGreen_single]
  congr 1
  split_ifs with h
  · simp
  · by_cases h0 : ((E - mainEnergy L Jz s : ℝ) : ℂ) = 0
    · simp [h0]
    · field_simp

/-- At the ground state energy the operator `E₀ - H₀` is in turn a generalised inverse of the
Green function: `(E₀ - H₀) G₀′(E₀) (E₀ - H₀) = E₀ - H₀`. -/
theorem sub_mul_excitedGreen_mul_sub (Jz : ℝ) :
    (groundEnergy L Jz • 1 - hamiltonian L 0 0 Jz) * excitedGreen L Jz (groundEnergy L Jz) *
        (groundEnergy L Jz • 1 - hamiltonian L 0 0 Jz) =
      groundEnergy L Jz • 1 - hamiltonian L 0 0 Jz := by
  refine ext_single fun s => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_one_sub_main_single, excitedGreen_single,
    smul_one_sub_main_single]
  congr 1
  split_ifs with h
  · simp [h]
  · have h0 : ((groundEnergy L Jz - mainEnergy L Jz s : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
      exact fun h' => h h'.symm
    field_simp

/-- The resolvent identity on a basis vector whose energy is neither `E` nor `E'`:
`G₀′(E) - G₀′(E') = (E' - E) G₀′(E) G₀′(E')`. -/
theorem excitedGreen_sub_excitedGreen_single (Jz : ℝ) {E E' : ℝ}
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (hE : E ≠ mainEnergy L Jz s)
    (hE' : E' ≠ mainEnergy L Jz s) :
    excitedGreen L Jz E (EuclideanSpace.single s 1) -
        excitedGreen L Jz E' (EuclideanSpace.single s 1) =
      (E' - E) • excitedGreen L Jz E (excitedGreen L Jz E' (EuclideanSpace.single s 1)) := by
  have h0 : ((E - mainEnergy L Jz s : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
    exact hE
  have h0' : ((E' - mainEnergy L Jz s : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
    exact hE'
  simp only [excitedGreen_single, real_smul_single]
  ext y
  simp only [PiLp.sub_apply, PiLp.single_apply]
  by_cases hy : y = s
  · simp only [hy, if_true]
    split_ifs with h
    · simp
    · push_cast at h0 h0' ⊢
      field_simp
      ring
  · simp [hy]

/-- The value at a pole: at the energy of a basis vector the Green function sends that basis
vector to `0`, also when it is excited. -/
theorem excitedGreen_mainEnergy_single (Jz : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    excitedGreen L Jz (mainEnergy L Jz s) (EuclideanSpace.single s 1) = 0 := by
  rw [excitedGreen_single, sub_self, Complex.ofReal_zero, inv_zero, ite_self, zero_mul]
  ext y
  simp

/-- For `J_z > 0` a basis vector with a single spin flipped from the bit string `0` has one
`z`-link with opposite spins, at the cost `2 J_z` of energy: the Green function at the energy `E`
multiplies it by `(E - E₀ - 2 J_z)⁻¹`. -/
theorem excitedGreen_single_flip {Jz : ℝ} (hJz : 0 < Jz) (E : ℝ) (j : ZMod L × ZMod (2 * L)) :
    excitedGreen L Jz E (EuclideanSpace.single (Pi.single (j, (0 : Fin 2)) 1) 1) =
      EuclideanSpace.single (Pi.single (j, (0 : Fin 2)) 1)
        (((E - groundEnergy L Jz - 2 * Jz : ℝ) : ℂ)⁻¹) := by
  have h1 : ∀ k : ZMod L × ZMod (2 * L),
      (if (Pi.single (j, (0 : Fin 2)) (1 : ZMod 2) :
          (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (k, (0 : Fin 2)) =
        (Pi.single (j, (0 : Fin 2)) (1 : ZMod 2) :
          (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (k, (1 : Fin 2)) then (1 : ℝ) else -1) =
      1 - 2 * (if k = j then 1 else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp
      norm_num
    · have hk' : ((k, (0 : Fin 2)) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (j, (0 : Fin 2)) :=
        fun h => hk (congrArg Prod.fst h)
      simp [hk, hk']
  have h2 : mainEnergy L Jz (Pi.single (j, (0 : Fin 2)) 1) = groundEnergy L Jz + 2 * Jz := by
    unfold mainEnergy groundEnergy
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      mul_one, abs_of_pos hJz]
    push_cast
    ring
  have h3 : mainEnergy L Jz (Pi.single (j, (0 : Fin 2)) 1) ≠ groundEnergy L Jz := by
    rw [h2]
    linarith
  rw [excitedGreen_single, if_neg h3, h2, mul_one, sub_add_eq_sub_sub]

/-- At the ground state energy, for `J_z > 0`, the Green function multiplies a basis vector with
a single spin flipped from the bit string `0` by `-1 / (2 J_z)`. -/
theorem excitedGreen_groundEnergy_single_flip {Jz : ℝ} (hJz : 0 < Jz)
    (j : ZMod L × ZMod (2 * L)) :
    excitedGreen L Jz (groundEnergy L Jz)
        (EuclideanSpace.single (Pi.single (j, (0 : Fin 2)) 1) 1) =
      EuclideanSpace.single (Pi.single (j, (0 : Fin 2)) 1) (-(2 * (Jz : ℂ))⁻¹) := by
  rw [excitedGreen_single_flip L hJz, sub_self, zero_sub, neg_inv]
  congr 2
  push_cast
  ring

/-- The Green function depends on the energy: for `J_z > 0` it takes different values at
different energies. -/
theorem excitedGreen_injective {Jz : ℝ} (hJz : 0 < Jz) :
    Function.Injective (excitedGreen L Jz) := by
  intro E E' h
  have h1 := DFunLike.congr_fun h
    (EuclideanSpace.single (Pi.single ((0 : ZMod L × ZMod (2 * L)), (0 : Fin 2)) 1) 1)
  rw [excitedGreen_single_flip L hJz, excitedGreen_single_flip L hJz] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =>
    v.ofLp (Pi.single ((0 : ZMod L × ZMod (2 * L)), (0 : Fin 2)) 1)) h1
  simp only [PiLp.single_apply, if_true] at h2
  have h3 := Complex.ofReal_injective (inv_injective h2)
  linarith

/-- For `J_z < 0` the two spins are equal on all `N = 2 L²` `z`-links in the basis vector of the
bit string `0`, at the cost `2 N |J_z|` of energy: the Green function at the ground state energy
multiplies it by `1 / (4 L² J_z)`. -/
theorem excitedGreen_single_zero_of_neg {Jz : ℝ} (hJz : Jz < 0) :
    excitedGreen L Jz (groundEnergy L Jz) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 ((4 * (L : ℂ) ^ 2 * Jz)⁻¹) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h2 : mainEnergy L Jz 0 = groundEnergy L Jz - 4 * (L : ℝ) ^ 2 * Jz := by
    unfold mainEnergy groundEnergy
    simp only [Pi.zero_apply, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one, abs_of_neg hJz]
    push_cast
    ring
  have h3 : mainEnergy L Jz 0 ≠ groundEnergy L Jz := by
    rw [h2]
    have : 0 < (L : ℝ) ^ 2 := by positivity
    nlinarith
  rw [excitedGreen_single, if_neg h3, h2, mul_one]
  congr 2
  push_cast
  ring

/-! ### The first three orders of the perturbation theory

The terms of order one, two and three of the self-energy, built from the embedding `Υ`, the
perturbation `V` (the Hamiltonian with `J_z = 0`) and the Green function `G₀′ = G₀′(E₀)` at the
ground state energy, have the values `0`, `-N (J_x² + J_y²) / (4 J_z)` and `0` of the paper. -/

/-- The first order vanishes, `Υ† V Υ = 0`: the term of an `x`-link or of a `y`-link flips one spin
of each of two `z`-links, so it carries no ground state of `H₀` to a ground state. -/
theorem firstOrder_eq_zero (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0).comp (embedding L Jz)) = 0 :=
  adjoint_comp_firstOrder L Jx Jy Jz

/-- The second order is a constant: on a torus with `L ≥ 2`,
`Υ† V G₀′ V Υ = -N (J_x² + J_y²) / (4 |J_z|)`, where `N = 2 L²` is the number of `z`-links, which
is also the number of `x`-links and of `y`-links. The term of a link excites the two `z`-links at
its ends, at the cost `4 |J_z|`, and only the term of the same link relaxes them again. -/
theorem secondOrder_eq_smul_one (hL : 2 ≤ L) (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|)))) • 1 :=
  adjoint_comp_secondOrder L hL Jx Jy Jz

/-- The third order vanishes, `Υ† V G₀′ V G₀′ V Υ = 0`: three link terms never relax all the
`z`-links that they excite. -/
theorem thirdOrder_eq_zero (Jx Jy Jz : ℝ) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) = 0 :=
  adjoint_comp_thirdOrder L Jx Jy Jz

/-! ### The plaquette operator -/

omit [NeZero L] in
/-- Flipping both ends of the `z`-link `j` in a doubled bit string is flipping the bit `j` and
doubling. -/
theorem doubled_flip (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) (j : ZMod L × ZMod (2 * L)) :
    doubled L Jz m + Pi.single (j, (0 : Fin 2)) 1 + Pi.single (j, (1 : Fin 2)) 1 =
      doubled L Jz (m + Pi.single j 1) := by
  funext ⟨k, t⟩
  by_cases hk : k = j
  · subst hk
    fin_cases t <;> by_cases hJz : 0 < Jz <;> simp [doubled, hJz]
  · simp [doubled, hk]

/-- `σᶻ` at the lower end of a `z`-link acts on a doubled basis vector as `σᶻ` on the effective
spin. -/
theorem pauliZ_lower_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliZ (j, (0 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c) =
      EuclideanSpace.single (doubled L Jz m) ((if m j = 0 then 1 else -1) * c) := by
  rw [pauliZ_single]
  simp [doubled]

/-- `σᶻ` at the upper end of a `z`-link acts on a doubled basis vector as `σᶻ` on the effective
spin if `J_z > 0`, and as its opposite otherwise. -/
theorem pauliZ_upper_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliZ (j, (1 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c) =
      EuclideanSpace.single (doubled L Jz m)
        ((if 0 < Jz then 1 else -1) * ((if m j = 0 then 1 else -1) * c)) := by
  rw [pauliZ_single]
  congr 1
  by_cases hJz : 0 < Jz
  · simp [doubled, hJz]
  · rcases bit_eq_zero_or_one (m j) with h | h <;>
      simp [doubled, hJz, h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σˣ` at the lower end and `σʸ` at the upper end of a `z`-link act on a doubled basis vector as
`σʸ` on the effective spin if `J_z > 0`, and as its opposite otherwise. -/
theorem pauliX_lower_pauliY_upper_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliX (j, (0 : Fin 2)) (pauliY (j, (1 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c)) =
      EuclideanSpace.single (doubled L Jz (m + Pi.single j 1))
        ((if 0 < Jz then 1 else -1) * ((if m j = 0 then Complex.I else -Complex.I) * c)) := by
  rw [pauliY_single, pauliX_single, add_right_comm, doubled_flip]
  congr 1
  by_cases hJz : 0 < Jz
  · simp [doubled, hJz]
  · rcases bit_eq_zero_or_one (m j) with h | h <;>
      simp [doubled, hJz, h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σˣ` at the upper end and `σʸ` at the lower end of a `z`-link act on a doubled basis vector as
`σʸ` on the effective spin. -/
theorem pauliX_upper_pauliY_lower_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (j : ZMod L × ZMod (2 * L)) (c : ℂ) :
    pauliX (j, (1 : Fin 2)) (pauliY (j, (0 : Fin 2)) (EuclideanSpace.single (doubled L Jz m) c)) =
      EuclideanSpace.single (doubled L Jz (m + Pi.single j 1))
        ((if m j = 0 then Complex.I else -Complex.I) * c) := by
  rw [pauliY_single, pauliX_single, doubled_flip]
  simp [doubled]

/-- The plaquette operator acts on the ground states of the main part of the Hamiltonian as the
product `σʸ σʸ σᶻ σᶻ` on the effective spins to the left, to the right, above and below the
hexagon: `W_p Υ = Υ σʸ_p σʸ_{p + (1, 0)} σᶻ_{p + (1, 1)} σᶻ_{p - (0, 1)}`, for either sign of
`J_z`. -/
theorem plaquetteOp_comp_embedding (Jz : ℝ) (p : ZMod L × ZMod (2 * L)) :
    (plaquetteOp L p).comp (embedding L Jz) =
      (embedding L Jz).comp
        (pauliY p * pauliY (p + (1, 0)) * pauliZ (p + (1, 1)) * pauliZ (p - (0, 1))) := by
  have hne : p + (1, 1) ≠ p + (1, 0) := by
    intro h
    have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
    have h2 : p.2 + 1 = p.2 + 0 := congrArg Prod.snd h
    exact one_ne_zero (add_left_cancel h2)
  refine ext_single fun m => ?_
  unfold plaquetteOp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, embedding_single,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, pauliZ_upper_single_doubled,
    pauliX_upper_pauliY_lower_single_doubled, pauliZ_lower_single_doubled,
    pauliX_lower_pauliY_upper_single_doubled, pauliZ_single, pauliZ_single, pauliY_single,
    pauliY_single, embedding_single]
  have h1 : (m + (Pi.single (p + (1, 0)) 1 : ZMod L × ZMod (2 * L) → ZMod 2)) (p + (1, 1)) =
      m (p + (1, 1)) := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  rw [h1]
  congr 1
  by_cases hJz : 0 < Jz
  · simp only [hJz, if_true, one_mul]
    ring
  · simp only [hJz, if_false]
    ring

/-- On a torus with `L ≥ 2` the plaquette operator sends the basis vector of the bit string `0`
to minus the basis vector of the bit string with `1` at the four ends of the left and right
`z`-links of the hexagon. -/
theorem plaquetteOp_single_zero (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p (EuclideanSpace.single 0 1) =
      -EuclideanSpace.single (Pi.single (p, (0 : Fin 2)) 1 + Pi.single (p, (1 : Fin 2)) 1 +
        Pi.single (p + (1, 0), (0 : Fin 2)) 1 + Pi.single (p + (1, 0), (1 : Fin 2)) 1) 1 := by
  have : Fact (1 < L) := ⟨hL⟩
  have hp : p + (1, 0) ≠ p := by
    intro h
    have h2 : p.1 + 1 = p.1 := congrArg Prod.fst h
    exact one_ne_zero (add_eq_left.mp h2)
  unfold plaquetteOp
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, pauliZ_single, pauliY_single, pauliX_single, pauliZ_single, pauliY_single,
    pauliX_single, neg_single]
  have hne : ((p + (1, 1), (0 : Fin 2)) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠
      (p + (1, 0), (0 : Fin 2)) := by
    intro h
    have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
    have h2 : p.2 + 1 = p.2 + 0 := congrArg (fun s => s.1.2) h
    exact one_ne_zero (add_left_cancel h2)
  congr 1
  · funext e
    simp only [Pi.add_apply, zero_add]
    ring
  · simp [hne, hp.symm]

/-- On the smallest torus, `L = 1`, the left and right `z`-links of a hexagon coincide, and the
plaquette operator flips no spin: it fixes the basis vector of the bit string `0`. -/
theorem plaquetteOp_one_single_zero (p : ZMod 1 × ZMod (2 * 1)) :
    plaquetteOp 1 p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  unfold plaquetteOp
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, pauliZ_single, pauliY_single, pauliX_single, pauliZ_single, pauliY_single,
    pauliX_single]
  have h : p + (1, 0) = p := by revert p; decide
  have h1 : ((p + (1, 1), (0 : Fin 2)) : (ZMod 1 × ZMod (2 * 1)) × Fin 2) ≠ (p, 0) := by
    revert p; decide
  have h2 : ((p + (1, 1), (0 : Fin 2)) : (ZMod 1 × ZMod (2 * 1)) × Fin 2) ≠ (p, 1) := by
    revert p; decide
  rw [h]
  congr 1
  · funext e
    have h3 : ∀ a b : ZMod 2, 0 + a + b + b + a = 0 := by decide
    simp only [Pi.add_apply, Pi.zero_apply]
    exact h3 _ _
  · simp [h1, h2]

/-! ### The plaquette operator and the Hamiltonian -/

/-- The spins flipped by the plaquette operator of the hexagon `p`: the four ends of its left and
right `z`-links, where it has `σˣ` or `σʸ`. -/
def plaquetteFlip (p : ZMod L × ZMod (2 * L)) : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  Pi.single (p, 0) 1 + Pi.single (p, 1) 1 + Pi.single (p + (1, 0), 1) 1 +
    Pi.single (p + (1, 0), 0) 1

/-- The spins at which the plaquette operator of the hexagon `p` has `σʸ` or `σᶻ`. -/
def plaquetteSigns (p : ZMod L × ZMod (2 * L)) : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  Pi.single (p, 1) 1 + Pi.single (p + (1, 1), 0) 1 + Pi.single (p + (1, 0), 0) 1 +
    Pi.single (p - (0, 1), 1) 1

/-- The plaquette operator is a Pauli string, up to a sign. -/
theorem plaquetteOp_eq_smul_pauliString (p : ZMod L × ZMod (2 * L)) :
    ∃ t : ZMod 2, plaquetteOp L p =
      bitSign t • pauliString (plaquetteFlip L p) (plaquetteSigns L p) := by
  unfold plaquetteOp
  simp only [pauliX_eq_pauliString, pauliY_eq_pauliString, pauliZ_eq_pauliString, smul_mul_assoc,
    mul_smul_comm, smul_smul, pauliString_mul, zero_add, add_zero, zero_dotProduct,
    dotProduct_zero, bitSign_zero, mul_one]
  generalize ((Pi.single (p, 1) 1 + Pi.single (p + (1, 1), 0) 1 :
    (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) ⬝ᵥ Pi.single (p + (1, 0), 1) 1) = x
  generalize ((Pi.single (p, 1) 1 + Pi.single (p + (1, 1), 0) 1 :
    (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) ⬝ᵥ Pi.single (p + (1, 0), 0) 1) = y
  refine ⟨1 + x + y, ?_⟩
  have hs : Complex.I * (Complex.I * bitSign x * bitSign y) = bitSign (1 + x + y) := by
    rw [bitSign_add, bitSign_add, bitSign_one]
    linear_combination (bitSign x * bitSign y) * Complex.I_mul_I
  rw [hs]
  rfl

omit [NeZero L] in
/-- The plaquette operator has `σʸ` or `σᶻ` at the upper ends of its left and lower `z`-links. -/
theorem plaquetteSigns_upper (p j : ZMod L × ZMod (2 * L)) :
    plaquetteSigns L p (j, 1) = (if j = p then 1 else 0) + (if j = p - (0, 1) then 1 else 0) := by
  simp [plaquetteSigns, Pi.single_apply]

omit [NeZero L] in
/-- The plaquette operator has `σʸ` or `σᶻ` at the lower ends of its upper and right `z`-links. -/
theorem plaquetteSigns_lower (p j : ZMod L × ZMod (2 * L)) :
    plaquetteSigns L p (j, 0) =
      (if j = p + (1, 1) then 1 else 0) + (if j = p + (1, 0) then 1 else 0) := by
  simp [plaquetteSigns, Pi.single_apply]

omit [NeZero L] in
/-- The plaquette operator flips the upper ends of its left and right `z`-links. -/
theorem plaquetteFlip_upper (p j : ZMod L × ZMod (2 * L)) :
    plaquetteFlip L p (j, 1) = (if j = p then 1 else 0) + (if j = p + (1, 0) then 1 else 0) := by
  simp [plaquetteFlip, Pi.single_apply]

omit [NeZero L] in
/-- The plaquette operator flips the lower ends of its left and right `z`-links. -/
theorem plaquetteFlip_lower (p j : ZMod L × ZMod (2 * L)) :
    plaquetteFlip L p (j, 0) = (if j = p then 1 else 0) + (if j = p + (1, 0) then 1 else 0) := by
  simp [plaquetteFlip, Pi.single_apply]

/-- The plaquette operator commutes with a product of two operators with which its Pauli string
commutes up to equal signs. -/
theorem plaquetteOp_mul_mul_comm (p : ZMod L × ZMod (2 * L))
    {A B : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)} {a b : ZMod 2}
    (hA : pauliString (plaquetteFlip L p) (plaquetteSigns L p) * A =
      bitSign a • (A * pauliString (plaquetteFlip L p) (plaquetteSigns L p)))
    (hB : pauliString (plaquetteFlip L p) (plaquetteSigns L p) * B =
      bitSign b • (B * pauliString (plaquetteFlip L p) (plaquetteSigns L p)))
    (h : a + b = 0) : plaquetteOp L p * (A * B) = A * B * plaquetteOp L p := by
  obtain ⟨t, ht⟩ := plaquetteOp_eq_smul_pauliString L p
  rw [ht, smul_mul_assoc, mul_smul_comm, pauliString_mul_mul_comm _ _ hA hB h]

/-- The plaquette operator commutes with the term `σˣσˣ` of every `x`-link. -/
theorem plaquetteOp_mul_xLink_comm (p j : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * (pauliX (j, (1 : Fin 2)) * pauliX (j + (1, 1), (0 : Fin 2))) =
      pauliX (j, (1 : Fin 2)) * pauliX (j + (1, 1), (0 : Fin 2)) * plaquetteOp L p := by
  refine plaquetteOp_mul_mul_comm L p (pauliString_mul_pauliX _ _ _) (pauliString_mul_pauliX _ _ _)
    ?_
  have key : j + (1, 1) = p + (1, 0) ↔ j = p - (0, 1) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_left_inj, add_zero,
      eq_sub_iff_add_eq]
  rw [plaquetteSigns_upper, plaquetteSigns_lower]
  simp only [add_left_inj, key]
  exact CharTwo.add_self_eq_zero _

/-- The plaquette operator commutes with the term `σʸσʸ` of every `y`-link. -/
theorem plaquetteOp_mul_yLink_comm (p j : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * (pauliY (j, (1 : Fin 2)) * pauliY (j + (0, 1), (0 : Fin 2))) =
      pauliY (j, (1 : Fin 2)) * pauliY (j + (0, 1), (0 : Fin 2)) * plaquetteOp L p := by
  refine plaquetteOp_mul_mul_comm L p (pauliString_mul_pauliY _ _ _) (pauliString_mul_pauliY _ _ _)
    ?_
  have key1 : j + (0, 1) = p ↔ j = p - (0, 1) := eq_sub_iff_add_eq.symm
  have key2 : j + (0, 1) = p + (1, 1) ↔ j = p + (1, 0) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_left_inj, add_zero]
  have k : ∀ a b c d : ZMod 2, a + b + (a + c) + (c + d + (b + d)) = 0 := by decide
  rw [plaquetteFlip_upper, plaquetteSigns_upper, plaquetteFlip_lower, plaquetteSigns_lower]
  simp only [key1, key2]
  exact k _ _ _ _

/-- The plaquette operator commutes with the term `σᶻσᶻ` of every `z`-link. -/
theorem plaquetteOp_mul_zLink_comm (p j : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * (pauliZ (j, (0 : Fin 2)) * pauliZ (j, (1 : Fin 2))) =
      pauliZ (j, (0 : Fin 2)) * pauliZ (j, (1 : Fin 2)) * plaquetteOp L p := by
  refine plaquetteOp_mul_mul_comm L p (pauliString_mul_pauliZ _ _ _) (pauliString_mul_pauliZ _ _ _)
    ?_
  rw [plaquetteFlip_lower, plaquetteFlip_upper]
  exact CharTwo.add_self_eq_zero _

/-- The plaquette operators commute with the Hamiltonian, for all couplings. -/
theorem plaquetteOp_mul_hamiltonian_comm (Jx Jy Jz : ℝ) (p : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * hamiltonian L Jx Jy Jz = hamiltonian L Jx Jy Jz * plaquetteOp L p := by
  have hx : ∀ (j : ZMod L × ZMod (2 * L))
      (w : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)),
      plaquetteOp L p (pauliX (j, (1 : Fin 2)) (pauliX (j + (1, 1), (0 : Fin 2)) w)) =
        pauliX (j, (1 : Fin 2)) (pauliX (j + (1, 1), (0 : Fin 2)) (plaquetteOp L p w)) :=
    fun j w => DFunLike.congr_fun (plaquetteOp_mul_xLink_comm L p j) w
  have hy : ∀ (j : ZMod L × ZMod (2 * L))
      (w : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)),
      plaquetteOp L p (pauliY (j, (1 : Fin 2)) (pauliY (j + (0, 1), (0 : Fin 2)) w)) =
        pauliY (j, (1 : Fin 2)) (pauliY (j + (0, 1), (0 : Fin 2)) (plaquetteOp L p w)) :=
    fun j w => DFunLike.congr_fun (plaquetteOp_mul_yLink_comm L p j) w
  have hz : ∀ (j : ZMod L × ZMod (2 * L))
      (w : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)),
      plaquetteOp L p (pauliZ (j, (0 : Fin 2)) (pauliZ (j, (1 : Fin 2)) w)) =
        pauliZ (j, (0 : Fin 2)) (pauliZ (j, (1 : Fin 2)) (plaquetteOp L p w)) :=
    fun j w => DFunLike.congr_fun (plaquetteOp_mul_zLink_comm L p j) w
  refine ContinuousLinearMap.ext fun v => ?_
  unfold hamiltonian
  simp only [mul_apply_eq_comp, _root_.sub_apply, _root_.neg_apply, smul_apply, sum_apply,
    ← Complex.coe_smul, map_sub, map_neg, map_sum, map_smul, hx, hy, hz]

/-- Formula (6), second form: on a torus with `L ≥ 2` the plaquette operator is the product
`K₁₂ K₂₃ K₃₄ K₄₅ K₅₆ K₆₁` of the terms of the Hamiltonian on the six links of the hexagon, taken
clockwise from its left side: the `z`-link `p`, the `x`-link from its upper end to the lower end
of the upper `z`-link `p + (1, 1)`, the `y`-link from there to the upper end of the right `z`-link
`p + (1, 0)`, the `z`-link `p + (1, 0)`, the `x`-link from its lower end to the upper end of the
lower `z`-link `p - (0, 1)`, and the `y`-link from there to the lower end of `p`. -/
theorem plaquetteOp_eq_mul_links (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p =
      pauliZ (p, (0 : Fin 2)) * pauliZ (p, (1 : Fin 2)) *
      (pauliX (p, (1 : Fin 2)) * pauliX (p + (1, 1), (0 : Fin 2))) *
      (pauliY (p + (1, 0), (1 : Fin 2)) * pauliY (p + (1, 1), (0 : Fin 2))) *
      (pauliZ (p + (1, 0), (0 : Fin 2)) * pauliZ (p + (1, 0), (1 : Fin 2))) *
      (pauliX (p - (0, 1), (1 : Fin 2)) * pauliX (p + (1, 0), (0 : Fin 2))) *
      (pauliY (p - (0, 1), (1 : Fin 2)) * pauliY (p, (0 : Fin 2))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have : Fact (1 < 2 * L) := ⟨by omega⟩
  have h1 : p + (1, 0) ≠ p := fun h => by
    have h' : p.1 + 1 = p.1 := congrArg Prod.fst h
    exact one_ne_zero (add_eq_left.mp h')
  have h2 : p + (1, 1) ≠ p := fun h => by
    have h' : p.1 + 1 = p.1 := congrArg Prod.fst h
    exact one_ne_zero (add_eq_left.mp h')
  have h3 : p + (1, 1) ≠ p + (1, 0) := fun h => by
    have h' : p.2 + 1 = p.2 + 0 := congrArg Prod.snd h
    exact one_ne_zero (add_left_cancel h')
  have h4 : p - (0, 1) ≠ p := fun h => by
    have h' : p.2 - 1 = p.2 := congrArg Prod.snd h
    exact one_ne_zero (sub_eq_self.mp h')
  have h5 : p - (0, 1) ≠ p + (1, 0) := fun h => by
    have h' : p.1 - 0 = p.1 + 1 := congrArg Prod.fst h
    rw [sub_zero] at h'
    exact one_ne_zero (add_eq_left.mp h'.symm)
  have h6 : p - (0, 1) ≠ p + (1, 1) := fun h => by
    have h' : p.1 - 0 = p.1 + 1 := congrArg Prod.fst h
    rw [sub_zero] at h'
    exact one_ne_zero (add_eq_left.mp h'.symm)
  have kF : ∀ a b c d e f : ZMod 2, b + c + (d + c) + (f + e) + (f + a) = a + b + d + e := by
    decide
  have kG : ∀ a b c d e f : ZMod 2, a + b + (d + c) + (e + d) + (f + a) = b + c + e + f := by
    decide
  have hF : (Pi.single (p, (1 : Fin 2)) 1 + Pi.single (p + (1, 1), (0 : Fin 2)) 1 +
      (Pi.single (p + (1, 0), (1 : Fin 2)) 1 + Pi.single (p + (1, 1), (0 : Fin 2)) 1) +
      (Pi.single (p - (0, 1), (1 : Fin 2)) 1 + Pi.single (p + (1, 0), (0 : Fin 2)) 1) +
      (Pi.single (p - (0, 1), (1 : Fin 2)) 1 + Pi.single (p, (0 : Fin 2)) 1) :
      (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =
      Pi.single (p, (0 : Fin 2)) 1 + Pi.single (p, (1 : Fin 2)) 1 +
        Pi.single (p + (1, 0), (1 : Fin 2)) 1 + Pi.single (p + (1, 0), (0 : Fin 2)) 1 :=
    funext fun x => kF _ _ _ _ _ _
  have hG : (Pi.single (p, (0 : Fin 2)) 1 + Pi.single (p, (1 : Fin 2)) 1 +
      (Pi.single (p + (1, 0), (1 : Fin 2)) 1 + Pi.single (p + (1, 1), (0 : Fin 2)) 1) +
      (Pi.single (p + (1, 0), (0 : Fin 2)) 1 + Pi.single (p + (1, 0), (1 : Fin 2)) 1) +
      (Pi.single (p - (0, 1), (1 : Fin 2)) 1 + Pi.single (p, (0 : Fin 2)) 1) :
      (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) =
      Pi.single (p, (1 : Fin 2)) 1 + Pi.single (p + (1, 1), (0 : Fin 2)) 1 +
        Pi.single (p + (1, 0), (0 : Fin 2)) 1 + Pi.single (p - (0, 1), (1 : Fin 2)) 1 :=
    funext fun x => kG _ _ _ _ _ _
  unfold plaquetteOp
  simp only [pauliX_eq_pauliString, pauliY_eq_pauliString, pauliZ_eq_pauliString, smul_mul_assoc,
    mul_smul_comm, smul_smul, pauliString_mul, zero_add, add_zero, dotProduct_zero, bitSign_zero,
    mul_one, one_mul, dotProduct_add, dotProduct_single_one, Pi.add_apply, Pi.single_apply,
    Pi.zero_apply, Prod.mk.injEq, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, hF,
    hG]
  congr 1
  simp [bitSign]

/-- The plaquette operator squares to the identity. -/
theorem plaquetteOp_mul_self (p : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * plaquetteOp L p = 1 := by
  obtain ⟨t, ht⟩ := plaquetteOp_eq_smul_pauliString L p
  have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
  have h1 : p ≠ p + (1, 1) := fun h => by
    have h2 := congrArg Prod.snd h
    simp at h2
  have h2 : p ≠ p - (0, 1) := fun h =>
    one_ne_zero (sub_eq_self.mp (congrArg Prod.snd h).symm)
  have h3 : p + (1, 0) ≠ p - (0, 1) := fun h => by
    have h' : p.2 + 0 = p.2 - 1 := congrArg Prod.snd h
    rw [add_zero] at h'
    exact one_ne_zero (sub_eq_self.mp h'.symm)
  have h4 : p + (1, 0) ≠ p + (1, 1) := fun h => by
    have h' : p.2 + 0 = p.2 + 1 := congrArg Prod.snd h
    exact one_ne_zero (add_left_cancel h').symm
  have h0 : plaquetteSigns L p ⬝ᵥ plaquetteFlip L p = 0 := by
    conv_lhs => rw [plaquetteFlip]
    simp only [dotProduct_add, dotProduct_single_one, plaquetteSigns_upper, plaquetteSigns_lower,
      h1, h2, h3, h4, if_false, if_true, zero_add, add_zero]
    rcases eq_or_ne p (p + (1, 0)) with hr | hr
    · rw [if_pos hr, if_pos hr.symm]
      decide
    · rw [if_neg hr, if_neg (Ne.symm hr)]
      decide
  rw [ht, smul_mul_smul_comm, pauliString_mul_self, h0, bitSign_zero, one_smul, bitSign_mul_self,
    one_smul]

omit [NeZero L] in
/-- The number modulo 2 of the spins that the plaquette operator of a hexagon flips and at which
the plaquette operator of the hexagon `p` has `σʸ` or `σᶻ`, as a function of the difference `d` of
the two hexagons: it is `1` for the six neighbours of `p`. -/
def plaquettePairing (d : ZMod L × ZMod (2 * L)) : ZMod 2 :=
  (if d = (1, 1) then 1 else 0) + (if d = (1, 0) then 1 else 0) + (if d = -(0, 1) then 1 else 0) +
    (if d = -(1, 0) then 1 else 0) + (if d = -(1, 1) then 1 else 0) + (if d = (0, 1) then 1 else 0)

omit [NeZero L] in
/-- The neighbours of a hexagon come in opposite pairs. -/
theorem plaquettePairing_neg (d : ZMod L × ZMod (2 * L)) :
    plaquettePairing L (-d) = plaquettePairing L d := by
  simp only [plaquettePairing, neg_eq_iff_eq_neg, neg_neg]
  abel

/-- The signs of the plaquette operator of `p` against the flips of that of `p + d`. -/
theorem plaquetteSigns_dotProduct_plaquetteFlip (p d : ZMod L × ZMod (2 * L)) :
    plaquetteSigns L p ⬝ᵥ plaquetteFlip L (p + d) = plaquettePairing L d := by
  have i4 : p + d = p - (0, 1) ↔ d = -(0, 1) := by rw [sub_eq_add_neg, add_right_inj]
  have i5 : p + d + (1, 0) = p ↔ d = -(1, 0) := by
    rw [add_assoc, add_eq_left, add_eq_zero_iff_eq_neg]
  have e6 : (-(0, 1) - (1, 0) : ZMod L × ZMod (2 * L)) = -(1, 1) := by ext <;> simp
  have i6 : p + d + (1, 0) = p - (0, 1) ↔ d = -(1, 1) := by
    rw [add_assoc, sub_eq_add_neg, add_right_inj, ← eq_sub_iff_add_eq, e6]
  have e7 : ((1, 1) - (1, 0) : ZMod L × ZMod (2 * L)) = (0, 1) := by ext <;> simp
  have i7 : p + d + (1, 0) = p + (1, 1) ↔ d = (0, 1) := by
    rw [add_assoc, add_right_inj, ← eq_sub_iff_add_eq, e7]
  have i8 : p + d + (1, 0) = p + (1, 0) ↔ d = 0 := by
    rw [add_assoc, add_right_inj, add_eq_right]
  have k : ∀ a b c z e f g : ZMod 2,
      a + b + (z + c) + (e + f) + (g + z) = a + b + c + e + f + g := by
    decide
  conv_lhs => rw [plaquetteFlip]
  simp only [dotProduct_add, dotProduct_single_one, plaquetteSigns_lower, plaquetteSigns_upper,
    add_right_inj, add_eq_left, i4, i5, i6, i7, i8]
  exact k _ _ _ _ _ _ _

/-- The plaquette operators commute with each other. -/
theorem plaquetteOp_mul_comm (p q : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p * plaquetteOp L q = plaquetteOp L q * plaquetteOp L p := by
  obtain ⟨t, ht⟩ := plaquetteOp_eq_smul_pauliString L p
  obtain ⟨t', ht'⟩ := plaquetteOp_eq_smul_pauliString L q
  have h1 := plaquetteSigns_dotProduct_plaquetteFlip L p (q - p)
  have h2 := plaquetteSigns_dotProduct_plaquetteFlip L q (p - q)
  rw [add_sub_cancel] at h1 h2
  rw [ht, ht', smul_mul_smul_comm, smul_mul_smul_comm, pauliString_mul_comm, h1, h2, ← neg_sub q p,
    plaquettePairing_neg, CharTwo.add_self_eq_zero, bitSign_zero, one_smul, mul_comm (bitSign t)]

/-! ### The fourth order of the perturbation theory -/

/-- The fourth order of the perturbation theory, in terms of the honeycomb model alone: on a torus
with `L ≥ 3` the term `Υ† V G₀′ V G₀′ V G₀′ V Υ` of fourth order, with `G₀′ = G₀′(E₀)`, is a
constant minus `J_x² J_y² / (16 |J_z|³)` times the sum over the hexagons `p` of `Υ† W_p Υ`, the
plaquette operator read on the effective spins. This is the value behind formula (37) of the
paper. -/
theorem fourthOrder_eq_const_sub_sum_plaquetteOp (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      c • 1 - (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) •
        ∑ p, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
          ((plaquetteOp L p).comp (embedding L Jz)) := by
  obtain ⟨c, hc⟩ := exists_fourthOrder_eq_effectiveHamiltonian L hL Jx Jy Jz
  refine ⟨c, ?_⟩
  have h : ∀ p, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
      ((plaquetteOp L p).comp (embedding L Jz)) = hexagonOp L p := fun p => by
    rw [plaquetteOp_comp_embedding, ← ContinuousLinearMap.comp_assoc,
      adjoint_embedding_comp_embedding, hexagonOp]
    exact one_mul _
  simp only [h]
  rw [hc, effectiveHamiltonian, sub_eq_add_neg]

end ModelTest

end Honeycomb
