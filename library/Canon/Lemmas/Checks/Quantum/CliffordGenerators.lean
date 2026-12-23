import Canon.Lemmas.Quantum.ProtectedGate.PauliLevels
import Canon.Quantum.CliffordHierarchy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The gates that generate the Clifford group

The Hadamard gates, the gates `exp (i π σᶻ / 4)` and the controlled negations generate, with the
phases, the second level of the Clifford hierarchy, which is the Clifford group.

A quarter turn about a Pauli string adds its bit patterns to those of the strings that anticommute
with it, so that it acts by a transvection of the symplectic form on pairs of bit patterns. Products
of transvections carry any pair of patterns with form `1` to any other, and so they undo, one qubit
after the other, what a Clifford operator does to the operators `σˣ` and `σᶻ`. The quarter turns are
products of the gates, as the quarter turns about two anticommuting strings give that about their
product.

## Main results

* `Checks.Clifford.closure_cliffordGates`: the gates generate the Clifford group.
* `Checks.Clifford.cliffordHierarchy_two`: they generate the second level of the hierarchy.
-/

namespace Checks.Clifford

open Quantum Quantum.ProtectedGate

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The quarter turn `(1 + N) / √2` about an element `N` with `N ^ 2 = -1`. -/
noncomputable def turn (N : A) : A :=
  ((√2 : ℝ) : ℂ)⁻¹ • (1 + N)

/-- The square of `1 / √2` is `1 / 2`. -/
theorem inv_sqrt_two_mul_self : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- The quarter turns about `N` and `-N` are inverse to each other. -/
theorem turn_neg_mul_turn {N : A} (h : N * N = -1) : turn (-N) * turn N = 1 := by
  rw [turn, turn, smul_mul_smul_comm, inv_sqrt_two_mul_self,
    show (1 + -N) * (1 + N) = (2 : ℂ) • (1 : A) by
      rw [add_mul, mul_add, mul_add, neg_mul N N, h, two_smul]
      noncomm_ring, smul_smul]
  norm_num

/-- The quarter turns about `N` and `-N` are inverse to each other, in the other order. -/
theorem turn_mul_turn_neg {N : A} (h : N * N = -1) : turn N * turn (-N) = 1 := by
  have h' : -N * -N = -1 := by rw [neg_mul_neg, h]
  simpa using turn_neg_mul_turn h'

/-- Two quarter turns about `N` are `N`. -/
theorem turn_mul_turn {N : A} (h : N * N = -1) : turn N * turn N = N := by
  rw [turn, smul_mul_smul_comm, inv_sqrt_two_mul_self,
    show (1 + N) * (1 + N) = (2 : ℂ) • N by
      rw [add_mul, mul_add, mul_add, h, two_smul]
      noncomm_ring, smul_smul]
  norm_num

/-- The product with a quarter turn. -/
theorem mul_turn (P N : A) : P * turn N = ((√2 : ℝ) : ℂ)⁻¹ • (P + P * N) := by
  rw [turn, mul_smul_comm, mul_add, mul_one]

/-- The sum of two elements with square `1` exchanges the quarter turns about them. -/
theorem add_mul_turn {X Z : A} (hX : X * X = 1) (hZ : Z * Z = 1) :
    (X + Z) * turn (Complex.I • Z) = turn (Complex.I • X) * (X + Z) := by
  have h : (X + Z) * Z = X * (X + Z) := by
    rw [add_mul, mul_add, hX, hZ, add_comm]
  rw [turn, turn, mul_smul_comm, smul_mul_assoc, mul_add (X + Z), add_mul (1 : A), mul_smul_comm,
    smul_mul_assoc, h, one_mul, mul_one]

/-- A quarter turn about a scalar is a scalar. -/
theorem turn_smul_one (c : ℂ) : turn (c • (1 : A)) = (((√2 : ℝ) : ℂ)⁻¹ * (1 + c)) • 1 := by
  rw [turn, mul_smul, add_smul, one_smul]

/-- The sign of the axis of a quarter turn may be moved into the scalar. -/
theorem turn_neg_smul (c : ℂ) (P : A) : turn (-(c • P)) = turn (-c • P) := by
  rw [neg_smul]

/-- The adjoint of a quarter turn is the turn about the opposite element. -/
theorem star_turn [StarRing A] [StarModule ℂ A] {N : A} (hs : star N = -N) :
    star (turn N) = turn (-N) := by
  rw [turn, turn, star_smul, star_add, star_one, hs]
  simp

/-- A quarter turn about an antihermitian element is unitary. -/
theorem turn_mem_unitary [StarRing A] [StarModule ℂ A] {N : A} (h : N * N = -1)
    (hs : star N = -N) : turn N ∈ unitary A := by
  rw [Unitary.mem_iff, star_turn hs]
  exact ⟨turn_neg_mul_turn h, turn_mul_turn_neg h⟩

/-- A quarter turn about `N` commutes with what commutes with `N`. -/
theorem turn_mul_of_commute {N P : A} (h : N * P = P * N) : turn N * P = P * turn N := by
  rw [turn, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h, one_mul, mul_one]

/-- A quarter turn about `N` carries `P` to `N * P` when `N` and `P` anticommute. -/
theorem turn_mul_of_anticommute {N P : A} (hN : N * N = -1) (h : N * P = -(P * N)) :
    turn N * P = N * P * turn N := by
  rw [turn, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    show N * P * N = P by
      rw [h, neg_mul, mul_assoc, hN]
      simp, add_comm]

omit [Algebra ℂ A] in
/-- The product `N * M * N` for anticommuting elements. -/
theorem mul_mul_of_anticommute {N M : A} (hN : N * N = -1) (h : N * M = -(M * N)) :
    N * M * N = M := by
  rw [h, neg_mul, mul_assoc, hN]
  simp

/-- A quarter turn about `N` carries that about `M` to that about `N * M`. -/
theorem turn_mul_turn_of_anticommute {N M : A} (hN : N * N = -1) (h : N * M = -(M * N)) :
    turn N * turn M = turn (N * M) * turn N := by
  have h1 : (1 + N) * (1 + M) = (1 + N * M) * (1 + N) := by
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_mul_of_anticommute hN h, one_mul,
      one_mul, one_mul, mul_one, mul_one]
    abel
  rw [turn, turn, turn, smul_mul_smul_comm, smul_mul_smul_comm, h1]

omit [Algebra ℂ A] in
/-- The product of two anticommuting elements with square `-1` has square `-1`. -/
theorem mul_mul_self_of_anticommute {N M : A} (hN : N * N = -1) (hM : M * M = -1)
    (h : N * M = -(M * N)) : N * M * (N * M) = -1 := by
  rw [← mul_assoc, mul_mul_of_anticommute hN h, hM]

/-- Two proportional elements with square `-1` are equal or opposite. -/
theorem eq_or_eq_neg_of_eq_smul [Nontrivial A] {N M : A} {d : ℂ} (h : N = d • M) (hN : N * N = -1)
    (hM : M * M = -1) : N = M ∨ N = -M := by
  have h1 : d * d = 1 := by
    rw [h, smul_mul_smul_comm, hM, smul_neg, neg_inj, ← Algebra.algebraMap_eq_smul_one] at hN
    exact (algebraMap ℂ A).injective (hN.trans (map_one _).symm)
  rcases mul_self_eq_one_iff.mp h1 with rfl | rfl
  · exact Or.inl (h.trans (one_smul _ _))
  · exact Or.inr (h.trans (by rw [neg_smul, one_smul]))

/-- Commutation up to a scalar is carried along an element that intertwines. -/
theorem eq_of_intertwine {W P P' Q Q' : A} {c c' s t : ℂ} (h : W * P = c • (Q * W))
    (h' : W * P' = c' • (Q' * W)) (hP : P * P' = s • (P' * P)) (hQ : Q * Q' = t • (Q' * Q))
    (hne : W * (P' * P) ≠ 0) : s = t := by
  have key : ∀ {P P' Q Q' : A} {c c' : ℂ}, W * P = c • (Q * W) → W * P' = c' • (Q' * W) →
      W * (P * P') = (c * c') • (Q * Q' * W) := fun h h' => by
    rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, h', mul_smul_comm, smul_smul, mul_assoc]
  refine smul_left_injective ℂ hne ?_
  change s • (W * (P' * P)) = t • (W * (P' * P))
  rw [← mul_smul_comm, ← hP, key h h', hQ, smul_mul_assoc, smul_smul, key h' h, smul_smul]
  congr 1
  ring

/-- Commutation up to a scalar is symmetric. -/
theorem exists_smul_of_smul {V P : A} (hne : V * P ≠ 0) (h : ∃ c : ℂ, V * P = c • (P * V)) :
    ∃ c : ℂ, P * V = c • (V * P) := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [hc, h0, zero_smul])
  exact ⟨c⁻¹, by rw [hc, inv_smul_smul₀ hc0]⟩

/-- Of two proportional unitary elements the quotient is a scalar. -/
theorem exists_coe_mul_inv_eq_smul_one [StarRing A] {V Q : unitary A} {d : ℂ}
    (h : (V : A) = d • (Q : A)) : ∃ c : ℂ, ((V * Q⁻¹ : unitary A) : A) = c • 1 :=
  ⟨d, by rw [Submonoid.coe_mul, h, smul_mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
    OneMemClass.coe_one]⟩

/-- A conjugate of a multiple of `P`, from the element to which `P` is carried. -/
theorem coe_conj_eq [StarRing A] {W Q : unitary A} {P R : A} {z i c : ℂ}
    (hQ : (Q : A) = z • i • P) (hc : (W : A) * P = c • (R * W)) :
    ((W * Q * W⁻¹ : unitary A) : A) = (z * i * c) • R := by
  have h : (W : A) * (W⁻¹ : unitary A) = 1 := congrArg Subtype.val (mul_inv_cancel W)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hQ, smul_smul, mul_smul_comm, hc, smul_smul,
    smul_mul_assoc, mul_assoc R, h, mul_one]

/-- The element to which `Q` is carried, from a conjugate of `Q`. -/
theorem mul_eq_of_conj [StarRing A] {W Q : unitary A} {P : A} {z i : ℂ}
    (h : ((W * Q * W⁻¹ : unitary A) : A) = z • i • P) :
    (W : A) * (Q : A) = (z * i) • (P * W) := by
  rw [← smul_mul_assoc, ← smul_smul, ← h, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
    inv_mul_cancel_right]

/-- Conjugation keeps scalars. -/
theorem coe_conj_smul [StarRing A] {W P Q : unitary A} {z : ℂ} (h : (Q : A) = z • (P : A)) :
    ((W * Q * W⁻¹ : unitary A) : A) = z • ((W * P * W⁻¹ : unitary A) : A) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, h, mul_smul_comm, smul_mul_assoc, Submonoid.coe_mul,
    Submonoid.coe_mul]

/-- Multiples of anticommuting elements anticommute. -/
theorem smul_anticommute {P Q : A} (c d : ℂ) (h : P * Q = -(Q * P)) :
    (c • P) * (d • Q) = -((d • Q) * (c • P)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_neg, mul_comm c]

/-- An operator with square `1` or `-1` has a multiple by `i` or `1` with square `-1`. -/
theorem root_mul_self_of {P : A} {t : ZMod 2} (h : P * P = bitSign t • 1) :
    ((if t = 0 then Complex.I else 1) • P) * ((if t = 0 then Complex.I else 1) • P) = -1 := by
  rw [smul_mul_smul_comm, h, smul_smul]
  rcases bit_eq_zero_or_one t with rfl | rfl <;> simp [bitSign_one]

/-- That multiple is antihermitian when `P` is hermitian up to the sign of its square. -/
theorem star_root_of [StarRing A] [StarModule ℂ A] {P : A} {t : ZMod 2}
    (h : star P = bitSign t • P) :
    star ((if t = 0 then Complex.I else 1) • P) = -((if t = 0 then Complex.I else 1) • P) := by
  rw [star_smul, h, smul_smul]
  rcases bit_eq_zero_or_one t with rfl | rfl <;> simp [bitSign_one]

end Algebra

section Exponential

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The exponential of a multiple of an element with square `1`. -/
theorem exp_smul_of_mul_self {Z : B} (h : Z * Z = 1) (a : ℂ) :
    NormedSpace.exp (a • Z) = Complex.cosh a • (1 : B) + Complex.sinh a • Z := by
  have hpow : ∀ n : ℕ,
      Z ^ n = ((1 + (-1) ^ n) / 2 : ℂ) • (1 : B) + ((1 - (-1) ^ n) / 2 : ℂ) • Z := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [pow_mul, sq, h, one_pow, pow_mul]
      simp
    · rw [pow_succ, pow_mul, sq, h, one_pow, one_mul, pow_succ, pow_mul]
      simp
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (a • Z)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  have h3 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-a)
  refine h1.unique ?_
  rw [Complex.cosh, Complex.sinh, Complex.exp_eq_exp_ℂ]
  refine (((h2.add h3).div_const 2).smul_const (1 : B)).add
    (((h2.sub h3).div_const 2).smul_const Z) |>.congr_fun fun n => ?_
  rw [smul_pow, hpow, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, neg_pow]
  simp only [smul_eq_mul]
  congr 2 <;> ring

/-- The exponential `exp (i π Z / 4)` is the quarter turn about `i Z`. -/
theorem exp_quarter {Z : B} (h : Z * Z = 1) :
    NormedSpace.exp ((Complex.I * Real.pi / 4) • Z) =
      ((√2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • Z) := by
  have h4 : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  have h1 : Complex.cosh (Complex.I * Real.pi / 4) = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [mul_div_assoc, mul_comm, Complex.cosh_mul_I, h4, ← Complex.ofReal_cos,
      Real.cos_pi_div_four, ← Complex.ofReal_inv]
    congr 1
    field_simp
    simp
  have h2 : Complex.sinh (Complex.I * Real.pi / 4) = ((√2 : ℝ) : ℂ)⁻¹ * Complex.I := by
    rw [mul_div_assoc, mul_comm, Complex.sinh_mul_I, h4, ← Complex.ofReal_sin,
      Real.sin_pi_div_four, ← Complex.ofReal_inv]
    congr 2
    field_simp
    simp
  rw [exp_smul_of_mul_self h, h1, h2, smul_add, smul_smul]

end Exponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli string with the flips `u.1` and the signs `u.2`. -/
noncomputable def pauliOf (u : (ι → ZMod 2) × (ι → ZMod 2)) : QubitSpace ι →L[ℂ] QubitSpace ι :=
  pauliString u.1 u.2

/-- The symplectic form of two pairs of bit patterns, which vanishes exactly when their Pauli
strings commute. -/
def symp (u v : (ι → ZMod 2) × (ι → ZMod 2)) : ZMod 2 :=
  u.2 ⬝ᵥ v.1 + v.2 ⬝ᵥ u.1

/-- The multiple of a Pauli string by `1` or `i` whose square is `-1`. -/
noncomputable def root (u : (ι → ZMod 2) × (ι → ZMod 2)) : QubitSpace ι →L[ℂ] QubitSpace ι :=
  (if u.2 ⬝ᵥ u.1 = 0 then Complex.I else 1) • pauliOf u

/-- The square of the root of a Pauli string is `-1`. -/
theorem root_mul_self (u : (ι → ZMod 2) × (ι → ZMod 2)) : root u * root u = -1 :=
  root_mul_self_of (pauliString_mul_self u.1 u.2)

/-- The root of a Pauli string is antihermitian. -/
theorem star_root (u : (ι → ZMod 2) × (ι → ZMod 2)) : star (root u) = -root u := by
  have h : star (pauliOf u) = bitSign (u.2 ⬝ᵥ u.1) • pauliOf u := by
    rw [pauliOf, pauliString, star_mul, star_pauliXString, star_pauliZString,
      pauliZString_mul_pauliXString]
    rfl
  exact star_root_of (A := QubitSpace ι →L[ℂ] QubitSpace ι) h

/-- The rotation by a quarter turn about a Pauli string, as a unitary operator. -/
noncomputable def quarterTurn (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨turn (root u), turn_mem_unitary (root_mul_self u) (star_root u)⟩

/-- The product of two Pauli strings. -/
theorem pauliOf_mul (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    pauliOf u * pauliOf v = bitSign (u.2 ⬝ᵥ v.1) • pauliOf (u + v) :=
  pauliString_mul _ _ _ _

/-- Two Pauli strings commute up to the sign of their symplectic form. -/
theorem pauliOf_mul_comm (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    pauliOf u * pauliOf v = bitSign (symp u v) • (pauliOf v * pauliOf u) :=
  pauliString_mul_comm _ _ _ _

/-- The unitary operator `W` carries the Pauli string of `u` to a multiple of that of `v`. -/
def Carries (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    Prop :=
  ∃ c : ℂ, (W : QubitSpace ι →L[ℂ] QubitSpace ι) * pauliOf u = c • (pauliOf v * W)

/-- What `V` carries to `v` and `W` carries on to `w` is carried by `W * V` to `w`. -/
theorem Carries.mul {V W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {u v w : (ι → ZMod 2) × (ι → ZMod 2)} (hW : Carries W v w) (hV : Carries V u v) :
    Carries (W * V) u w := by
  obtain ⟨c, hc⟩ := hW
  obtain ⟨d, hd⟩ := hV
  refine ⟨d * c, ?_⟩
  rw [Submonoid.coe_mul, mul_assoc, hd, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc, smul_smul,
    mul_assoc]

/-- A quarter turn about the string of `w` adds `w` to the patterns whose strings anticommute with
it and keeps the others. -/
theorem carries_quarterTurn (w u : (ι → ZMod 2) × (ι → ZMod 2)) :
    Carries (quarterTurn w) u (u + symp w u • w) := by
  rcases bit_eq_zero_or_one (symp w u) with h | h
  · refine ⟨1, ?_⟩
    rw [h, zero_smul, add_zero, one_smul]
    refine turn_mul_of_commute ?_
    rw [root, smul_mul_assoc, mul_smul_comm, pauliOf_mul_comm, h, bitSign_zero, one_smul]
  · refine ⟨(if w.2 ⬝ᵥ w.1 = 0 then Complex.I else 1) * bitSign (w.2 ⬝ᵥ u.1), ?_⟩
    refine (turn_mul_of_anticommute (root_mul_self w) ?_).trans ?_
    · rw [root, smul_mul_assoc, mul_smul_comm, pauliOf_mul_comm, h, bitSign_one, smul_smul, mul_neg,
        mul_one]
      exact neg_smul (_ : ℂ) (pauliOf u * pauliOf w)
    · rw [root, smul_mul_assoc, pauliOf_mul, h, one_smul, smul_smul, smul_mul_assoc, add_comm w u]
      rfl

/-! ### The symplectic form -/

omit [DecidableEq ι] in
/-- The symplectic form is symmetric, as its values are bits. -/
theorem symp_comm (u v : (ι → ZMod 2) × (ι → ZMod 2)) : symp u v = symp v u := add_comm _ _

omit [DecidableEq ι] in
/-- The symplectic form is alternating. -/
theorem symp_self (u : (ι → ZMod 2) × (ι → ZMod 2)) : symp u u = 0 := ZModModule.add_self _

omit [DecidableEq ι] in
/-- The symplectic form is additive in the second pattern. -/
theorem symp_add (u v w : (ι → ZMod 2) × (ι → ZMod 2)) : symp u (v + w) = symp u v + symp u w := by
  simp only [symp, Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
  ring

omit [DecidableEq ι] in
/-- The symplectic form is additive in the first pattern. -/
theorem add_symp (u v w : (ι → ZMod 2) × (ι → ZMod 2)) : symp (u + v) w = symp u w + symp v w := by
  rw [symp_comm, symp_add, symp_comm w, symp_comm w]

omit [DecidableEq ι] in
/-- The symplectic form of a multiple. -/
theorem symp_smul (t : ZMod 2) (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    symp u (t • v) = t * symp u v := by
  rcases bit_eq_zero_or_one t with rfl | rfl
  · simp [symp]
  · rw [one_smul, one_mul]

/-- The transvection along `a`: it adds `a` to the patterns `u` with `symp a u = 1`. -/
def transvection (a u : (ι → ZMod 2) × (ι → ZMod 2)) : (ι → ZMod 2) × (ι → ZMod 2) :=
  u + symp a u • a

omit [DecidableEq ι] in
/-- A transvection along `a` keeps the patterns orthogonal to `a`. -/
theorem transvection_of_eq_zero {a u : (ι → ZMod 2) × (ι → ZMod 2)} (h : symp a u = 0) :
    transvection a u = u := by
  rw [transvection, h, zero_smul, add_zero]

omit [DecidableEq ι] in
/-- The transvection along `u + v` carries `u` to `v` when their form is `1`. -/
theorem transvection_add {u v : (ι → ZMod 2) × (ι → ZMod 2)} (h : symp u v = 1) :
    transvection (u + v) u = v := by
  rw [transvection, add_symp, symp_self, zero_add, symp_comm, h, one_smul, ← add_assoc,
    ZModModule.add_self, zero_add]

omit [DecidableEq ι] in
/-- Transvections keep the symplectic form. -/
theorem symp_transvection (a u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    symp (transvection a u) (transvection a v) = symp u v := by
  have h : ∀ t : ZMod 2, symp (t • a) v = t * symp a v := fun t => by
    rw [symp_comm, symp_smul, symp_comm]
  have h' : ∀ t : ZMod 2, symp (t • a) a = 0 := fun t => by
    rw [symp_comm, symp_smul, symp_self, mul_zero]
  rw [transvection, transvection, symp_add, add_symp, symp_smul, add_symp, h, h', symp_comm u a,
    add_zero, mul_comm (symp a v), add_assoc, ZModModule.add_self, add_zero]

omit [DecidableEq ι] in
/-- Products of transvections keep the symplectic form. -/
theorem symp_foldr (L : List ((ι → ZMod 2) × (ι → ZMod 2))) (u v : (ι → ZMod 2) × (ι → ZMod 2)) :
    symp (L.foldr transvection u) (L.foldr transvection v) = symp u v := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, List.foldr_cons, symp_transvection, ih]

omit [DecidableEq ι] in
/-- Any two pairs of patterns with symplectic form `1` are joined by transvections that keep every
pattern orthogonal to all four. -/
theorem exists_foldr_transvection {u v p q : (ι → ZMod 2) × (ι → ZMod 2)} (huv : symp u v = 1)
    (hpq : symp p q = 1) : ∃ L : List ((ι → ZMod 2) × (ι → ZMod 2)),
      L.foldr transvection u = p ∧ L.foldr transvection v = q ∧
        ∀ w, symp u w = 0 → symp v w = 0 → symp p w = 0 → symp q w = 0 →
          L.foldr transvection w = w := by
  have hkeep : ∀ {x y w : (ι → ZMod 2) × (ι → ZMod 2)}, symp x w = 0 → symp y w = 0 →
      transvection (x + y) w = w := fun hx hy =>
    transvection_of_eq_zero (by rw [add_symp, hx, hy, add_zero])
  -- the first vector
  obtain ⟨L, hLu, hLw⟩ : ∃ L : List ((ι → ZMod 2) × (ι → ZMod 2)), L.foldr transvection u = p ∧
      ∀ w, symp u w = 0 → symp v w = 0 → symp p w = 0 → symp q w = 0 →
        L.foldr transvection w = w := by
    obtain ⟨a, hua, hpa, haw⟩ : ∃ a, symp u a = 1 ∧ symp p a = 1 ∧
        ∀ w, symp v w = 0 → symp q w = 0 → symp a w = 0 := by
      rcases bit_eq_zero_or_one (symp p v) with h | h
      · rcases bit_eq_zero_or_one (symp u q) with h' | h'
        · exact ⟨v + q, by rw [symp_add, huv, h', add_zero], by rw [symp_add, h, hpq, zero_add],
            fun w hv hq => by rw [add_symp, hv, hq, add_zero]⟩
        · exact ⟨q, h', hpq, fun w _ hq => hq⟩
      · exact ⟨v, huv, h, fun w hv _ => hv⟩
    refine ⟨[a + p, u + a], ?_, fun w hu hv hp hq => ?_⟩
    · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, transvection_add hua,
        transvection_add ((symp_comm _ _).trans hpa)]
    · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, hkeep hu (haw w hv hq),
        hkeep (haw w hv hq) hp]
  -- the second vector
  set v' := L.foldr transvection v with hv'
  have hpv : symp p v' = 1 := by rw [← hLu, hv', symp_foldr, huv]
  obtain ⟨M, hMp, hMv, hMw⟩ : ∃ M : List ((ι → ZMod 2) × (ι → ZMod 2)),
      M.foldr transvection p = p ∧ M.foldr transvection v' = q ∧
        ∀ w, symp p w = 0 → symp v' w = 0 → symp q w = 0 → M.foldr transvection w = w := by
    rcases bit_eq_zero_or_one (symp v' q) with h | h
    · refine ⟨[v' + p + q, p], ?_, ?_, fun w hp hv hq => ?_⟩
      · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil,
          transvection_of_eq_zero (symp_self p), transvection_of_eq_zero]
        rw [add_symp, add_symp, symp_self, add_zero, symp_comm v', symp_comm q, hpv, hpq]
        decide
      · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil,
          show transvection p v' = v' + p by rw [transvection, hpv, one_smul], transvection_add]
        rw [add_symp, h, hpq, zero_add]
      · rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, transvection_of_eq_zero hp,
          transvection_of_eq_zero]
        rw [add_symp, add_symp, hv, hp, hq, add_zero, add_zero]
    · refine ⟨[v' + q], ?_, ?_, fun w hp hv hq => ?_⟩
      · rw [List.foldr_cons, List.foldr_nil, transvection_of_eq_zero]
        rw [add_symp, symp_comm v', symp_comm q, hpv, hpq]
        decide
      · rw [List.foldr_cons, List.foldr_nil, transvection_add h]
      · rw [List.foldr_cons, List.foldr_nil, hkeep hv hq]
  refine ⟨M ++ L, ?_, ?_, fun w hu hv hp hq => ?_⟩
  · rw [List.foldr_append, hLu, hMp]
  · rw [List.foldr_append, ← hv', hMv]
  · rw [List.foldr_append, hLw w hu hv hp hq, hMw w hp _ hq]
    rw [hv', ← hLw w hu hv hp hq, symp_foldr, hv]

/-- The pattern with the flip `p.1` and the sign `p.2` at the qubit `e` and nothing elsewhere. -/
def atQubit (e : ι) (p : ZMod 2 × ZMod 2) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (Pi.single e p.1, Pi.single e p.2)

/-- The symplectic form with a pattern at one qubit. -/
theorem symp_atQubit (u : (ι → ZMod 2) × (ι → ZMod 2)) (e : ι) (p : ZMod 2 × ZMod 2) :
    symp u (atQubit e p) = u.2 e * p.1 + p.2 * u.1 e := by
  rw [symp, atQubit, dotProduct_single, single_dotProduct]

/-- A map of the patterns that keeps the symplectic form is undone on the single flips and signs by
a product of transvections. -/
theorem exists_foldr_transvection_atQubit {f : (ι → ZMod 2) × (ι → ZMod 2) →
      (ι → ZMod 2) × (ι → ZMod 2)} (hf : ∀ u v, symp (f u) (f v) = symp u v) (S : Finset ι) :
    ∃ L : List ((ι → ZMod 2) × (ι → ZMod 2)), ∀ e ∈ S,
      L.foldr transvection (f (atQubit e (1, 0))) = atQubit e (1, 0) ∧
        L.foldr transvection (f (atQubit e (0, 1))) = atQubit e (0, 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert e S he ih =>
    obtain ⟨L, hL⟩ := ih
    have hxz : symp (atQubit e (1, 0)) (atQubit e (0, 1)) = 1 := by
      rw [symp_atQubit]
      simp [atQubit]
    obtain ⟨M, hM1, hM2, hM⟩ := exists_foldr_transvection
      (((symp_foldr L _ _).trans (hf (atQubit e (1, 0)) (atQubit e (0, 1)))).trans hxz) hxz
    refine ⟨M ++ L, fun d hd => ?_⟩
    rw [List.foldr_append, List.foldr_append]
    rcases Finset.mem_insert.mp hd with rfl | hdS
    · exact ⟨hM1, hM2⟩
    · have hde : d ≠ e := fun h => he (h ▸ hdS)
      have h0 : ∀ p q : ZMod 2 × ZMod 2, symp (atQubit e p) (atQubit d q) = 0 := fun p q => by
        rw [symp_atQubit]
        simp [atQubit, hde]
      have hkeep : ∀ q : ZMod 2 × ZMod 2, L.foldr transvection (f (atQubit d q)) = atQubit d q →
          M.foldr transvection (L.foldr transvection (f (atQubit d q))) = atQubit d q := by
        intro q hq
        have h1 : ∀ p, symp (L.foldr transvection (f (atQubit e p))) (atQubit d q) = 0 := by
          intro p
          rw [← hq, symp_foldr, hf, h0]
        rw [hq]
        exact hM _ (h1 _) (h1 _) (h0 _ _) (h0 _ _)
      exact ⟨hkeep _ (hL d hdS).1, hkeep _ (hL d hdS).2⟩

/-- A set of patterns that contains the single flips, the single signs and a flip with a sign at
another qubit, and with any two patterns of symplectic form `1` their sum, contains every
pattern. -/
theorem mem_of_add_mem {R : Set ((ι → ZMod 2) × (ι → ZMod 2))} (h0 : 0 ∈ R)
    (hX : ∀ e, atQubit e (1, 0) ∈ R) (hZ : ∀ e, atQubit e (0, 1) ∈ R)
    (hZX : ∀ e f, e ≠ f → atQubit e (0, 1) + atQubit f (1, 0) ∈ R)
    (hadd : ∀ u ∈ R, ∀ v ∈ R, symp u v = 1 → u + v ∈ R) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    u ∈ R := by
  have hadd' : ∀ (e : ι) (p q : ZMod 2 × ZMod 2), atQubit e p + atQubit e q = atQubit e (p + q) :=
    fun e p q => by simp only [atQubit, Prod.mk_add_mk, ← Pi.single_add, Prod.fst_add, Prod.snd_add]
  have hone : ∀ e p, atQubit e p ∈ R := by
    intro e p
    have h11 : atQubit e (1, 1) ∈ R := by
      rw [show ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1) from rfl, ← hadd']
      refine hadd _ (hX e) _ (hZ e) ?_
      rw [symp_atQubit]
      simp [atQubit]
    have h00 : atQubit e (0, 0) ∈ R := by
      rwa [show atQubit e (0, 0) = (0 : (ι → ZMod 2) × (ι → ZMod 2)) by simp [atQubit]]
    obtain ⟨a, b⟩ := p
    rcases bit_eq_zero_or_one a with rfl | rfl <;> rcases bit_eq_zero_or_one b with rfl | rfl
    exacts [h00, hZ e, hX e, h11]
  -- the entry at a qubit can be changed from a nonzero value to another
  have hchange : ∀ (e : ι) (p : ZMod 2 × ZMod 2), p ≠ 0 → ∀ v ∈ R, (v.1 e, v.2 e) ≠ 0 →
      v + atQubit e ((v.1 e, v.2 e) + p) ∈ R := by
    intro e p hp v hv hve
    by_cases h : (v.1 e, v.2 e) = p
    · rw [h, ZModModule.add_self, show atQubit e (0 : ZMod 2 × ZMod 2) =
        (0 : (ι → ZMod 2) × (ι → ZMod 2)) by simp [atQubit], add_zero]
      exact hv
    · refine hadd v hv _ (hone _ _) ?_
      rw [symp_atQubit]
      have key : ∀ r p : ZMod 2 × ZMod 2, r ≠ 0 → p ≠ 0 → r ≠ p →
          r.2 * (r + p).1 + (r + p).2 * r.1 = 1 := by decide
      exact key (v.1 e, v.2 e) p hve hp h
  have htwo : ∀ e f, e ≠ f → ∀ p q : ZMod 2 × ZMod 2, p ≠ 0 → q ≠ 0 →
      atQubit e p + atQubit f q ∈ R := by
    intro e f hef p q hp hq
    have h1 := hchange e p hp _ (hZX e f hef) (by simp [atQubit, hef])
    have h2 := hchange f q hq _ h1 (by simp [atQubit, hef.symm])
    have h3 : atQubit e (0, 1) + atQubit f (1, 0) +
        atQubit e (((atQubit e (0, 1) + atQubit f (1, 0)).1 e,
          (atQubit e (0, 1) + atQubit f (1, 0)).2 e) + p) = atQubit e p + atQubit f (1, 0) := by
      have : ((atQubit e (0, 1) + atQubit f (1, 0)).1 e,
          (atQubit e (0, 1) + atQubit f (1, 0)).2 e) = ((0, 1) : ZMod 2 × ZMod 2) := by
        simp [atQubit, hef]
      rw [this, add_right_comm, hadd', ← add_assoc, ZModModule.add_self, zero_add]
    rw [h3] at h2
    have h4 : ((atQubit e p + atQubit f (1, 0)).1 f, (atQubit e p + atQubit f (1, 0)).2 f) =
        ((1, 0) : ZMod 2 × ZMod 2) := by
      simp [atQubit, hef.symm]
    rwa [h4, add_assoc, hadd', ← add_assoc ((1, 0) : ZMod 2 × ZMod 2), ZModModule.add_self,
      zero_add] at h2
  suffices h : ∀ (S : Finset ι) (u : (ι → ZMod 2) × (ι → ZMod 2)),
      (∀ e, e ∉ S → u.1 e = 0 ∧ u.2 e = 0) → u ∈ R from
    h Finset.univ u fun e he => absurd (Finset.mem_univ e) he
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u hu
    rwa [show u = 0 from Prod.ext (funext fun e => (hu e (Finset.notMem_empty e)).1)
      (funext fun e => (hu e (Finset.notMem_empty e)).2)]
  | insert f S hf ih =>
    intro u hu
    set q : ZMod 2 × ZMod 2 := (u.1 f, u.2 f) with hq
    set v := u + atQubit f q with hv
    have huv : u = v + atQubit f q := by rw [hv, add_assoc, ZModModule.add_self, add_zero]
    have hvS : ∀ e, e ∉ S → v.1 e = 0 ∧ v.2 e = 0 := by
      intro e he
      by_cases hef : e = f
      · subst hef
        simp [hv, hq, atQubit, ZModModule.add_self]
      · have := hu e (by simp [hef, he])
        simp [hv, atQubit, hef, this.1, this.2]
    by_cases hq0 : q = 0
    · rw [huv, hq0, show atQubit f (0 : ZMod 2 × ZMod 2) = (0 : (ι → ZMod 2) × (ι → ZMod 2)) by
        simp [atQubit], add_zero]
      exact ih v hvS
    by_cases hv0 : ∀ e, (v.1 e, v.2 e) = (0 : ZMod 2 × ZMod 2)
    · rw [huv, show v = 0 from Prod.ext (funext fun e => congrArg Prod.fst (hv0 e))
        (funext fun e => congrArg Prod.snd (hv0 e)), zero_add]
      exact hone f q
    obtain ⟨e, he⟩ := not_forall.mp hv0
    have heS : e ∈ S := by
      by_contra h
      exact he (Prod.ext (hvS e h).1 (hvS e h).2)
    have hef : e ≠ f := fun h => hf (h ▸ heS)
    obtain ⟨p, hp0, hp⟩ : ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ v.2 e * p.1 + p.2 * v.1 e = 1 :=
      (by decide : ∀ r : ZMod 2 × ZMod 2, r ≠ 0 →
        ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ r.2 * p.1 + p.2 * r.1 = 1) (v.1 e, v.2 e) he
    have h1 : v + atQubit e p ∈ R := ih _ fun i hi => by
      have hie : i ≠ e := fun h => hi (h ▸ heS)
      have := hvS i hi
      simp [atQubit, hie, this.1, this.2]
    have h2 := hadd _ h1 _ (htwo e f hef p q hp0 hq0) (by
      have := hvS f hf
      rw [symp_add, symp_atQubit, symp_atQubit]
      simp only [atQubit, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hef.symm, this.1, this.2]
      linear_combination hp + p.1 * p.2 * (by decide : (2 : ZMod 2) = 0))
    rwa [add_assoc, ← add_assoc (atQubit e p), ZModModule.add_self, zero_add, ← huv] at h2

/-! ### Quarter turns generate -/

/-- A Pauli string is a multiple of its root. -/
theorem pauliOf_eq_smul_root (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    pauliOf u = (if u.2 ⬝ᵥ u.1 = 0 then Complex.I else 1)⁻¹ • root u := by
  rw [root, inv_smul_smul₀]
  split_ifs
  exacts [Complex.I_ne_zero, one_ne_zero]

/-- Pauli strings with symplectic form `1` anticommute. -/
theorem pauliOf_anticommute {u v : (ι → ZMod 2) × (ι → ZMod 2)} (h : symp u v = 1) :
    pauliOf u * pauliOf v = -(pauliOf v * pauliOf u) := by
  rw [pauliOf_mul_comm, h, bitSign_one]
  exact neg_one_smul ℂ (pauliOf v * pauliOf u)

/-- The roots of Pauli strings with symplectic form `1` anticommute. -/
theorem root_anticommute {u v : (ι → ZMod 2) × (ι → ZMod 2)} (h : symp u v = 1) :
    root u * root v = -(root v * root u) :=
  smul_anticommute _ _ (pauliOf_anticommute h)

/-- With the quarter turns about two anticommuting strings a group contains that about their
product. -/
theorem quarterTurn_add_mem {G : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    {u v : (ι → ZMod 2) × (ι → ZMod 2)} (hu : quarterTurn u ∈ G) (hv : quarterTurn v ∈ G)
    (h : symp u v = 1) : quarterTurn (u + v) ∈ G := by
  have hanti := root_anticommute h
  obtain ⟨d, hd⟩ : ∃ d : ℂ, root u * root v = d • root (u + v) := by
    have h1 : ∀ a b : ℂ, (a • pauliOf u) * (b • pauliOf v) = (a * b * bitSign (u.2 ⬝ᵥ v.1) *
        (if (u + v).2 ⬝ᵥ (u + v).1 = 0 then Complex.I else 1)⁻¹) • root (u + v) := fun a b => by
      rw [smul_mul_smul_comm, pauliOf_mul, pauliOf_eq_smul_root (u + v), smul_smul, smul_smul]
    exact ⟨_, h1 _ _⟩
  have hturn := turn_mul_turn_of_anticommute (root_mul_self u) hanti
  rcases eq_or_eq_neg_of_eq_smul hd
    (mul_mul_self_of_anticommute (root_mul_self u) (root_mul_self v) hanti)
    (root_mul_self (u + v)) with h1 | h1
  · rw [h1] at hturn
    have h2 : quarterTurn u * quarterTurn v = quarterTurn (u + v) * quarterTurn u :=
      Subtype.ext hturn
    rw [eq_mul_inv_of_mul_eq h2.symm]
    exact G.mul_mem (G.mul_mem hu hv) (G.inv_mem hu)
  · rw [h1] at hturn
    have h2 : quarterTurn (u + v) * (quarterTurn u * quarterTurn v) = quarterTurn u := by
      refine Subtype.ext ?_
      have h3 := turn_mul_turn_neg (root_mul_self (u + v))
      change turn (root (u + v)) * (turn (root u) * turn (root v)) = turn (root u)
      rw [hturn, ← mul_assoc, h3, one_mul]
    rw [eq_mul_inv_of_mul_eq h2]
    exact G.mul_mem hu (G.inv_mem (G.mul_mem hu hv))

/-- The Pauli string of a pattern as a unitary operator. -/
noncomputable def pauliGate (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨pauliOf u, pauliXString_mul_pauliZString_mem_unitary u.1 u.2⟩

/-- The form of two patterns is that of the patterns to which a unitary operator carries them. -/
theorem Carries.symp_eq {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {u v u' v' : (ι → ZMod 2) × (ι → ZMod 2)} (h : Carries W u v) (h' : Carries W u' v') :
    symp u u' = symp v v' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have h1 := eq_of_intertwine hc hc' (pauliOf_mul_comm u u') (pauliOf_mul_comm v v')
    (coe_unitary_ne_zero (W * (pauliGate u' * pauliGate u)))
  revert h1
  rcases bit_eq_zero_or_one (symp u u') with h | h <;>
    rcases bit_eq_zero_or_one (symp v v') with h' | h' <;> rw [h, h'] <;>
    simp only [bitSign_zero, bitSign_one] <;> norm_num

/-- A product of quarter turns carries a pattern along the product of the transvections. -/
theorem carries_prod_quarterTurn (L : List ((ι → ZMod 2) × (ι → ZMod 2)))
    (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    Carries (L.map quarterTurn).prod u (L.foldr transvection u) := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.foldr_cons]
    exact (carries_quarterTurn a _).mul ih

/-- A product of quarter turns carries on what a unitary operator carries. -/
theorem Carries.prod_quarterTurn_mul {V : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {u v : (ι → ZMod 2) × (ι → ZMod 2)} (h : Carries V u v)
    (L : List ((ι → ZMod 2) × (ι → ZMod 2))) :
    Carries ((L.map quarterTurn).prod * V) u (L.foldr transvection v) :=
  (carries_prod_quarterTurn L v).mul h

/-- The operator `σˣ` on a qubit is a Pauli string. -/
theorem pauliX_eq_pauliOf (e : ι) : pauliX e = pauliOf (atQubit e (1, 0)) := by
  rw [pauliX_eq_pauliString, pauliOf, atQubit, Pi.single_zero]

/-- The operator `σᶻ` on a qubit is a Pauli string. -/
theorem pauliZ_eq_pauliOf (e : ι) : pauliZ e = pauliOf (atQubit e (0, 1)) := by
  rw [pauliZ_eq_pauliString, pauliOf, atQubit, Pi.single_zero]

/-- A unitary operator that keeps the single flips and signs up to scalars is a multiple of a Pauli
string. -/
theorem exists_eq_smul_root {V : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hX : ∀ e, Carries V (atQubit e (1, 0)) (atQubit e (1, 0)))
    (hZ : ∀ e, Carries V (atQubit e (0, 1)) (atQubit e (0, 1))) :
    ∃ (u : (ι → ZMod 2) × (ι → ZMod 2)) (c : ℂ),
      (V : QubitSpace ι →L[ℂ] QubitSpace ι) = c • root u := by
  have h : ∀ u, Carries V u u → ∃ c : ℂ, pauliOf u * (V : QubitSpace ι →L[ℂ] QubitSpace ι) =
      c • ((V : QubitSpace ι →L[ℂ] QubitSpace ι) * pauliOf u) := fun u hu =>
    exists_smul_of_smul (coe_unitary_ne_zero (V * pauliGate u)) hu
  obtain ⟨c, e, z, hV⟩ := exists_eq_smul_pauliString (coe_unitary_ne_zero V)
    (fun i => by
      rw [pauliX_eq_pauliOf]
      exact h _ (hX i))
    (fun i => by
      rw [pauliZ_eq_pauliOf]
      exact h _ (hZ i))
  refine ⟨(e, z), c * (if z ⬝ᵥ e = 0 then Complex.I else 1)⁻¹, ?_⟩
  rw [hV, mul_smul, show pauliString e z = pauliOf (e, z) from rfl]
  exact congrArg (c • ·) (pauliOf_eq_smul_root (e, z))

/-- A group that contains the phases and the quarter turns contains every unitary operator that
carries Pauli strings to multiples of Pauli strings. -/
theorem mem_of_forall_carries {G : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    (hphase : ∀ W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∃ c : ℂ, (W : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1) → W ∈ G)
    (hturn : ∀ u, quarterTurn u ∈ G) {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ u, ∃ v, Carries W u v) : W ∈ G := by
  choose f hf using hW
  obtain ⟨L, hL⟩ := exists_foldr_transvection_atQubit (fun u v => ((hf u).symp_eq (hf v)).symm)
    Finset.univ
  have hg : (L.map quarterTurn).prod ∈ G := G.list_prod_mem fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact hturn a
  have hX : ∀ e, Carries ((L.map quarterTurn).prod * W) (atQubit e (1, 0)) (atQubit e (1, 0)) :=
    fun e => by
      have h := (hf (atQubit e (1, 0))).prod_quarterTurn_mul L
      rwa [(hL e (Finset.mem_univ e)).1] at h
  have hZ : ∀ e, Carries ((L.map quarterTurn).prod * W) (atQubit e (0, 1)) (atQubit e (0, 1)) :=
    fun e => by
      have h := (hf (atQubit e (0, 1))).prod_quarterTurn_mul L
      rwa [(hL e (Finset.mem_univ e)).2] at h
  refine (G.mul_mem_cancel_left hg).mp ?_
  obtain ⟨u, c, hV⟩ := exists_eq_smul_root hX hZ
  have hq : quarterTurn u * quarterTurn u ∈ G := G.mul_mem (hturn u) (hturn u)
  refine (G.mul_mem_cancel_right (G.inv_mem hq)).mp (hphase _ ?_)
  refine exists_coe_mul_inv_eq_smul_one (A := QubitSpace ι →L[ℂ] QubitSpace ι) (d := c) ?_
  exact hV.trans (congrArg _ (turn_mul_turn (root_mul_self u)).symm)

/-! ### The gates -/

/-- The Hadamard gates `(σˣ + σᶻ) / √2`, the gates `exp (i π σᶻ / 4)` and the controlled negations
on the qubits of a register, with the phases. -/
def cliffordGates (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
  {W | (∃ e, (W : QubitSpace ι →L[ℂ] QubitSpace ι) =
      ((√2 : ℝ) : ℂ)⁻¹ • (pauliX e + pauliZ e)) ∨
    (∃ e, (W : QubitSpace ι →L[ℂ] QubitSpace ι) =
      NormedSpace.exp ((Complex.I * Real.pi / 4) • pauliZ e)) ∨
    (∃ e f, e ≠ f ∧ ∀ y : ι → ZMod 2,
      (W : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single y 1) =
        EuclideanSpace.single (y + Pi.single f (y e)) 1) ∨
    ∃ c : ℂ, (W : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1}

/-- The root of `σˣ` is `i σˣ`. -/
theorem root_atQubit_flip (e : ι) : root (atQubit e (1, 0)) = Complex.I • pauliX e := by
  rw [root, pauliX_eq_pauliOf, if_pos (by simp [atQubit])]

/-- The root of `σᶻ` is `i σᶻ`. -/
theorem root_atQubit_sign (e : ι) : root (atQubit e (0, 1)) = Complex.I • pauliZ e := by
  rw [root, pauliZ_eq_pauliOf, if_pos (by simp [atQubit])]

/-- The quarter turn about `σᶻ` is the gate `exp (i π σᶻ / 4)`. -/
theorem coe_quarterTurn_sign (e : ι) :
    (quarterTurn (atQubit e (0, 1)) : QubitSpace ι →L[ℂ] QubitSpace ι) =
      NormedSpace.exp ((Complex.I * Real.pi / 4) • pauliZ e) := by
  rw [exp_quarter (pauliZ_mul_self e), ← root_atQubit_sign]
  rfl

/-- The Hadamard gate, as the product of `σˣ` and a quarter turn. -/
noncomputable def hadamardGate (e : ι) : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  pauliGate (atQubit e (1, 0)) * quarterTurn (atQubit e (1, 1))

/-- The formula of the Hadamard gate. -/
theorem coe_hadamardGate (e : ι) : (hadamardGate e : QubitSpace ι →L[ℂ] QubitSpace ι) =
    ((√2 : ℝ) : ℂ)⁻¹ • (pauliX e + pauliZ e) := by
  have h1 : pauliOf (atQubit e (1, 0)) * root (atQubit e (1, 1)) = pauliOf (atQubit e (0, 1)) := by
    rw [root, if_neg (by simp [atQubit]), one_smul, pauliOf_mul]
    have h2 : atQubit e (1, 0) + atQubit e (1, 1) = atQubit e (0, 1) := by
      simp only [atQubit, Prod.mk_add_mk, ← Pi.single_add]
      rfl
    rw [h2]
    simp [atQubit]
  rw [hadamardGate, Submonoid.coe_mul, pauliX_eq_pauliOf, pauliZ_eq_pauliOf, ← h1]
  exact mul_turn _ _

/-- Conjugation by the Hadamard gate carries the quarter turn about `Z` to that about `X`. -/
theorem hadamardGate_mul_quarterTurn (e : ι) :
    hadamardGate e * quarterTurn (atQubit e (0, 1)) =
      quarterTurn (atQubit e (1, 0)) * hadamardGate e := by
  refine Subtype.ext ?_
  have h := add_mul_turn (pauliX_mul_self e) (pauliZ_mul_self e)
  rw [← root_atQubit_flip, ← root_atQubit_sign] at h
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_hadamardGate, smul_mul_assoc, mul_smul_comm]
  exact congrArg _ h

/-- The value of a quarter turn on a basis vector. -/
theorem turn_smul_pauliOf_single (c : ℂ) (u : (ι → ZMod 2) × (ι → ZMod 2)) (y : ι → ZMod 2) :
    turn (c • pauliOf u) (EuclideanSpace.single y 1) = ((√2 : ℝ) : ℂ)⁻¹ •
      (EuclideanSpace.single y 1 +
        (c * bitSign (u.2 ⬝ᵥ y)) • EuclideanSpace.single (y + u.1) 1) := by
  have h : pauliOf u (EuclideanSpace.single y 1) =
      bitSign (u.2 ⬝ᵥ y) • EuclideanSpace.single (y + u.1) 1 := by
    rw [pauliOf, pauliString_single, smul_single]
  rw [turn, mul_smul, ← h]
  rfl

/-- Three quarter turns negate the qubit `f` when the bit at `e` is set, up to the phase of the
quarter turn about the identity. -/
theorem controlled_single {e f : ι} (hef : e ≠ f) (y : ι → ZMod 2) :
    turn (root (atQubit e (0, 1))) (turn (root (atQubit f (1, 0)))
        (turn (-root (atQubit e (0, 1) + atQubit f (1, 0))) (EuclideanSpace.single y 1))) =
      turn (root (0 : (ι → ZMod 2) × (ι → ZMod 2)))
        (EuclideanSpace.single (y + Pi.single f (y e)) 1) := by
  have a0 : ∀ y : ι → ZMod 2, turn (root (0 : (ι → ZMod 2) × (ι → ZMod 2)))
      (EuclideanSpace.single y 1) = ((√2 : ℝ) : ℂ)⁻¹ •
        (EuclideanSpace.single y 1 + Complex.I • EuclideanSpace.single y 1) := fun y => by
    rw [root, if_pos (by simp), turn_smul_pauliOf_single]
    simp
  have a1 : ∀ y : ι → ZMod 2, turn (root (atQubit e (0, 1)))
      (EuclideanSpace.single y 1) = ((√2 : ℝ) : ℂ)⁻¹ • (EuclideanSpace.single y 1 +
        (Complex.I * bitSign (y e)) • EuclideanSpace.single y 1) := fun y => by
    rw [root, if_pos (by simp [atQubit]), turn_smul_pauliOf_single]
    simp [atQubit]
  have a2 : ∀ y : ι → ZMod 2, turn (root (atQubit f (1, 0)))
      (EuclideanSpace.single y 1) = ((√2 : ℝ) : ℂ)⁻¹ • (EuclideanSpace.single y 1 +
        Complex.I • EuclideanSpace.single (y + Pi.single f 1) 1) := fun y => by
    rw [root, if_pos (by simp [atQubit]), turn_smul_pauliOf_single]
    simp [atQubit]
  have a3 : ∀ y : ι → ZMod 2, turn (-root (atQubit e (0, 1) + atQubit f (1, 0)))
      (EuclideanSpace.single y 1) = ((√2 : ℝ) : ℂ)⁻¹ • (EuclideanSpace.single y 1 +
        (-Complex.I * bitSign (y e)) • EuclideanSpace.single (y + Pi.single f 1) 1) := fun y => by
    rw [root, if_pos (by simp [atQubit, hef]), turn_neg_smul, turn_smul_pauliOf_single]
    simp [atQubit]
  have h2 : y + Pi.single f 1 + Pi.single f 1 = y := by
    rw [add_assoc, ZModModule.add_self, add_zero]
  have h3 : (y + Pi.single f 1 : ι → ZMod 2) e = y e := by simp [hef]
  have h4 := inv_sqrt_two_mul_self
  generalize ((√2 : ℝ) : ℂ)⁻¹ = r at *
  simp only [a0, a3, map_smul, map_add, a2, a1, h2, h3]
  rcases bit_eq_zero_or_one (y e) with h | h
  · rw [h, bitSign_zero, Pi.single_zero, add_zero]
    match_scalars
    · linear_combination (2 * r * (1 + Complex.I)) * h4 - r ^ 3 * (1 + Complex.I) * Complex.I_sq
    · ring
  · rw [h, bitSign_one]
    match_scalars
    · linear_combination r ^ 3 * (1 - Complex.I) * Complex.I_sq
    · linear_combination (2 * r * (1 + Complex.I)) * h4 - 2 * r ^ 3 * Complex.I_sq

/-- The controlled negation, as a product of quarter turns. -/
noncomputable def controlledNot (e f : ι) : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  (quarterTurn 0)⁻¹ * (quarterTurn (atQubit e (0, 1)) * quarterTurn (atQubit f (1, 0)) *
    (quarterTurn (atQubit e (0, 1) + atQubit f (1, 0)))⁻¹)

/-- The inverse of a quarter turn is that about the opposite root. -/
theorem coe_inv_quarterTurn (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    ((quarterTurn u)⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 = turn (-root u) :=
  star_turn (star_root u)

/-- The inverse of a unitary operator undoes it. -/
theorem inv_apply_apply (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (ψ : QubitSpace ι) :
    (W⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 (W.1 ψ) = ψ :=
  congrArg (fun T : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) => T.1 ψ) (inv_mul_cancel W)

/-- The controlled negation adds the bit at `e` to that at `f`. -/
theorem controlledNot_single {e f : ι} (hef : e ≠ f) (y : ι → ZMod 2) :
    (controlledNot e f : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single y 1) =
      EuclideanSpace.single (y + Pi.single f (y e)) 1 := by
  refine Eq.trans (congrArg ((quarterTurn (0 : (ι → ZMod 2) × (ι → ZMod 2)))⁻¹ :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 ?_) (inv_apply_apply (quarterTurn 0) _)
  refine Eq.trans ?_ (controlled_single hef y)
  rw [← coe_inv_quarterTurn]
  rfl

/-- The quarter turn about the identity is a phase. -/
theorem coe_quarterTurn_zero :
    (quarterTurn (0 : (ι → ZMod 2) × (ι → ZMod 2)) : QubitSpace ι →L[ℂ] QubitSpace ι) =
      (((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) • 1 := by
  have h : pauliOf (0 : (ι → ZMod 2) × (ι → ZMod 2)) = 1 := by
    refine ext_single fun s => ?_
    rw [pauliOf, pauliString_single]
    simp
  have h1 : root (0 : (ι → ZMod 2) × (ι → ZMod 2)) = Complex.I • 1 := by
    rw [root, h, if_pos (by simp)]
  exact (congrArg turn h1).trans (turn_smul_one _)

/-- The group generated by the gates contains every quarter turn. -/
theorem quarterTurn_mem_closure (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    quarterTurn u ∈ Subgroup.closure (cliffordGates ι) := by
  have hZ : ∀ e, quarterTurn (atQubit e (0, 1)) ∈ Subgroup.closure (cliffordGates ι) := fun e =>
    Subgroup.subset_closure (Or.inr (Or.inl ⟨e, coe_quarterTurn_sign e⟩))
  have hH : ∀ e, hadamardGate e ∈ Subgroup.closure (cliffordGates ι) := fun e =>
    Subgroup.subset_closure (Or.inl ⟨e, coe_hadamardGate e⟩)
  have hX : ∀ e, quarterTurn (atQubit e (1, 0)) ∈ Subgroup.closure (cliffordGates ι) := fun e => by
    rw [eq_mul_inv_of_mul_eq (hadamardGate_mul_quarterTurn e).symm]
    exact mul_mem (mul_mem (hH e) (hZ e)) (inv_mem (hH e))
  have h0 : quarterTurn (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ Subgroup.closure (cliffordGates ι) := by
    refine Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
      ⟨((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I), ?_⟩)))
    exact coe_quarterTurn_zero
  have hadd : ∀ u, quarterTurn u ∈ Subgroup.closure (cliffordGates ι) → ∀ v,
      quarterTurn v ∈ Subgroup.closure (cliffordGates ι) → symp u v = 1 →
        quarterTurn (u + v) ∈ Subgroup.closure (cliffordGates ι) := fun u hu v hv h =>
    quarterTurn_add_mem hu hv h
  refine mem_of_add_mem (R := {u | quarterTurn u ∈ Subgroup.closure (cliffordGates ι)}) h0 hX hZ
    (fun e f hef => ?_) hadd u
  have hC : controlledNot e f ∈ Subgroup.closure (cliffordGates ι) :=
    Subgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨e, f, hef, controlledNot_single hef⟩)))
  have h1 := (Subgroup.mul_mem_cancel_left _ (inv_mem h0)).mp hC
  have h2 := (Subgroup.mul_mem_cancel_left _ (mul_mem (hZ e) (hX f))).mp h1
  exact inv_mem_iff.mp h2

/-- A group that contains the phases and the quarter turns contains the Pauli strings. -/
theorem pauliGate_mem {G : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    (hphase : ∀ W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∃ c : ℂ, (W : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1) → W ∈ G)
    (hturn : ∀ u, quarterTurn u ∈ G) (u : (ι → ZMod 2) × (ι → ZMod 2)) : pauliGate u ∈ G := by
  have hq : quarterTurn u * quarterTurn u ∈ G := G.mul_mem (hturn u) (hturn u)
  refine (G.mul_mem_cancel_right (G.inv_mem hq)).mp (hphase _ ?_)
  refine exists_coe_mul_inv_eq_smul_one (A := QubitSpace ι →L[ℂ] QubitSpace ι)
    (d := (if u.2 ⬝ᵥ u.1 = 0 then Complex.I else 1)⁻¹) ?_
  exact (pauliOf_eq_smul_root u).trans (congrArg _ (turn_mul_turn (root_mul_self u)).symm)

/-- The gates lie in the group generated by the phases and the quarter turns. -/
theorem mem_of_mem_cliffordGates {G : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    (hphase : ∀ W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∃ c : ℂ, (W : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1) → W ∈ G)
    (hturn : ∀ u, quarterTurn u ∈ G) {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : W ∈ cliffordGates ι) : W ∈ G := by
  rcases hW with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, f, hef, h⟩ | h
  · rw [Subtype.ext (h.trans (coe_hadamardGate e).symm)]
    exact mul_mem (pauliGate_mem hphase hturn _) (hturn _)
  · rw [Subtype.ext (h.trans (coe_quarterTurn_sign e).symm)]
    exact hturn _
  · rw [show W = controlledNot e f from Subtype.ext (ext_single fun y =>
      (h y).trans (controlledNot_single hef y).symm)]
    exact mul_mem (inv_mem (hturn _)) (mul_mem (mul_mem (hturn _) (hturn _)) (inv_mem (hturn _)))
  · exact hphase W h

/-- A unitary operator that carries Pauli strings to multiples of Pauli strings keeps, by
conjugation, the Pauli operators up to phases. -/
theorem conj_mem_of_carries {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ u, ∃ v, Carries W u v) {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hQ : Q ∈ phasePauliGroup ι) : W * Q * W⁻¹ ∈ phasePauliGroup ι := by
  obtain ⟨z, P, ⟨a, x, y, hP⟩, hQ⟩ := hQ
  obtain ⟨v, c, hc⟩ := hW (x, y)
  refine ⟨z * Complex.I ^ a * c, pauliGate v, ⟨0, v.1, v.2, by rw [pow_zero, one_smul]; rfl⟩, ?_⟩
  exact coe_conj_eq (hQ.trans (congrArg (z • ·) hP)) hc

/-- A unitary operator that carries Pauli strings to multiples of Pauli strings is Clifford. -/
theorem mem_cliffordGroup_of_carries {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ u, ∃ v, Carries W u v) : W ∈ cliffordGroup ι :=
  mem_normalizer_pauliGroup fun _ hQ => conj_mem_of_carries hW hQ

/-- Every unitary operator of the Clifford group carries Pauli strings to multiples of Pauli
strings. -/
theorem exists_carries {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ Q ∈ phasedPauli ι, W * Q * W⁻¹ ∈ phasedPauli ι) (u : (ι → ZMod 2) × (ι → ZMod 2)) :
    ∃ v, Carries W u v := by
  obtain ⟨z, P, ⟨a, x, y, hP⟩, h⟩ := hW (pauliGate u) ⟨1, pauliGate u,
    ⟨0, u.1, u.2, by rw [pow_zero, one_smul]; rfl⟩, by rw [one_smul]⟩
  exact ⟨(x, y), z * Complex.I ^ a, mul_eq_of_conj (h.trans (congrArg (z • ·) hP))⟩

/-- Conjugation by a Clifford operator keeps the Pauli operators up to phases. -/
theorem conj_mem_phasedPauli {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : W ∈ cliffordGroup ι) {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hQ : Q ∈ phasedPauli ι) : W * Q * W⁻¹ ∈ phasedPauli ι := by
  obtain ⟨z, P, hP, h⟩ := hQ
  exact ⟨z, W * P * W⁻¹, (Subgroup.mem_normalizer_iff.mp hW P).mp hP, coe_conj_smul h⟩

/-- The Clifford group is generated by the gates. -/
theorem closure_cliffordGates : Subgroup.closure (cliffordGates ι) = cliffordGroup ι := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun W hW => ?_) fun W hW => ?_
  · refine mem_of_mem_cliffordGates (fun V hV => ?_) (fun u => ?_) hW
    · obtain ⟨c, hc⟩ := hV
      refine mem_cliffordGroup_of_carries fun u => ⟨u, 1, ?_⟩
      rw [hc, one_smul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · exact mem_cliffordGroup_of_carries fun v => ⟨_, carries_quarterTurn u v⟩
  · refine mem_of_forall_carries (fun V hV => Subgroup.subset_closure (Or.inr (Or.inr (Or.inr hV))))
      quarterTurn_mem_closure (exists_carries fun Q hQ => conj_mem_phasedPauli hW hQ)

/-- The second level of the Clifford hierarchy is the group generated by the gates. -/
theorem cliffordHierarchy_two : cliffordHierarchy ι 2 = Subgroup.closure (cliffordGates ι) := by
  ext W
  refine ⟨fun hW => mem_of_forall_carries
    (fun V hV => Subgroup.subset_closure (Or.inr (Or.inr (Or.inr hV)))) quarterTurn_mem_closure
    (exists_carries hW), fun hW Q hQ => conj_mem_phasedPauli ?_ hQ⟩
  rwa [← closure_cliffordGates]

end Checks.Clifford
