import Canon.Lemmas.GaussSum.TorusSum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.LaurentPolynomial.Derivative
import Canon.Lemmas.ColoredJones.StateSum
import Canon.ColoredJones.Braid

/-!
# The coloured Jones polynomial of a torus knot at a root of unity

The Rosso–Jones formula gives the `N`-coloured Jones polynomial `J` of the torus knot `T(p, q)`
only after multiplication by the quantum integer `[N]`, which vanishes at the root of unity
`T = exp (2π i / (4 N))`. The value of `J` there is found by l'Hôpital's rule: the formula is
multiplied by `v - v⁻¹`, so that both sides become sums of monomials, and differentiated. The
numerator vanishes at the root of unity, which is the identity `GaussSum.torusZero p q N = 0`,
and its derivative is, up to a factor of modulus `1`, the sum `GaussSum.torusSum p q N` of
Gaussian phases weighted by squares.

## Main results

* `ColoredJones.eval₂_eq_of_torus_formula`: the value at `T = exp (2π i / (4 N))` itself;
* `ColoredJones.norm_eval₂_eq_of_torus_formula`: a Laurent polynomial `J` that satisfies the
  Rosso–Jones formula has modulus `‖torusSum p q N‖ / (4 p q N)` at `T = exp (2π i / (4 N))`,
  and `torusZero p q N = 0`.
-/

open Finset Complex LaurentPolynomial

noncomputable section

namespace ColoredJones

/-- The exponent of the monomial with sign `+` in the `i`-th term of the Rosso–Jones formula
multiplied by `v - v⁻¹`. -/
private def torusExpPlus (p q N i : ℕ) : ℤ :=
  (p : ℤ) * q * ((N : ℤ) ^ 2 - 1) + -(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
    2 * (2 * (i : ℤ) - ((N : ℤ) - 1)))) + 2 * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)

/-- The exponent of the monomial with sign `-` in the `i`-th term of the Rosso–Jones formula
multiplied by `v - v⁻¹`. -/
private def torusExpMinus (p q N i : ℕ) : ℤ :=
  (p : ℤ) * q * ((N : ℤ) ^ 2 - 1) + -(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
    2 * (2 * (i : ℤ) - ((N : ℤ) - 1)))) + -(2 * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1))

/-- The constant `p² q² (N² - 1) + p² + q²` that completes the squares in the exponents. -/
private def torusConst (p q N : ℕ) : ℤ :=
  (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * ((N : ℤ) ^ 2 - 1) + (p : ℤ) ^ 2 + (q : ℤ) ^ 2

/-- The product of `p q` and the exponent `torusExpPlus` is the constant `torusConst` minus the
square of the integer `n₊`. -/
private theorem mul_torusExpPlus (p q N i : ℕ) :
    (p : ℤ) * q * torusExpPlus p q N i = torusConst p q N - GaussSum.torusNPlus p q N i ^ 2 := by
  unfold torusExpPlus torusConst GaussSum.torusNPlus
  ring

/-- The product of `p q` and the exponent `torusExpMinus` is the constant `torusConst` minus the
square of the integer `n₋`. -/
private theorem mul_torusExpMinus (p q N i : ℕ) :
    (p : ℤ) * q * torusExpMinus p q N i =
      torusConst p q N - GaussSum.torusNMinus p q N i ^ 2 := by
  unfold torusExpMinus torusConst GaussSum.torusNMinus
  ring

/-- The element `v - v⁻¹` times a quantum integer is a difference of two monomials. -/
private theorem sub_mul_qInt (n : ℤ) :
    (T 2 - T (-2)) * QuantumGroup.qInt v n = T (2 * n) - T (-(2 * n)) := by
  have h := QuantumGroup.sub_inv_mul_qInt v n
  rw [val_v_zpow, val_v_zpow, mul_neg] at h
  exact h

/-- The Rosso–Jones formula multiplied by `v - v⁻¹`: both sides are sums of monomials. -/
private theorem sub_mul_eq_sum_of_torus_formula {p q N : ℕ} {J : LaurentPolynomial ℤ}
    (hJ : QuantumGroup.qInt v N * J = T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
      ∑ i ∈ Finset.range N,
        T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
            2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
          QuantumGroup.qInt v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)) :
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * J =
      ∑ i ∈ Finset.range N, (T (torusExpPlus p q N i) - T (torusExpMinus p q N i)) := by
  have hmono : ∀ c a b : ℤ, (T c : LaurentPolynomial ℤ) * (T a * (T b - T (-b))) =
      T (c + a + b) - T (c + a + -b) := fun c a b => by
    simp only [T_add]
    ring
  rw [← sub_mul_qInt, mul_assoc, hJ, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (T 2 - T (-2)), sub_mul_qInt, hmono, torusExpPlus, torusExpMinus]

/-- The value of a monomial at `T = exp w`. -/
private theorem eval₂_T_exp (w : ℂ) (n : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp w) (Complex.exp_ne_zero _)) (T n) = Complex.exp (n * w) := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, Complex.exp_int_mul]

/-- **The value at the root of unity by l'Hôpital's rule.** Let the Laurent polynomial `J`
satisfy the Rosso–Jones formula of the torus knot `T(p, q)` for the colour `N`:
`[N] J = T^{p q (N² - 1)} ∑_j T^{-q (p j² + 2 j)} [p j + 1]`, the sum over
`j = -(N - 1), -(N - 3), …, N - 1`, with `v = T²`. Then the sum of Gaussian phases
`GaussSum.torusZero p q N` vanishes, and the value of `J` at `T = exp (2π i / (4 N))` is
`exp (π i C / (2 p q N)) torusSum p q N / (4 p q N)` with `C = p² q² (N² - 1) + p² + q²`. -/
theorem eval₂_eq_of_torus_formula {p q N : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N)
    {J : LaurentPolynomial ℤ}
    (hJ : QuantumGroup.qInt v N * J = T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
      ∑ i ∈ Finset.range N,
        T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
            2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
          QuantumGroup.qInt v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)) :
    GaussSum.torusZero p q N = 0 ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _)) J =
        Complex.exp (Real.pi * Complex.I *
            ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 * ((N : ℂ) ^ 2 - 1) + (p : ℂ) ^ 2 + (q : ℂ) ^ 2) /
            (2 * p * q * N)) *
          GaussSum.torusSum p q N / (4 * p * q * N) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the point `T = exp w`, and `κ = π i / (2 p q N)`
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 2 * Real.pi * Complex.I / N / 4 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = w / (p * q) := ⟨_, rfl⟩
  have hwκ : w = p * q * κ := by
    rw [hκ]
    field_simp
  rw [← hw]
  obtain ⟨φ, hφ⟩ : ∃ φ : LaurentPolynomial ℤ →+* ℂ, φ = LaurentPolynomial.eval₂
      (Int.castRingHom ℂ) (Units.mk0 (Complex.exp w) (Complex.exp_ne_zero _)) := ⟨_, rfl⟩
  rw [← hφ]
  have hT : ∀ n : ℤ, φ (T n) = Complex.exp (n * w) := fun n => by rw [hφ, eval₂_T_exp]
  -- the phases
  have hchirp : ∀ n : ℤ, GaussSum.chirp (2 * p * q * N) n = Complex.exp (-((n : ℂ) ^ 2 * κ)) := by
    intro n
    rw [GaussSum.chirp, hκ, hw]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp ((torusConst p q N : ℂ) * κ) := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := by
    rw [hE]
    exact Complex.exp_ne_zero _
  have hcA : ∀ i, (p : ℂ) * q * (torusExpPlus p q N i : ℂ) =
      (torusConst p q N : ℂ) - ((GaussSum.torusNPlus p q N i : ℤ) : ℂ) ^ 2 := fun i => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (mul_torusExpPlus p q N i)
  have hcB : ∀ i, (p : ℂ) * q * (torusExpMinus p q N i : ℂ) =
      (torusConst p q N : ℂ) - ((GaussSum.torusNMinus p q N i : ℤ) : ℂ) ^ 2 := fun i => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (mul_torusExpMinus p q N i)
  have hA : ∀ i, φ (T (torusExpPlus p q N i)) =
      E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNPlus p q N i) := by
    intro i
    rw [hT, hchirp, hE, ← Complex.exp_add]
    congr 1
    rw [hwκ]
    linear_combination κ * hcA i
  have hB : ∀ i, φ (T (torusExpMinus p q N i)) =
      E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNMinus p q N i) := by
    intro i
    rw [hT, hchirp, hE, ← Complex.exp_add]
    congr 1
    rw [hwκ]
    linear_combination κ * hcB i
  -- the factor `v^N - v^(-N)` vanishes at the point
  have h2N : ((2 * (N : ℤ) : ℤ) : ℂ) * w = Real.pi * Complex.I := by
    rw [hw]
    push_cast
    field_simp
    ring
  have hF1 : φ (T (2 * (N : ℤ))) = -1 := by
    rw [hT, h2N, Complex.exp_pi_mul_I]
  have hF2 : φ (T (-(2 * (N : ℤ)))) = -1 := by
    rw [hT, Int.cast_neg, neg_mul, h2N, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hstar := sub_mul_eq_sum_of_torus_formula hJ
  -- the numerator vanishes
  have hzero : GaussSum.torusZero p q N = 0 := by
    have h := congrArg φ hstar
    rw [map_mul, map_sub, hF1, hF2, sub_self, zero_mul, map_sum] at h
    have h' : E * GaussSum.torusZero p q N = 0 := by
      rw [GaussSum.torusZero, Finset.mul_sum, h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub, hA, hB, mul_sub]
    exact (mul_eq_zero.1 h').resolve_left hE0
  refine ⟨hzero, ?_⟩
  -- the derivative
  have hT1 : ∀ n : ℤ, φ (T (n - 1)) = φ (T n) * Complex.exp (-w) := by
    intro n
    rw [hT, hT, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hD := congrArg (fun f => φ (LaurentPolynomial.derivative f)) hstar
  simp only [derivative_mul, map_sub, map_add, map_mul, map_sum, derivative_TB, zsmul_eq_mul,
    map_intCast, hT1, hF1, hF2, hA, hB] at hD
  push_cast at hD
  have hsum : (p : ℂ) * q * ∑ i ∈ Finset.range N,
      ((torusExpPlus p q N i : ℂ) *
          (E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNPlus p q N i) * Complex.exp (-w)) -
        (torusExpMinus p q N i : ℂ) *
          (E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNMinus p q N i) *
            Complex.exp (-w))) =
      E * Complex.exp (-w) *
        ((torusConst p q N : ℂ) * GaussSum.torusZero p q N - GaussSum.torusSum p q N) := by
    rw [GaussSum.torusZero, GaussSum.torusSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination
      (E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNPlus p q N i) * Complex.exp (-w)) *
          hcA i -
        (E * GaussSum.chirp (2 * p * q * N) (GaussSum.torusNMinus p q N i) * Complex.exp (-w)) *
          hcB i
  have key : (4 * p * q * N : ℂ) * φ J = E * GaussSum.torusSum p q N := by
    have h0 : Complex.exp (-w) * ((4 * p * q * N : ℂ) * φ J - E * GaussSum.torusSum p q N) = 0 := by
      linear_combination (-((p : ℂ) * q)) * hD - hsum -
        E * Complex.exp (-w) * (torusConst p q N : ℂ) * hzero
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _))
  have h4 : (4 * p * q * N : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0) hq0) hN0
  have hE' : E = Complex.exp (Real.pi * Complex.I *
      ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 * ((N : ℂ) ^ 2 - 1) + (p : ℂ) ^ 2 + (q : ℂ) ^ 2) /
      (2 * p * q * N)) := by
    rw [hE, hκ, hw, torusConst]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hE', ← key, mul_div_cancel_left₀ _ h4]

/-- A Laurent polynomial that satisfies the Rosso–Jones formula has the modulus
`‖torusSum p q N‖ / (4 p q N)` at `T = exp (2π i / (4 N))`. -/
theorem norm_eval₂_eq_of_torus_formula {p q N : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N)
    {J : LaurentPolynomial ℤ}
    (hJ : QuantumGroup.qInt v N * J = T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
      ∑ i ∈ Finset.range N,
        T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
            2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
          QuantumGroup.qInt v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)) :
    GaussSum.torusZero p q N = 0 ∧
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _)) J‖ =
        ‖GaussSum.torusSum p q N‖ / (4 * p * q * N) := by
  obtain ⟨hzero, hval⟩ := eval₂_eq_of_torus_formula hp hq hN hJ
  refine ⟨hzero, ?_⟩
  have h : Real.pi * Complex.I *
      ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 * ((N : ℂ) ^ 2 - 1) + (p : ℂ) ^ 2 + (q : ℂ) ^ 2) /
      (2 * p * q * N) = ((Real.pi *
        ((p : ℝ) ^ 2 * (q : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) + (p : ℝ) ^ 2 + (q : ℝ) ^ 2) /
          (2 * p * q * N) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hval, norm_div, norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul]
  congr 1
  simp

end ColoredJones
