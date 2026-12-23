import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.BraidingInverse

/-!
# The inverse braiding operator and the R-matrix of Murakami

The R-matrix by which Murakami's introduction to the volume conjecture defines the coloured
Jones polynomial, formula (2.2), has the entries

`R^{ij}_{kl} = ∑_m δ_{l,i+m} δ_{k,j-m} {l}! {N-1-k}! / ({i}! {m}! {N-1-j}!) ·
  q^{(i-(N-1)/2)(j-(N-1)/2) - m(i-j)/2 - m(m+1)/4}`,

with `{m} = q^{m/2} - q^{-m/2}`.  With `q^{1/4} = T` this is the inverse braiding operator
`B₋(N, N)` of the state sum of Garoufalidis and Lê, `ColoredJones.rMinus N`, written in the
basis in which `e_x` is replaced by its multiple by `{x}! {N-1-x}! T^{-x²}`.

## Main results

* `ColoredJones.murakamiGauge_mul_rMinus`: the entries of `B₋(N, N)` in the new basis are those
  of formula (2.2), in the form without division.
* `ColoredJones.rMinus_eq_zero_of_forall_not`: the entries that formula (2.2) does not list
  vanish.
* `ColoredJones.murakamiGauge_ne_zero`: the factors of the change of basis do not vanish.
-/

open LaurentPolynomial QuantumGroup

namespace ColoredJones

/-- The product `{x}! = {x} {x - 1} ⋯ {1}` is `(v - v⁻¹) ^ x [x]!`. -/
theorem braceFactorial_self (x : ℕ) :
    braceFactorial (x : ℤ) x = (T 2 - T (-2)) ^ x * qFactorial v x := by
  rw [braceFactorial_natCast, qBinomial_self, mul_one]

/-- The element `{n} = vⁿ - v⁻ⁿ` of `ℤ[T;T⁻¹]` is not zero for `n ≠ 0`. -/
theorem brace_ne_zero {n : ℤ} (hn : n ≠ 0) : brace n ≠ 0 := by
  intro h
  have h2 : (T (2 * n) : LaurentPolynomial ℤ) = T (-(2 * n)) := sub_eq_zero.mp h
  have h3 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (2 * n)) h2
  simp only [T_apply, if_true] at h3
  rw [if_neg (by omega)] at h3
  exact one_ne_zero h3

/-- The product `{x}!` is not zero in `ℤ[T;T⁻¹]`. -/
theorem braceFactorial_self_ne_zero (x : ℕ) : braceFactorial (x : ℤ) x ≠ 0 := by
  unfold braceFactorial
  refine Finset.prod_ne_zero_iff.mpr fun i hi => brace_ne_zero ?_
  have := Finset.mem_range.mp hi
  omega

/-- The factor `{x}! {N - 1 - x}! T^{-x²}` by which the basis vector `e_x` of the
`N`-dimensional space is multiplied in the change of basis that carries the inverse braiding
operator `B₋(N, N)` to the R-matrix of Murakami. -/
noncomputable def murakamiGauge (N x : ℕ) : LaurentPolynomial ℤ :=
  braceFactorial (x : ℤ) x * braceFactorial ((N - 1 - x : ℕ) : ℤ) (N - 1 - x) *
    T (-((x : ℤ) ^ 2))

/-- The factors of the change of basis `murakamiGauge` do not vanish. -/
theorem murakamiGauge_ne_zero (N x : ℕ) : murakamiGauge N x ≠ 0 := by
  unfold murakamiGauge
  refine mul_ne_zero (mul_ne_zero (braceFactorial_self_ne_zero x)
    (braceFactorial_self_ne_zero (N - 1 - x))) fun h => ?_
  have h2 := congrArg (fun p : LaurentPolynomial ℤ => p * T ((x : ℤ) ^ 2)) h
  simp only [← T_add, zero_mul, neg_add_cancel, T_zero] at h2
  exact one_ne_zero h2

/-- The building block `f₋(N, N; a, c + m, m)` of the inverse braiding operator, multiplied by
the factors of the change of basis `murakamiGauge`, is the entry of the R-matrix of Murakami
with the upper indices `c`, `a + m` and the lower indices `a`, `c + m`, in the form without
division. -/
theorem murakamiGauge_mul_fMinus (N a c m : ℕ) (ha : a + m < N) (hc : c + m < N) :
    braceFactorial (c : ℤ) c * braceFactorial (m : ℤ) m *
        braceFactorial ((N - 1 - (a + m) : ℕ) : ℤ) (N - 1 - (a + m)) *
        (murakamiGauge N a * murakamiGauge N (c + m) * fMinus N N a (c + m) m) =
      murakamiGauge N c * murakamiGauge N (a + m) *
        (braceFactorial ((c + m : ℕ) : ℤ) (c + m) *
          braceFactorial ((N - 1 - a : ℕ) : ℤ) (N - 1 - a) *
          T ((2 * (c : ℤ) - ((N : ℤ) - 1)) * (2 * ((a + m : ℕ) : ℤ) - ((N : ℤ) - 1)) -
            2 * (m : ℤ) * ((c : ℤ) - ((a + m : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))) := by
  have h1 := qBinomial_mul_qFactorial v (show m ≤ a + m by omega)
  have h2 := qBinomial_mul_qFactorial v (show m ≤ N - 1 - c by omega)
  rw [show a + m - m = a by omega] at h1
  rw [show N - 1 - c - m = N - 1 - (c + m) by omega] at h2
  have e1 : ((N : ℤ) - 1 + m - ((c + m : ℕ) : ℤ)) = ((N - 1 - c : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show c ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
    ring
  have hT : (T (-((a : ℤ) ^ 2)) * T (-(((c + m : ℕ) : ℤ) ^ 2)) *
        T (((N : ℤ) - 1 - 2 * a - 2 * m) * ((N : ℤ) - 1 - 2 * ((c + m : ℕ) : ℤ) + 2 * m) +
          m * ((m : ℤ) - 1)) : LaurentPolynomial ℤ) =
      T (-((c : ℤ) ^ 2)) * T (-(((a + m : ℕ) : ℤ) ^ 2)) *
        T ((2 * (c : ℤ) - ((N : ℤ) - 1)) * (2 * ((a + m : ℕ) : ℤ) - ((N : ℤ) - 1)) -
          2 * (m : ℤ) * ((c : ℤ) - ((a + m : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1)) := by
    rw [← T_add, ← T_add, ← T_add, ← T_add]
    congr 1
    push_cast
    ring
  have hu1 : (T 2 - T (-2) : LaurentPolynomial ℤ) ^ (N - 1 - c) =
      (T 2 - T (-2)) ^ (N - 1 - (c + m)) * (T 2 - T (-2)) ^ m := by
    rw [← pow_add]
    congr 1
    omega
  unfold fMinus murakamiGauge
  rw [e1, braceFactorial_natCast (N - 1 - c) m]
  simp only [braceFactorial_self]
  rw [← h1, ← h2, hu1, pow_add (T 2 - T (-2)) a m, pow_add (T 2 - T (-2)) c m]
  linear_combination
    ((T 2 - T (-2)) ^ c * qFactorial v c * ((T 2 - T (-2)) ^ m * qFactorial v m) *
      ((T 2 - T (-2)) ^ (N - 1 - (a + m)) * qFactorial v (N - 1 - (a + m))) *
      ((T 2 - T (-2)) ^ a * qFactorial v a) *
      ((T 2 - T (-2)) ^ (N - 1 - a) * qFactorial v (N - 1 - a)) *
      ((T 2 - T (-2)) ^ c * (T 2 - T (-2)) ^ m * qFactorial v (c + m)) *
      ((T 2 - T (-2)) ^ (N - 1 - (c + m)) * qFactorial v (N - 1 - (c + m))) *
      qBinomial v (a + m) m *
      ((T 2 - T (-2)) ^ m * (qFactorial v m * qBinomial v (N - 1 - c) m))) * hT

/-- **The inverse braiding operator is the R-matrix of Murakami in another basis.**  For
`l = i + m` and `j = k + m` the coefficient of `e_i ⊗ e_j` in the image of `e_k ⊗ e_l` under
`B₋(N, N)`, multiplied by the factors `g_k g_l / (g_i g_j)` of the change of basis
`g_x = {x}! {N - 1 - x}! T^{-x²}`, is
`{l}! {N - 1 - k}! / ({i}! {m}! {N - 1 - j}!) ·
  T^{(2 i - (N - 1)) (2 j - (N - 1)) - 2 m (i - j) - m (m + 1)}`,
here in the form without division. -/
theorem murakamiGauge_mul_rMinus (N : ℕ) (i j k l : Fin N) (m : ℕ) (hl : (l : ℕ) = i + m)
    (hj : (j : ℕ) = k + m) :
    braceFactorial ((i : ℕ) : ℤ) i * braceFactorial (m : ℤ) m *
        braceFactorial ((N - 1 - j : ℕ) : ℤ) (N - 1 - j) *
        (murakamiGauge N k * murakamiGauge N l * rMinus N (i, j) (k, l)) =
      murakamiGauge N i * murakamiGauge N j *
        (braceFactorial ((l : ℕ) : ℤ) l * braceFactorial ((N - 1 - k : ℕ) : ℤ) (N - 1 - k) *
          T ((2 * ((i : ℕ) : ℤ) - ((N : ℤ) - 1)) * (2 * ((j : ℕ) : ℤ) - ((N : ℤ) - 1)) -
            2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))) := by
  have h := murakamiGauge_mul_fMinus N k i m (by omega) (by omega)
  have hr : rMinus N (i, j) (k, l) = fMinus N N k (i + m) m := by
    change bMinus N N k l i j = _
    rw [bMinus, if_pos ⟨by omega, by omega⟩, hl, Nat.add_sub_cancel_left]
  rw [hr, hl, hj]
  exact h

/-- The entries of the inverse braiding operator that the formula of Murakami does not list
vanish: the coefficient of `e_i ⊗ e_j` in the image of `e_k ⊗ e_l` under `B₋(N, N)` is zero
unless `l = i + m` and `j = k + m` for some `m ≥ 0`. -/
theorem rMinus_eq_zero_of_forall_not (N : ℕ) (i j k l : Fin N)
    (h : ∀ m : ℕ, ¬((l : ℕ) = i + m ∧ (j : ℕ) = k + m)) : rMinus N (i, j) (k, l) = 0 := by
  change bMinus N N k l i j = 0
  rw [bMinus, if_neg]
  rintro ⟨h1, h2⟩
  exact h ((l : ℕ) - i) ⟨by omega, by omega⟩

end ColoredJones
