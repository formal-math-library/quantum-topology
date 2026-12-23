/-
Tests for Kashaev's R-matrix.
-/
import Canon.Kashaev.RMatrix
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Kashaev.Fourier
import Canon.Lemmas.Kashaev.Three
import Canon.Lemmas.Kashaev.Two
import Canon.Lemmas.YangBaxter.SiteTensor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-!
# Tests for `Kashaev.rMatrix`

* the matrix and its inverse for `N = 2`, where `q = -1` and all entries are `0`, `1`, `-1`, and
  the Yang–Baxter equation there;
* `N = 1`, and two entries for `N = 3` that tell `(q)_n` from `(q⁻¹)_n`;
* the whole matrix for `N = 3`, with entries in `ℤ[ω]`: its inverse and the Yang–Baxter equation;
* the products `(q)_n` and `(q⁻¹)_n` in terms of `s^k - s^{-k}`, and `(q)_{N-1} = N`;
* for every `N`: the four ranges of indices outside which the matrix vanishes, invariance under
  the cyclic shift of all four indices (`R_K` commutes with `μ_K ⊗ μ_K`), and the partial trace
  identity `∑_j (R_K)^{ij}_{k,j+1} = δ_{ik}`;
* for every `N ≥ 1`: the entries solve Kashaev's two `q`-difference equations, with the
  normalisation `(R_K)^{cd}_{c,c+1} = q^{d-c}` (this uses `(q)_v (q⁻¹)_{N-1-v} = N`), first for
  integer indices and then on the matrix itself with cyclic indices;
* for every `N ≥ 2`: the entries in the four ranges as quotients of quantum factorials
  (Proposition 4.1 of Murakami and Murakami), with the sign of the constant settled on `N = 2`;
* for every `N ≥ 1`, the results of Murakami and Murakami: `R_K` is conjugate to the R-matrix of
  the coloured Jones polynomial of colour `N` at `q = exp (2πi/N)` up to the scalar
  `s^{-(N+1)(N-3)/2}` (Proposition 4.2), it is invertible, the operators of braid words are
  conjugate (Lemma 4.8) and depend only on the braid, and `R_K` satisfies the Yang–Baxter
  equation (Proposition 4.4); the two conjugacy statements are given once with the explicit
  conjugating matrices and once with bare invertible matrices.
-/

namespace Kashaev

open Complex

/-- For `N = 2` the number `s` is the imaginary unit. -/
theorem s_two_eq_I : s 2 = I := by
  rw [s, Nat.cast_ofNat, exp_pi_mul_I_div_two]

/-- The square of `s` is `q = exp (2πi / N)`. -/
theorem s_sq_eq_exp (N : ℕ) : s N ^ 2 = exp (2 * Real.pi * I / N) := by
  rw [s, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The number `q = s²` has exact order `N`. -/
theorem isPrimitiveRoot_s_sq {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (s N ^ 2) N := by
  rw [s_sq_eq_exp]
  exact Complex.isPrimitiveRoot_exp N hN

/-- Kashaev's R-matrix for `N = 2`: the entry `(R_K)^{cd}_{ab}` is the entry `a b c d` of the
table.  In words, `R_K` sends `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` to `-e₀ ⊗ e₀`,
`e₀ ⊗ e₀ - e₀ ⊗ e₁ - e₁ ⊗ e₁`, `-e₀ ⊗ e₀ - e₁ ⊗ e₀ + e₁ ⊗ e₁` and `-e₁ ⊗ e₁`. -/
theorem rMatrix_two_apply (a b c d : Fin 2) :
    rMatrix 2 (c, d) (a, b) =
      ![![![![-1, 0], ![0, 0]], ![![1, -1], ![0, -1]]],
        ![![![-1, 0], ![-1, 1]], ![![0, 0], ![0, -1]]]] a b c d := by
  have h : s 2 ^ 2 = -1 := by rw [s_two_eq_I, I_sq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rMatrix, rEntry, res, pochhammer, h] <;> norm_num

/-- Kashaev's R-matrix for `N = 2` has integer entries. -/
theorem rMatrix_two_eq_map : rMatrix 2 = rTwo.map (Int.castRingHom ℂ) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  rw [rMatrix_two_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [rTwo]

/-- The Yang–Baxter equation `(R ⊗ 1)(1 ⊗ R)(R ⊗ 1) = (1 ⊗ R)(R ⊗ 1)(1 ⊗ R)` for Kashaev's
R-matrix with `N = 2`, entry by entry: both sides are evaluated on `e_a ⊗ e_b ⊗ e_c` and the
coefficient of `e_d ⊗ e_e ⊗ e_f` is taken. -/
theorem rMatrix_two_yangBaxter (a b c d e f : Fin 2) :
    ∑ x, ∑ y, ∑ z, rMatrix 2 (d, e) (x, z) * rMatrix 2 (z, f) (y, c) * rMatrix 2 (x, y) (a, b) =
      ∑ x, ∑ y, ∑ z,
        rMatrix 2 (e, f) (x, z) * rMatrix 2 (d, x) (a, y) * rMatrix 2 (y, z) (b, c) := by
  have h := congrArg (Int.cast : ℤ → ℂ) (rTwo_yangBaxter a b c d e f)
  simp only [rMatrix_two_eq_map, Matrix.map_apply, Int.coe_castRingHom]
  exact_mod_cast h

/-- The inverse of Kashaev's R-matrix for `N = 2` has integer entries. -/
theorem rMatrix_two_inv_eq_map : (rMatrix 2)⁻¹ = rTwoInv.map (Int.castRingHom ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [rMatrix_two_eq_map, ← Matrix.map_mul, rTwo_mul_rTwoInv]
  simp

/-- The inverse of Kashaev's R-matrix for `N = 2`: it sends `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`,
`e₁ ⊗ e₁` to `-e₀ ⊗ e₀`, `-e₀ ⊗ e₀ - e₀ ⊗ e₁ + e₁ ⊗ e₁`, `e₀ ⊗ e₀ - e₁ ⊗ e₀ - e₁ ⊗ e₁` and
`-e₁ ⊗ e₁`. -/
theorem rMatrix_two_inv_apply (a b c d : Fin 2) :
    (rMatrix 2)⁻¹ (c, d) (a, b) =
      ![![![![-1, 0], ![0, 0]], ![![-1, -1], ![0, 1]]],
        ![![![1, 0], ![-1, -1]], ![![0, 0], ![0, -1]]]] a b c d := by
  rw [rMatrix_two_inv_eq_map]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [rTwoInv]

/-- Kashaev's R-matrix for `N = 2` is invertible. -/
theorem isUnit_det_rMatrix_two : IsUnit (rMatrix 2).det := by
  have h : rMatrix 2 * rTwoInv.map (Int.castRingHom ℂ) = 1 := by
    rw [rMatrix_two_eq_map, ← Matrix.map_mul, rTwo_mul_rTwoInv]
    simp
  exact (Matrix.isUnit_det_of_right_inverse h)

/-- For `N = 1` Kashaev's R-matrix is the identity of a one-dimensional space. -/
theorem rMatrix_one : rMatrix 1 = 1 := by
  have h : s 1 ^ 2 = 1 := by simpa using (isPrimitiveRoot_s_sq one_ne_zero).pow_eq_one
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a; fin_cases b; fin_cases c; fin_cases d
  simp [rMatrix, rEntry, res, pochhammer, h]

/-- For `N = 3` the number `q = s²` satisfies `q² + q + 1 = 0`. -/
theorem s_three_sq_add : (s 3 ^ 2) ^ 2 + s 3 ^ 2 + 1 = 0 := by
  have h := (isPrimitiveRoot_s_sq (N := 3) (by norm_num)).geom_sum_eq_zero (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  linear_combination h

/-- An entry of Kashaev's R-matrix for `N = 3` whose denominator is `(q⁻¹)_1 (q⁻¹)_1`:
`(R_K)^{22}_{01} = 3 / (1 - q⁻¹)² = -q`. -/
theorem rMatrix_three_apply_inv : rMatrix 3 (2, 2) (0, 1) = -(s 3 ^ 2) := by
  have h := s_three_sq_add
  have hq : s 3 ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
  simp [rMatrix, rEntry, res, pochhammer]
  generalize s 3 ^ 2 = q at *
  have hq1 : q - 1 ≠ 0 := by
    intro h1
    have h2 : q = 1 := by linear_combination h1
    rw [h2] at h
    norm_num at h
  have h3 : 1 - q⁻¹ ≠ 0 := by
    rw [show 1 - q⁻¹ = (q - 1) / q by field_simp]
    exact div_ne_zero hq1 hq
  rw [div_eq_iff (mul_ne_zero h3 h3)]
  field_simp
  linear_combination h

/-- An entry of Kashaev's R-matrix for `N = 3` whose denominator is `(q)_1 (q)_1`:
`(R_K)^{02}_{02} = 3 q³ / (1 - q)² = -q²`. -/
theorem rMatrix_three_apply : rMatrix 3 (0, 2) (0, 2) = -(s 3 ^ 2) ^ 2 := by
  have h := s_three_sq_add
  simp [rMatrix, rEntry, res, pochhammer]
  generalize s 3 ^ 2 = q at *
  have hq1 : 1 - q ≠ 0 := by
    intro h1
    have h2 : q = 1 := by linear_combination -h1
    rw [h2] at h
    norm_num at h
  rw [div_eq_iff (mul_ne_zero hq1 hq1)]
  linear_combination q ^ 2 * h

/-- Residues depend only on the class modulo `N`. -/
theorem res_congr {N : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD N]) : res N x = res N y := by
  unfold res
  rw [h]

/-- The residue of an integer between `-N` and `N`. -/
theorem coe_res {N : ℕ} {x : ℤ} (h1 : -(N : ℤ) ≤ x) (h2 : x < N) :
    (res N x : ℤ) = if 0 ≤ x then x else x + N := by
  split_ifs with h
  · unfold res
    rw [Int.emod_eq_of_lt h h2]
    omega
  · have h3 : res N x = res N (x + N) := res_congr (by simp [Int.ModEq])
    rw [h3]
    unfold res
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- For a root of unity `q` of exact order `N` the product `(q)_n` is not zero as long as
`n < N`. -/
theorem pochhammer_ne_zero {q : ℂ} {N n : ℕ} (hq : IsPrimitiveRoot q N) (hn : n < N) :
    pochhammer q n ≠ 0 := by
  unfold pochhammer
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have := hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) (by omega : i + 1 < N)
  exact sub_ne_zero.mpr (Ne.symm this)

/-- The value `(q)_{N-1} = N` at a root of unity `q` of exact order `N`. -/
theorem pochhammer_pred {q : ℂ} {N : ℕ} (hN : 0 < N) (hq : IsPrimitiveRoot q N) :
    pochhammer q (N - 1) = N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  unfold pochhammer
  rw [Nat.add_sub_cancel, hq.prod_one_sub_pow_eq_order]
  push_cast
  ring

/-- The identity `(q)_n = (-1)^n s^{1 + 2 + ⋯ + n} ∏_{k=1}^n (s^k - s^{-k})` for `q = s²`, with
any nonzero number in place of `s`. -/
theorem pochhammer_sq (x : ℂ) (hx : x ≠ 0) (n : ℕ) :
    pochhammer (x ^ 2) n = (-1) ^ n * x ^ (∑ k ∈ Finset.range n, (k + 1)) *
      ∏ k ∈ Finset.range n, (x ^ (k + 1) - (x ^ (k + 1))⁻¹) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    have h := pow_ne_zero (n + 1) hx
    have key : 1 - (x ^ 2) ^ (n + 1) = -(x ^ (n + 1)) * (x ^ (n + 1) - (x ^ (n + 1))⁻¹) := by
      rw [← pow_mul, mul_comm 2, pow_mul]
      field_simp
      ring
    unfold pochhammer at ih ⊢
    rw [Finset.prod_range_succ, ih, key, Finset.sum_range_succ, Finset.prod_range_succ, pow_add,
      pow_succ (-1 : ℂ)]
    ring

/-- The identity `(q⁻¹)_n = s^{-(1 + 2 + ⋯ + n)} ∏_{k=1}^n (s^k - s^{-k})` for `q = s²`, with
any nonzero number in place of `s`. -/
theorem pochhammer_sq_inv (x : ℂ) (hx : x ≠ 0) (n : ℕ) :
    pochhammer (x ^ 2)⁻¹ n = (x ^ (∑ k ∈ Finset.range n, (k + 1)))⁻¹ *
      ∏ k ∈ Finset.range n, (x ^ (k + 1) - (x ^ (k + 1))⁻¹) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    have h := pow_ne_zero (n + 1) hx
    have key : 1 - (x ^ 2)⁻¹ ^ (n + 1) = (x ^ (n + 1))⁻¹ * (x ^ (n + 1) - (x ^ (n + 1))⁻¹) := by
      rw [inv_pow, ← pow_mul, mul_comm 2, pow_mul]
      field_simp
    unfold pochhammer at ih ⊢
    rw [Finset.prod_range_succ, ih, key, Finset.sum_range_succ, Finset.prod_range_succ, pow_add,
      mul_inv]
    ring

/-- Kashaev's R-matrix vanishes exactly outside the four ranges of indices
`d ≥ b > a ≥ c`, `b > a ≥ c ≥ d`, `c ≥ d ≥ b > a` and `a ≥ c ≥ d ≥ b`. -/
theorem rMatrix_ne_zero_iff {N : ℕ} (a b c d : Fin N) :
    rMatrix N (c, d) (a, b) ≠ 0 ↔
      (b ≤ d ∧ a < b ∧ c ≤ a) ∨ (a < b ∧ c ≤ a ∧ d ≤ c) ∨ (d ≤ c ∧ b ≤ d ∧ a < b) ∨
        (c ≤ a ∧ d ≤ c ∧ b ≤ d) := by
  have hN : 0 < N := Fin.pos a
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  have h1 := coe_res (N := N) (x := (b : ℤ) - a - 1) (by omega) (by omega)
  have h2 := coe_res (N := N) (x := (c : ℤ) - d) (by omega) (by omega)
  have h3 := coe_res (N := N) (x := (a : ℤ) - c) (by omega) (by omega)
  have h4 := coe_res (N := N) (x := (d : ℤ) - b) (by omega) (by omega)
  have hq := isPrimitiveRoot_s_sq hN.ne'
  simp only [rMatrix, rEntry, Fin.le_def, Fin.lt_def]
  constructor
  · intro h
    split_ifs at h with hcond
    · split_ifs at h1 h2 h3 h4 <;> omega
    · exact absurd rfl h
  · intro h
    have hcond : res N ((b : ℤ) - a - 1) + res N ((c : ℤ) - d) < N ∧
        res N ((a : ℤ) - c) + res N ((d : ℤ) - b) < N := by
      split_ifs at h1 h2 h3 h4 <;> omega
    rw [if_pos hcond]
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hq0 : s N ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
    refine div_ne_zero (mul_ne_zero hN' (zpow_ne_zero _ hq0)) ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact pochhammer_ne_zero hq (by omega)
    · exact pochhammer_ne_zero hq.inv (by omega)
    · exact pochhammer_ne_zero hq (by omega)
    · exact pochhammer_ne_zero hq.inv (by omega)

/-- Powers of `q = s²` depend only on the class of the exponent modulo `N`. -/
theorem zpow_congr {N : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD N]) :
    (s N ^ 2) ^ x = (s N ^ 2) ^ y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : x = y := by simpa [Int.ModEq] using h
    rw [this]
  · obtain ⟨t, ht⟩ := h.symm.dvd
    have hx : x = y + N * t := by omega
    have hq : (s N ^ 2) ^ (N : ℤ) = 1 := by
      rw [zpow_natCast]
      exact (isPrimitiveRoot_s_sq hN.ne').pow_eq_one
    have hq0 : s N ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
    rw [hx, zpow_add₀ hq0, zpow_mul, hq, one_zpow, mul_one]

/-- The entries of Kashaev's R-matrix depend only on the classes of the four indices modulo
`N`. -/
theorem rEntry_congr {N : ℕ} {a b c d a' b' c' d' : ℤ} (ha : a ≡ a' [ZMOD N])
    (hb : b ≡ b' [ZMOD N]) (hc : c ≡ c' [ZMOD N]) (hd : d ≡ d' [ZMOD N]) :
    rEntry N a b c d = rEntry N a' b' c' d' := by
  unfold rEntry
  rw [res_congr ((hb.sub ha).sub (Int.ModEq.refl 1)), res_congr (hc.sub hd),
    res_congr (ha.sub hc), res_congr (hd.sub hb),
    zpow_congr ((((Int.ModEq.refl 1).add hc).sub hb).add ((ha.sub hd).mul (hc.sub hb)))]

/-- The entries of Kashaev's R-matrix do not change when all four indices are shifted by the
same integer. -/
theorem rEntry_add (N : ℕ) (a b c d t : ℤ) :
    rEntry N (a + t) (b + t) (c + t) (d + t) = rEntry N a b c d := by
  unfold rEntry
  rw [show b + t - (a + t) - 1 = b - a - 1 by ring, show c + t - (d + t) = c - d by ring,
    show a + t - (c + t) = a - c by ring, show d + t - (b + t) = d - b by ring,
    show 1 + (c + t) - (b + t) + (a + t - (d + t)) * (c + t - (b + t)) =
      1 + c - b + (a - d) * (c - b) by ring]

/-- The cyclic successor of an index, as an integer modulo `N`. -/
theorem coe_add_one_modEq (N : ℕ) [NeZero N] (a : Fin N) :
    (((a + 1 : Fin N) : ℕ) : ℤ) ≡ (a : ℤ) + 1 [ZMOD N] := by
  rw [Fin.val_add, Fin.val_one']
  push_cast
  simp [Int.ModEq]

/-- Kashaev's R-matrix is unchanged when all four indices are shifted cyclically by one: `R_K`
commutes with `P ⊗ P`, where `P` is the cyclic shift `e_j ↦ e_{j+1}`, hence with `μ_K ⊗ μ_K`. -/
theorem rMatrix_add_one (N : ℕ) [NeZero N] (a b c d : Fin N) :
    rMatrix N (c + 1, d + 1) (a + 1, b + 1) = rMatrix N (c, d) (a, b) := by
  simp only [rMatrix]
  rw [rEntry_congr (coe_add_one_modEq N a) (coe_add_one_modEq N b) (coe_add_one_modEq N c)
    (coe_add_one_modEq N d), rEntry_add]

/-- The entry `(R_K)^{ij}_{k,j+1}` of Kashaev's R-matrix, with `j + 1` read modulo `N`, is `1`
if `i = j = k` and vanishes otherwise. -/
theorem rMatrix_apply_add_one (N : ℕ) [NeZero N] (i j k : Fin N) :
    rMatrix N (i, j) (k, j + 1) = if i = k ∧ j = k then 1 else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hi := i.2
  have hj := j.2
  have hk := k.2
  have e : rMatrix N (i, j) (k, j + 1) = rEntry N k ((j : ℤ) + 1) i j :=
    rEntry_congr (Int.ModEq.refl _) (coe_add_one_modEq N j) (Int.ModEq.refl _) (Int.ModEq.refl _)
  have h1 := coe_res (N := N) (x := (j : ℤ) - k) (by omega) (by omega)
  have h2 := coe_res (N := N) (x := (i : ℤ) - j) (by omega) (by omega)
  have h3 := coe_res (N := N) (x := (k : ℤ) - i) (by omega) (by omega)
  have h4 := coe_res (N := N) (x := (-1 : ℤ)) (by omega) (by omega)
  rw [if_neg (by norm_num)] at h4
  rw [e, rEntry, show (j : ℤ) + 1 - k - 1 = j - k by ring, show (j : ℤ) - (j + 1) = -1 by ring]
  by_cases h : i = k ∧ j = k
  · obtain ⟨hik, hjk⟩ := h
    rw [hik, hjk]
    have hq := isPrimitiveRoot_s_sq hN.ne'
    have r0 : res N ((k : ℤ) - k) = 0 := by simp [res]
    have r1 : res N (-1) = N - 1 := by omega
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have p0 : ∀ x : ℂ, pochhammer x 0 = 1 := fun x => by simp [pochhammer]
    rw [r0, r1, if_pos ⟨by omega, by omega⟩, if_pos ⟨rfl, rfl⟩, p0, p0, pochhammer_pred hN hq.inv]
    rw [show (1 : ℤ) + k - (k + 1) + (k - k) * (k - (k + 1)) = 0 by ring, zpow_zero]
    field_simp
  · rw [if_neg h, if_neg]
    intro hcond
    apply h
    simp only [Fin.ext_iff]
    split_ifs at h1 h2 h3 <;> omega

/-- The partial trace identity `∑_j (R_K)^{ij}_{k,j+1} = δ_{ik}`: the partial trace over the
second tensor factor of `R_K (1 ⊗ P)`, `P` the cyclic shift `e_j ↦ e_{j+1}`, is the identity;
with `μ_K = -s P` this is `Sp₂ (R_K (1 ⊗ μ_K)) = -s`. -/
theorem sum_rMatrix_apply_add_one (N : ℕ) [NeZero N] (i k : Fin N) :
    ∑ j, rMatrix N (i, j) (k, j + 1) = if i = k then 1 else 0 := by
  simp only [rMatrix_apply_add_one]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

/-- Kashaev's R-matrix for `N = 3` has its entries in `ℤ[ω]`, with `ω` standing for `q`: it is
the image of the explicit matrix `rThree`. -/
theorem rMatrix_three_eq_map :
    rMatrix 3 = rThree.map (eisensteinHom (s 3 ^ 2) s_three_sq_add) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  have hq := isPrimitiveRoot_s_sq (N := 3) (by norm_num)
  have h1 := s_three_sq_add
  have hinv : (s 3 ^ 2)⁻¹ = -1 - s 3 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -h1)
  have hω : eisensteinHom (s 3 ^ 2) h1 ⟨0, 1⟩ = s 3 ^ 2 := by simp [eisensteinHom_apply]
  have hω' : eisensteinHom (s 3 ^ 2) h1 ⟨-1, -1⟩ = (s 3 ^ 2)⁻¹ := by
    rw [hinv]
    simp [eisensteinHom_apply]
    ring
  have hp : ∀ (x : QuadraticAlgebra ℤ (-1) (-1)) (n : ℕ),
      eisensteinHom (s 3 ^ 2) h1 (∏ i ∈ Finset.range n, (1 - x ^ (i + 1))) =
        pochhammer (eisensteinHom (s 3 ^ 2) h1 x) n := by
    intro x n
    simp [pochhammer, map_prod]
  obtain ⟨hs1, hs2⟩ := rThree_spec a b c d
  rw [rMatrix, Matrix.map_apply, rEntry]
  dsimp only
  by_cases hcond : res 3 (((b : ℕ) : ℤ) - (a : ℕ) - 1) + res 3 (((c : ℕ) : ℤ) - (d : ℕ)) < 3 ∧
      res 3 (((a : ℕ) : ℤ) - (c : ℕ)) + res 3 (((d : ℕ) : ℤ) - (b : ℕ)) < 3
  · rw [if_pos hcond]
    have e := congrArg (eisensteinHom (s 3 ^ 2) h1) (hs1 hcond)
    rw [map_mul, map_mul, map_mul, map_mul, hp, hp, hp, hp, hω, hω', map_mul, map_pow, hω,
      map_ofNat] at e
    have hz := zpow_congr (N := 3)
      (x := 1 + ((c : ℕ) : ℤ) - (b : ℕ) + (((a : ℕ) : ℤ) - (d : ℕ)) * (((c : ℕ) : ℤ) - (b : ℕ)))
      (y := (((1 + ((c : ℕ) : ℤ) - (b : ℕ) + (((a : ℕ) : ℤ) - (d : ℕ)) *
        (((c : ℕ) : ℤ) - (b : ℕ))) % 3).toNat : ℤ))
      (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
        exact (Int.mod_modEq _ _).symm)
    rw [zpow_natCast] at hz
    have hD : pochhammer (s 3 ^ 2) (res 3 (((b : ℕ) : ℤ) - (a : ℕ) - 1)) *
        pochhammer (s 3 ^ 2)⁻¹ (res 3 (((a : ℕ) : ℤ) - (c : ℕ))) *
        pochhammer (s 3 ^ 2) (res 3 (((c : ℕ) : ℤ) - (d : ℕ))) *
        pochhammer (s 3 ^ 2)⁻¹ (res 3 (((d : ℕ) : ℤ) - (b : ℕ))) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact pochhammer_ne_zero hq (by omega)
      · exact pochhammer_ne_zero hq.inv (by omega)
      · exact pochhammer_ne_zero hq (by omega)
      · exact pochhammer_ne_zero hq.inv (by omega)
    rw [div_eq_iff hD, hz]
    exact (by norm_num : ((3 : ℕ) : ℂ) = 3) ▸ e.symm
  · rw [if_neg hcond, hs2 hcond, map_zero]

/-- The inverse of Kashaev's R-matrix for `N = 3` is the image of the matrix `rThreeInv`. -/
theorem rMatrix_three_inv_eq_map :
    (rMatrix 3)⁻¹ = rThreeInv.map (eisensteinHom (s 3 ^ 2) s_three_sq_add) := by
  apply Matrix.inv_eq_right_inv
  rw [rMatrix_three_eq_map, ← Matrix.map_mul, rThree_mul_rThreeInv]
  simp

/-- Kashaev's R-matrix for `N = 3` is invertible. -/
theorem isUnit_det_rMatrix_three : IsUnit (rMatrix 3).det := by
  have h : rMatrix 3 * rThreeInv.map (eisensteinHom (s 3 ^ 2) s_three_sq_add) = 1 := by
    rw [rMatrix_three_eq_map, ← Matrix.map_mul, rThree_mul_rThreeInv]
    simp
  exact Matrix.isUnit_det_of_right_inverse h

/-- The Yang–Baxter equation for Kashaev's R-matrix with `N = 3`, entry by entry: both sides
are evaluated on `e_a ⊗ e_b ⊗ e_c` and the coefficient of `e_d ⊗ e_e ⊗ e_f` is taken. -/
theorem rMatrix_three_yangBaxter (a b c d e f : Fin 3) :
    ∑ x, ∑ y, ∑ z, rMatrix 3 (d, e) (x, z) * rMatrix 3 (z, f) (y, c) * rMatrix 3 (x, y) (a, b) =
      ∑ x, ∑ y, ∑ z,
        rMatrix 3 (e, f) (x, z) * rMatrix 3 (d, x) (a, y) * rMatrix 3 (y, z) (b, c) := by
  have h := congrArg (eisensteinHom (s 3 ^ 2) s_three_sq_add) (rThree_yangBaxter a b c d e f)
  simp only [rMatrix_three_eq_map, Matrix.map_apply]
  simpa only [map_sum, map_mul] using h

/-- Residues modulo `N` are smaller than `N`. -/
theorem res_lt {N : ℕ} (hN : 0 < N) (x : ℤ) : res N x < N := by
  unfold res
  have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
  omega

/-- The residue of `x` modulo `N` is congruent to `x`. -/
theorem coe_res_modEq {N : ℕ} (hN : 0 < N) (x : ℤ) : (res N x : ℤ) ≡ x [ZMOD N] := by
  unfold res
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))]
  exact Int.mod_modEq x N

/-- The residue of `x` is the natural number below `N` that is congruent to `x`. -/
theorem res_eq_of_modEq {N r : ℕ} {x : ℤ} (hr : r < N) (h : (r : ℤ) ≡ x [ZMOD N]) :
    res N x = r := by
  rw [← res_congr h]
  unfold res
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- The residue of `x - 1` in terms of the residue of `x`. -/
theorem res_sub_one {N : ℕ} (hN : 0 < N) (x : ℤ) :
    res N (x - 1) = if res N x = 0 then N - 1 else res N x - 1 := by
  have h1 := res_lt hN x
  have h2 := coe_res_modEq hN x
  split_ifs with h
  · apply res_eq_of_modEq (by omega)
    rw [h] at h2
    have e : ((N - 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) - 1 + N := by omega
    rw [e]
    exact ((h2.sub_right 1).add_right N).trans (by simp [Int.ModEq])
  · apply res_eq_of_modEq (by omega)
    have e : ((res N x - 1 : ℕ) : ℤ) = (res N x : ℤ) - 1 := by omega
    rw [e]
    exact h2.sub_right 1

/-- The residue of `x + 1` in terms of the residue of `x`. -/
theorem res_add_one {N : ℕ} (hN : 0 < N) (x : ℤ) :
    res N (x + 1) = if res N x = N - 1 then 0 else res N x + 1 := by
  have h1 := res_lt hN x
  have h2 := coe_res_modEq hN x
  split_ifs with h
  · apply res_eq_of_modEq hN
    rw [h] at h2
    have e : ((0 : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) + 1 - N := by omega
    rw [e]
    exact ((h2.add_right 1).sub_right N).trans (by simp [Int.ModEq])
  · apply res_eq_of_modEq (by omega)
    push_cast
    exact h2.add_right 1

/-- The four residues in an entry of Kashaev's R-matrix add up to `-1` modulo `N`. -/
theorem res_sum {N : ℕ} (hN : 0 < N) (a b c d : ℤ) :
    res N (b - a - 1) + res N (c - d) + res N (a - c) + res N (d - b) + 1 = N ∨
      res N (b - a - 1) + res N (c - d) + res N (a - c) + res N (d - b) + 1 = 2 * N ∨
      res N (b - a - 1) + res N (c - d) + res N (a - c) + res N (d - b) + 1 = 3 * N := by
  have h1 := res_lt hN (b - a - 1)
  have h2 := res_lt hN (c - d)
  have h3 := res_lt hN (a - c)
  have h4 := res_lt hN (d - b)
  have hmod : ((res N (b - a - 1) + res N (c - d) + res N (a - c) + res N (d - b) + 1 : ℕ) : ℤ) ≡
      0 [ZMOD N] := by
    have h := ((((coe_res_modEq hN (b - a - 1)).add (coe_res_modEq hN (c - d))).add
      (coe_res_modEq hN (a - c))).add (coe_res_modEq hN (d - b))).add (Int.ModEq.refl 1)
    rw [show b - a - 1 + (c - d) + (a - c) + (d - b) + 1 = 0 by ring] at h
    exact_mod_cast h
  obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hmod)
  have hk4 : k < 4 := by
    by_contra hcon
    have := Nat.mul_le_mul_left N (not_lt.mp hcon)
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  interval_cases k <;> omega

/-- Powers of `q = s²` with a residue as exponent. -/
theorem pow_res {N : ℕ} (hN : 0 < N) (x : ℤ) : (s N ^ 2) ^ res N x = (s N ^ 2) ^ x := by
  rw [← zpow_natCast]
  exact zpow_congr (coe_res_modEq hN x)

/-- The recursion `(x)_{n+1} = (x)_n (1 - x^{n+1})`. -/
theorem pochhammer_succ (x : ℂ) (n : ℕ) :
    pochhammer x (n + 1) = pochhammer x n * (1 - x ^ (n + 1)) := by
  unfold pochhammer
  rw [Finset.prod_range_succ]

/-- The identity `(q)_v (q⁻¹)_t = N` for `v + t = N - 1`, at a root of unity `q` of exact order
`N`. -/
theorem pochhammer_mul_pochhammer_inv {q : ℂ} {N v t : ℕ} (hq : IsPrimitiveRoot q N)
    (h : v + t + 1 = N) : pochhammer q v * pochhammer q⁻¹ t = N := by
  rw [← pochhammer_pred (by omega) hq, show N - 1 = v + t by omega]
  unfold pochhammer
  rw [Finset.prod_range_add, ← Finset.prod_range_reflect (fun i => 1 - q⁻¹ ^ (i + 1)) t]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1 : q ^ (v + i + 1) * q ^ (t - 1 - i + 1) = 1 := by
    rw [← pow_add, show v + i + 1 + (t - 1 - i + 1) = N by omega, hq.pow_eq_one]
  rw [inv_pow, eq_inv_of_mul_eq_one_left h1]

/-- **Kashaev's first difference equation**, in the lower index `b`:
`(1 - q^{b-a-1}) (R_K)^{cd}_{ab} = q^{d-a-1} (1 - q^{b-d-1}) (R_K)^{cd}_{a,b-1}`. -/
theorem rEntry_snd_rel {N : ℕ} (hN : N ≠ 0) (a b c d : ℤ) :
    (1 - (s N ^ 2) ^ (b - a - 1)) * rEntry N a b c d =
      (s N ^ 2) ^ (d - a - 1) * (1 - (s N ^ 2) ^ (b - d - 1)) * rEntry N a (b - 1) c d := by
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hq := isPrimitiveRoot_s_sq hN
  have hq0 : s N ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
  have hu := res_lt hN' (b - a - 1)
  have hv := res_lt hN' (c - d)
  have hw := res_lt hN' (a - c)
  have ht := res_lt hN' (d - b)
  have hu' := res_sub_one hN' (b - a - 1)
  have ht' := res_add_one hN' (d - b)
  have hS := res_sum hN' a b c d
  have hS' := res_sum hN' a (b - 1) c d
  rw [show b - 1 - a - 1 = b - a - 1 - 1 by ring, show d - (b - 1) = d - b + 1 by ring] at hS'
  have hqu : (s N ^ 2) ^ (b - a - 1) = (s N ^ 2) ^ res N (b - a - 1) := (pow_res hN' _).symm
  have hqt : (s N ^ 2) ^ (b - d - 1) = ((s N ^ 2) ^ res N (d - b + 1))⁻¹ := by
    rw [pow_res hN', ← zpow_neg]
    congr 1
    ring
  have hE : (s N ^ 2) ^ (1 + c - (b - 1) + (a - d) * (c - (b - 1))) =
      (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) * ((s N ^ 2) ^ (d - a - 1))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hq0]
    congr 1
    ring
  unfold rEntry
  rw [show b - 1 - a - 1 = b - a - 1 - 1 by ring, show d - (b - 1) = d - b + 1 by ring, hqu, hqt,
    hE]
  generalize res N (b - a - 1) = u at *
  generalize res N (b - a - 1 - 1) = u' at *
  generalize res N (c - d) = v at *
  generalize res N (a - c) = w at *
  generalize res N (d - b) = t at *
  generalize res N (d - b + 1) = t' at *
  generalize (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) = qE at *
  generalize hX : (s N ^ 2) ^ (d - a - 1) = X at *
  have hX0 : X ≠ 0 := by rw [← hX]; exact zpow_ne_zero _ hq0
  by_cases hu0 : u = 0
  · rw [hu0, pow_zero, sub_self, zero_mul]
    by_cases hc' : u' + v < N ∧ w + t' < N
    · have ht0 : t' = 0 := by
        rw [if_pos hu0] at hu'
        omega
      rw [ht0, pow_zero, inv_one, sub_self, mul_zero, zero_mul]
    · rw [if_neg hc', mul_zero]
  · rw [if_neg hu0] at hu'
    by_cases htN : t = N - 1
    · rw [if_pos htN] at ht'
      have hc : ¬ (u + v < N ∧ w + t < N) := by omega
      rw [if_neg hc, mul_zero, ht', pow_zero, inv_one, sub_self, mul_zero, zero_mul]
    · rw [if_neg htN] at ht'
      by_cases hc : u + v < N ∧ w + t < N
      · have hc' : u' + v < N ∧ w + t' < N := by omega
        rw [if_pos hc, if_pos hc']
        obtain rfl : u = u' + 1 := by omega
        subst ht'
        have hP1 : pochhammer (s N ^ 2) u' ≠ 0 := pochhammer_ne_zero hq (by omega)
        have hP2 : pochhammer (s N ^ 2)⁻¹ w ≠ 0 := pochhammer_ne_zero hq.inv (by omega)
        have hP3 : pochhammer (s N ^ 2) v ≠ 0 := pochhammer_ne_zero hq (by omega)
        have hP4 : pochhammer (s N ^ 2)⁻¹ t ≠ 0 := pochhammer_ne_zero hq.inv (by omega)
        have h5 : 1 - (s N ^ 2) ^ (u' + 1) ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero u') (by omega)))
        have h6 : 1 - (s N ^ 2)⁻¹ ^ (t + 1) ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (hq.inv.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero t) (by omega)))
        rw [pochhammer_succ, pochhammer_succ, ← inv_pow (s N ^ 2) (t + 1)]
        generalize (s N ^ 2) ^ (u' + 1) = A at *
        generalize (s N ^ 2)⁻¹ ^ (t + 1) = B at *
        generalize pochhammer (s N ^ 2) u' = P1 at *
        generalize pochhammer (s N ^ 2)⁻¹ w = P2 at *
        generalize pochhammer (s N ^ 2) v = P3 at *
        generalize pochhammer (s N ^ 2)⁻¹ t = P4 at *
        field_simp
      · have hc' : ¬ (u' + v < N ∧ w + t' < N) := by omega
        rw [if_neg hc, if_neg hc', mul_zero, mul_zero]

/-- **Kashaev's second difference equation**, in the lower index `a`:
`(1 - q^{b-a}) (R_K)^{cd}_{a-1,b} = q^{b-c} (1 - q^{c-a}) (R_K)^{cd}_{ab}`. -/
theorem rEntry_fst_rel {N : ℕ} (hN : N ≠ 0) (a b c d : ℤ) :
    (1 - (s N ^ 2) ^ (b - a)) * rEntry N (a - 1) b c d =
      (s N ^ 2) ^ (b - c) * (1 - (s N ^ 2) ^ (c - a)) * rEntry N a b c d := by
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hq := isPrimitiveRoot_s_sq hN
  have hq0 : s N ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
  have hu := res_lt hN' (b - a - 1)
  have hv := res_lt hN' (c - d)
  have hw := res_lt hN' (a - c)
  have ht := res_lt hN' (d - b)
  have hu' := res_add_one hN' (b - a - 1)
  have hw' := res_sub_one hN' (a - c)
  have hS := res_sum hN' a b c d
  have hS' := res_sum hN' (a - 1) b c d
  rw [show b - (a - 1) - 1 = b - a - 1 + 1 by ring, show a - 1 - c = a - c - 1 by ring] at hS'
  have hqu : (s N ^ 2) ^ (b - a) = (s N ^ 2) ^ res N (b - a - 1 + 1) := by
    rw [pow_res hN']
    congr 1
    ring
  have hqw : (s N ^ 2) ^ (c - a) = ((s N ^ 2) ^ res N (a - c))⁻¹ := by
    rw [pow_res hN', ← zpow_neg]
    congr 1
    ring
  have hE : (s N ^ 2) ^ (1 + c - b + (a - 1 - d) * (c - b)) =
      (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) * (s N ^ 2) ^ (b - c) := by
    rw [← zpow_add₀ hq0]
    congr 1
    ring
  unfold rEntry
  rw [show b - (a - 1) - 1 = b - a - 1 + 1 by ring, show a - 1 - c = a - c - 1 by ring, hqu, hqw,
    hE]
  generalize res N (b - a - 1) = u at *
  generalize res N (b - a - 1 + 1) = u' at *
  generalize res N (c - d) = v at *
  generalize res N (a - c) = w at *
  generalize res N (a - c - 1) = w' at *
  generalize res N (d - b) = t at *
  generalize (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) = qE at *
  generalize hY : (s N ^ 2) ^ (b - c) = Y at *
  have hY0 : Y ≠ 0 := by rw [← hY]; exact zpow_ne_zero _ hq0
  by_cases huN : u = N - 1
  · rw [if_pos huN] at hu'
    rw [hu', pow_zero, sub_self, zero_mul]
    by_cases hc : u + v < N ∧ w + t < N
    · have hw0 : w = 0 := by omega
      rw [hw0, pow_zero, inv_one, sub_self, mul_zero, zero_mul]
    · rw [if_neg hc, mul_zero]
  · rw [if_neg huN] at hu'
    by_cases hw0 : w = 0
    · rw [if_pos hw0] at hw'
      have hc' : ¬ (u' + v < N ∧ w' + t < N) := by omega
      rw [if_neg hc', mul_zero, hw0, pow_zero, inv_one, sub_self, mul_zero, zero_mul]
    · rw [if_neg hw0] at hw'
      by_cases hc : u + v < N ∧ w + t < N
      · have hc' : u' + v < N ∧ w' + t < N := by omega
        rw [if_pos hc, if_pos hc']
        obtain rfl : w = w' + 1 := by omega
        subst hu'
        have hP1 : pochhammer (s N ^ 2) u ≠ 0 := pochhammer_ne_zero hq (by omega)
        have hP2 : pochhammer (s N ^ 2)⁻¹ w' ≠ 0 := pochhammer_ne_zero hq.inv (by omega)
        have hP3 : pochhammer (s N ^ 2) v ≠ 0 := pochhammer_ne_zero hq (by omega)
        have hP4 : pochhammer (s N ^ 2)⁻¹ t ≠ 0 := pochhammer_ne_zero hq.inv (by omega)
        have h5 : 1 - (s N ^ 2) ^ (u + 1) ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero u) (by omega)))
        have h6 : 1 - (s N ^ 2)⁻¹ ^ (w' + 1) ≠ 0 :=
          sub_ne_zero.mpr
            (Ne.symm (hq.inv.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero w') (by omega)))
        rw [pochhammer_succ, pochhammer_succ, ← inv_pow (s N ^ 2) (w' + 1)]
        generalize (s N ^ 2) ^ (u + 1) = A at *
        generalize (s N ^ 2)⁻¹ ^ (w' + 1) = B at *
        generalize pochhammer (s N ^ 2) u = P1 at *
        generalize pochhammer (s N ^ 2)⁻¹ w' = P2 at *
        generalize pochhammer (s N ^ 2) v = P3 at *
        generalize pochhammer (s N ^ 2)⁻¹ t = P4 at *
        field_simp
      · have hc' : ¬ (u' + v < N ∧ w' + t < N) := by omega
        rw [if_neg hc, if_neg hc', mul_zero, mul_zero]

/-- **Kashaev's normalisation**: `(R_K)^{cd}_{c,c+1} = q^{d-c}`. -/
theorem rEntry_diag {N : ℕ} (hN : N ≠ 0) (c d : ℤ) :
    rEntry N c (c + 1) c d = (s N ^ 2) ^ (d - c) := by
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hq := isPrimitiveRoot_s_sq hN
  have hv := res_lt hN' (c - d)
  have ht := res_lt hN' (d - (c + 1))
  have hS := res_sum hN' c (c + 1) c d
  have r0 : res N 0 = 0 := by simp [res]
  have p0 : ∀ x : ℂ, pochhammer x 0 = 1 := fun x => by simp [pochhammer]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [show c + 1 - c - 1 = 0 by ring, show c - c = 0 by ring, r0] at hS
  unfold rEntry
  rw [show c + 1 - c - 1 = 0 by ring, show c - c = 0 by ring, r0,
    if_pos ⟨by omega, by omega⟩, p0, p0, one_mul, one_mul,
    pochhammer_mul_pochhammer_inv hq (by omega),
    show 1 + c - (c + 1) + (c - d) * (c - (c + 1)) = d - c by ring]
  field_simp

/-- **The entries of Kashaev's R-matrix solve Kashaev's equations**: they are periodic in the
lower indices and satisfy the two difference equations and the normalisation. -/
theorem isKashaevEntry_rEntry {N : ℕ} (hN : N ≠ 0) : IsKashaevEntry (s N ^ 2) N (rEntry N) where
  periodic_fst := fun b c d a =>
    rEntry_congr (by simp [Int.ModEq]) (Int.ModEq.refl _) (Int.ModEq.refl _) (Int.ModEq.refl _)
  periodic_snd := fun a c d b =>
    rEntry_congr (Int.ModEq.refl _) (by simp [Int.ModEq]) (Int.ModEq.refl _) (Int.ModEq.refl _)
  snd_rel := rEntry_snd_rel hN
  fst_rel := rEntry_fst_rel hN
  diag := rEntry_diag hN

/-- The cyclic predecessor of an index, as an integer modulo `N`. -/
theorem coe_sub_one_modEq (N : ℕ) [NeZero N] (a : Fin N) :
    (((a - 1 : Fin N) : ℕ) : ℤ) ≡ (a : ℤ) - 1 [ZMOD N] := by
  have h := coe_add_one_modEq N (a - 1)
  rw [sub_add_cancel] at h
  have h2 := (h.sub_right 1).symm
  rwa [add_sub_cancel_right] at h2

/-- **Kashaev's difference equation in the second lower index**, on the matrix itself, the index
`b - 1` read modulo `N`:
`(1 - q^{b-a-1}) (R_K)^{cd}_{ab} = q^{d-a-1} (1 - q^{b-d-1}) (R_K)^{cd}_{a,b-1}`. -/
theorem rMatrix_snd_rel (N : ℕ) [NeZero N] (a b c d : Fin N) :
    (1 - (s N ^ 2) ^ ((b : ℤ) - a - 1)) * rMatrix N (c, d) (a, b) =
      (s N ^ 2) ^ ((d : ℤ) - a - 1) * (1 - (s N ^ 2) ^ ((b : ℤ) - d - 1)) *
        rMatrix N (c, d) (a, b - 1) := by
  have e : rMatrix N (c, d) (a, b - 1) = rEntry N a ((b : ℤ) - 1) c d :=
    rEntry_congr (Int.ModEq.refl _) (coe_sub_one_modEq N b) (Int.ModEq.refl _) (Int.ModEq.refl _)
  rw [e]
  exact rEntry_snd_rel (NeZero.ne N) a b c d

/-- **Kashaev's difference equation in the first lower index**, on the matrix itself, the index
`a - 1` read modulo `N`:
`(1 - q^{b-a}) (R_K)^{cd}_{a-1,b} = q^{b-c} (1 - q^{c-a}) (R_K)^{cd}_{ab}`. -/
theorem rMatrix_fst_rel (N : ℕ) [NeZero N] (a b c d : Fin N) :
    (1 - (s N ^ 2) ^ ((b : ℤ) - a)) * rMatrix N (c, d) (a - 1, b) =
      (s N ^ 2) ^ ((b : ℤ) - c) * (1 - (s N ^ 2) ^ ((c : ℤ) - a)) * rMatrix N (c, d) (a, b) := by
  have e : rMatrix N (c, d) (a - 1, b) = rEntry N ((a : ℤ) - 1) b c d :=
    rEntry_congr (coe_sub_one_modEq N a) (Int.ModEq.refl _) (Int.ModEq.refl _) (Int.ModEq.refl _)
  rw [e]
  exact rEntry_fst_rel (NeZero.ne N) a b c d

/-- **The entries `(R_K)^{cd}_{c,c+1} = q^{d-c}`**, the index `c + 1` read modulo `N`. -/
theorem rMatrix_apply_self_add_one (N : ℕ) [NeZero N] (c d : Fin N) :
    rMatrix N (c, d) (c, c + 1) = (s N ^ 2) ^ ((d : ℤ) - c) := by
  have e : rMatrix N (c, d) (c, c + 1) = rEntry N c ((c : ℤ) + 1) c d :=
    rEntry_congr (Int.ModEq.refl _) (coe_add_one_modEq N c) (Int.ModEq.refl _) (Int.ModEq.refl _)
  rw [e]
  exact rEntry_diag (NeZero.ne N) c d

/-- The number `s = exp (πi/N)` has `s^N = -1`. -/
theorem s_pow_self {N : ℕ} (hN : N ≠ 0) : s N ^ N = -1 := by
  have h : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [s, ← exp_nat_mul, show (N : ℂ) * (Real.pi * I / N) = Real.pi * I by field_simp]
  exact exp_pi_mul_I

/-- Integer powers of `s` depend only on the exponent modulo `2N`. -/
theorem s_zpow_eq {N : ℕ} (hN : N ≠ 0) {x y : ℤ} (t : ℤ) (h : x = y + 2 * N * t) :
    s N ^ x = s N ^ y := by
  have h0 : s N ≠ 0 := exp_ne_zero _
  have h2 : s N ^ (2 * (N : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, s_pow_self hN]
    norm_num
  rw [h, zpow_add₀ h0, zpow_mul, h2, one_zpow, mul_one]

/-- A sign as a power of `s`: `(-1)^l = s^{Nl}`. -/
theorem neg_one_pow_eq_s_zpow {N : ℕ} (hN : N ≠ 0) (l : ℕ) :
    (-1 : ℂ) ^ l = s N ^ ((N : ℤ) * l) := by
  rw [zpow_mul, zpow_natCast, zpow_natCast, s_pow_self hN]

/-- Twice the sum `1 + 2 + ⋯ + n`. -/
theorem two_mul_sum_range_succ (n : ℕ) : 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The symmetry `[N - k] = [k]` of the quantum integers at `s = exp (πi/N)`, for the products:
`∏_{k=1}^{n} (s^k - s^{-k}) ∏_{k=1}^{N-1-n} (s^k - s^{-k}) = ∏_{k=1}^{N-1} (s^k - s^{-k})`. -/
theorem prod_mul_prod_compl {N : ℕ} (hN : N ≠ 0) {n : ℕ} (hn : n < N) :
    (∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
        ∏ k ∈ Finset.range (N - 1 - n), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) =
      ∏ k ∈ Finset.range (N - 1), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : N - 1 - n = (N - 1 - (n + 1)) + 1 := by omega
    have ih' := ih (by omega)
    rw [h1, Finset.prod_range_succ] at ih'
    rw [Finset.prod_range_succ, ← ih']
    have h0 : s N ^ (n + 1) ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have e : s N ^ (N - 1 - (n + 1) + 1) * s N ^ (n + 1) = -1 := by
      rw [← pow_add, show N - 1 - (n + 1) + 1 + (n + 1) = N by omega, s_pow_self hN]
    have e2 : s N ^ (N - 1 - (n + 1) + 1) = -(s N ^ (n + 1))⁻¹ := by
      rw [eq_neg_iff_add_eq_zero, ← mul_left_inj' h0, add_mul, e, inv_mul_cancel₀ h0]
      ring
    rw [e2, inv_neg, inv_inv]
    ring

/-- The product `∏_{k=1}^{n} (s^k - s^{-k})` does not vanish for `n < N`. -/
theorem prod_sub_inv_ne_zero {N : ℕ} (hN : N ≠ 0) {n : ℕ} (hn : n < N) :
    ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) ≠ 0 := by
  have h := pochhammer_ne_zero (isPrimitiveRoot_s_sq hN) hn
  rw [pochhammer_sq (s N) (exp_ne_zero _) n] at h
  exact right_ne_zero_of_mul h

/-- The entries of Kashaev's R-matrix in terms of the products `∏_{k=1}^{n} (s^k - s^{-k})`, the
four residues being given. -/
theorem rEntry_eq_prod {N : ℕ} (hN : N ≠ 0) (a b c d : ℤ) (n₁ n₂ n₃ n₄ : ℕ)
    (h₁ : res N (b - a - 1) = n₁) (h₂ : res N (a - c) = n₂) (h₃ : res N (c - d) = n₃)
    (h₄ : res N (d - b) = n₄) (h : n₁ + n₂ + n₃ + n₄ = N - 1) :
    rEntry N a b c d =
      N * s N ^ (2 * (1 + c - b + (a - d) * (c - b)) + (N : ℤ) * ((n₁ + n₃ : ℕ) : ℤ) +
          ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) + ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) -
          ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) - ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ)) /
        ((∏ k ∈ Finset.range n₁, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          (∏ k ∈ Finset.range n₂, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          (∏ k ∈ Finset.range n₃, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          ∏ k ∈ Finset.range n₄, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) := by
  have h0 : s N ≠ 0 := exp_ne_zero _
  have hcond : res N (b - a - 1) + res N (c - d) < N ∧ res N (a - c) + res N (d - b) < N := by
    rw [h₁, h₂, h₃, h₄]
    omega
  rw [rEntry, if_pos hcond, h₁, h₂, h₃, h₄, pochhammer_sq (s N) h0, pochhammer_sq (s N) h0,
    pochhammer_sq_inv (s N) h0, pochhammer_sq_inv (s N) h0]
  have hF₁ := prod_sub_inv_ne_zero hN (n := n₁) (by omega)
  have hF₂ := prod_sub_inv_ne_zero hN (n := n₂) (by omega)
  have hF₃ := prod_sub_inv_ne_zero hN (n := n₃) (by omega)
  have hF₄ := prod_sub_inv_ne_zero hN (n := n₄) (by omega)
  set F₁ := ∏ k ∈ Finset.range n₁, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set F₂ := ∏ k ∈ Finset.range n₂, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set F₃ := ∏ k ∈ Finset.range n₃, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set F₄ := ∏ k ∈ Finset.range n₄, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set T₁ := ∑ k ∈ Finset.range n₁, (k + 1)
  set T₂ := ∑ k ∈ Finset.range n₂, (k + 1)
  set T₃ := ∑ k ∈ Finset.range n₃, (k + 1)
  set T₄ := ∑ k ∈ Finset.range n₄, (k + 1)
  have hpow : s N ^ (2 * (1 + c - b + (a - d) * (c - b)) + (N : ℤ) * ((n₁ + n₃ : ℕ) : ℤ) +
      (T₂ : ℤ) + (T₄ : ℤ) - (T₁ : ℤ) - (T₃ : ℤ)) =
      (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) * (-1) ^ (n₁ + n₃) * s N ^ T₂ * s N ^ T₄ /
        (s N ^ T₁ * s N ^ T₃) := by
    rw [zpow_sub₀ h0, zpow_sub₀ h0, zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ h0, zpow_mul,
      zpow_ofNat, ← neg_one_pow_eq_s_zpow hN, zpow_natCast, zpow_natCast, zpow_natCast,
      zpow_natCast, div_div]
  rw [hpow]
  have hT₁ : s N ^ T₁ ≠ 0 := pow_ne_zero _ h0
  have hT₂ : s N ^ T₂ ≠ 0 := pow_ne_zero _ h0
  have hT₃ : s N ^ T₃ ≠ 0 := pow_ne_zero _ h0
  have hT₄ : s N ^ T₄ ≠ 0 := pow_ne_zero _ h0
  have hsgn : ((-1 : ℂ) ^ n₁ * (-1) ^ n₃) * (-1) ^ (n₁ + n₃) = 1 := by
    rw [← pow_add, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have h1 : ((-1 : ℂ) ^ n₁) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : ((-1 : ℂ) ^ n₃) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  exact hsgn.symm

/-- The residue of an integer, from a representative. -/
theorem res_eq_natCast {N n : ℕ} {x : ℤ} (hn : n < N) (t : ℤ) (h : (n : ℤ) = x + N * t) :
    res N x = n :=
  res_eq_of_modEq hn (by rw [h]; exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩)

/-- The quantum factorial `[n]! = [1] [2] ⋯ [n]`, `[k] = (s^k - s^{-k})/(s - s⁻¹)`, as a quotient
of products. -/
theorem prod_qNumber_eq (N n : ℕ) :
    ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹) =
      (∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) / (s N - (s N)⁻¹) ^ n := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  simp only [inv_pow]

/-- The right-hand sides of Proposition 4.1 of Murakami and Murakami in terms of the products
`∏_{k=1}^{n} (s^k - s^{-k})`: the powers of `s - s⁻¹` cancel. -/
theorem lambda_mul_eq {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℂ)
    (hf : ∀ n, f n =
      ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹))
    (x y u v : ℕ) (h : x + y + u + v = N - 1) (e : ℤ) (σ : ℂ) :
    s N ^ e * (s N - (s N)⁻¹) ^ (1 - (N : ℤ)) * N / f (N - 1) ^ 2 *
        (σ * f (N - 1 - x) * f (N - 1 - y) / (f u * f v)) =
      N * (σ * s N ^ e) /
        ((∏ k ∈ Finset.range x, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          (∏ k ∈ Finset.range y, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          (∏ k ∈ Finset.range u, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) *
          ∏ k ∈ Finset.range v, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) := by
  have hN0 : N ≠ 0 := by omega
  have hD : s N - (s N)⁻¹ ≠ 0 := by
    have := prod_sub_inv_ne_zero hN0 (n := 1) (by omega)
    simpa using this
  have hx := prod_mul_prod_compl hN0 (n := x) (by omega)
  have hy := prod_mul_prod_compl hN0 (n := y) (by omega)
  have hFx := prod_sub_inv_ne_zero hN0 (n := x) (by omega)
  have hFy := prod_sub_inv_ne_zero hN0 (n := y) (by omega)
  have hFu := prod_sub_inv_ne_zero hN0 (n := u) (by omega)
  have hFv := prod_sub_inv_ne_zero hN0 (n := v) (by omega)
  have hG := prod_sub_inv_ne_zero hN0 (n := N - 1) (by omega)
  have e1 : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by omega
  rw [hf, hf, hf, hf, hf, prod_qNumber_eq, prod_qNumber_eq, prod_qNumber_eq, prod_qNumber_eq,
    prod_qNumber_eq, e1, zpow_neg, zpow_natCast]
  have hx' : ∏ k ∈ Finset.range (N - 1 - x), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) =
      (∏ k ∈ Finset.range (N - 1), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) /
        ∏ k ∈ Finset.range x, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) := by
    rw [eq_div_iff hFx, mul_comm]
    exact hx
  have hy' : ∏ k ∈ Finset.range (N - 1 - y), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) =
      (∏ k ∈ Finset.range (N - 1), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)) /
        ∏ k ∈ Finset.range y, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹) := by
    rw [eq_div_iff hFy, mul_comm]
    exact hy
  rw [hx', hy', show N - 1 - x = y + u + v by omega, show N - 1 - y = x + u + v by omega, ← h]
  set D := s N - (s N)⁻¹
  set G := ∏ k ∈ Finset.range (x + y + u + v), (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set Fx := ∏ k ∈ Finset.range x, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set Fy := ∏ k ∈ Finset.range y, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set Fu := ∏ k ∈ Finset.range u, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  set Fv := ∏ k ∈ Finset.range v, (s N ^ (k + 1) - (s N ^ (k + 1))⁻¹)
  have hG' : G ≠ 0 := by
    rw [← h] at hG
    exact hG
  simp only [pow_add]
  field_simp

/-- **The entries of Kashaev's R-matrix as quotients of quantum factorials, for
`d ≥ b > a ≥ c`** (Murakami–Murakami, Proposition 4.1, first case), for every `N ≥ 2`:
`(R_K)^{cd}_{ab} = λ (-1)^{a+b+1} [d-c-1]! [N-1+c-a]! / ([d-b]! [b-a-1]!)`.
Here `f n = [n]! = [1] ⋯ [n]` with `[k] = (s^k - s^{-k})/(s - s⁻¹)`, and
`λ = s^{N²/2 - N/2 + 2 + c + d - 2b + (a-d)(c-b)} (s - s⁻¹)^{1-N} N / ([N-1]!)²`.  The source
prints the exponent of `s` in `λ` as `-N²/2 + N/2 + ⋯`, which is `(-1)^{N-1}` times this one. -/
theorem rMatrix_apply_of_le_of_lt_of_le {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℂ)
    (hf : ∀ n, f n =
      ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹))
    (a b c d : Fin N) (hbd : b ≤ d) (hab : a < b) (hca : c ≤ a) :
    rMatrix N (c, d) (a, b) =
      s N ^ (((N : ℤ) ^ 2 - N) / 2 + 2 + c + d - 2 * b + ((a : ℤ) - d) * ((c : ℤ) - b)) *
            (s N - (s N)⁻¹) ^ (1 - (N : ℤ)) * N / f (N - 1) ^ 2 *
        ((-1) ^ ((a : ℕ) + b + 1) * f ((d : ℕ) - c - 1) * f (N - 1 + c - a) /
          (f ((d : ℕ) - b) * f ((b : ℕ) - a - 1))) := by
  have hN0 : N ≠ 0 := by omega
  have h0 : s N ≠ 0 := exp_ne_zero _
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  rw [Fin.le_def] at hbd hca
  rw [Fin.lt_def] at hab
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, (n : ℤ) = (b : ℤ) - a - 1 := ⟨b - a - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, (n : ℤ) = (a : ℤ) - c := ⟨a - c, by omega⟩
  obtain ⟨n₃, hn₃⟩ : ∃ n : ℕ, (n : ℤ) = (c : ℤ) - d + N := ⟨N + c - d, by omega⟩
  obtain ⟨n₄, hn₄⟩ : ∃ n : ℕ, (n : ℤ) = (d : ℤ) - b := ⟨d - b, by omega⟩
  have e1 : (d : ℕ) - c - 1 = N - 1 - n₃ := by omega
  have e2 : N - 1 + c - a = N - 1 - n₂ := by omega
  have e3 : (d : ℕ) - b = n₄ := by omega
  have e4 : (b : ℕ) - a - 1 = n₁ := by omega
  have hR : rMatrix N (c, d) (a, b) = rEntry N a b c d := rfl
  rw [e1, e2, e3, e4, lambda_mul_eq hN f hf n₃ n₂ n₄ n₁ (by omega), hR,
    rEntry_eq_prod hN0 a b c d n₁ n₂ n₃ n₄ (res_eq_natCast (by omega) 0 (by rw [hn₁]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₂]; ring))
      (res_eq_natCast (by omega) 1 (by rw [hn₃]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₄]; ring)) (by omega),
    neg_one_pow_eq_s_zpow hN0, ← zpow_add₀ h0]
  have hT₁ : 2 * ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = n₁ * (n₁ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₁
  have hT₂ : 2 * ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = n₂ * (n₂ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₂
  have hT₃ : 2 * ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = n₃ * (n₃ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₃
  have hT₄ : 2 * ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = n₄ * (n₄ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₄
  have hM : 2 * (((N : ℤ) ^ 2 - N) / 2) = (N : ℤ) ^ 2 - N := by
    have h2 := (Int.even_mul_pred_self (N : ℤ)).two_dvd
    rw [show (N : ℤ) * (N - 1) = (N : ℤ) ^ 2 - N by ring] at h2
    exact Int.mul_ediv_cancel' h2
  rw [hn₁] at hT₁
  rw [hn₂] at hT₂
  rw [hn₃] at hT₃
  rw [hn₄] at hT₄
  generalize ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = T₁ at hT₁ ⊢
  generalize ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = T₂ at hT₂ ⊢
  generalize ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = T₃ at hT₃ ⊢
  generalize ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = T₄ at hT₄ ⊢
  congr 1
  · congr 1
    refine s_zpow_eq hN0 (-((a : ℕ) + 1 : ℤ)) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
    push_cast
    rw [hn₁, hn₃]
    linear_combination hT₂ + hT₄ - hT₁ - hT₃ - hM
  · ring

/-- **The entries of Kashaev's R-matrix as quotients of quantum factorials, for
`b > a ≥ c ≥ d`** (Murakami–Murakami, Proposition 4.1, second case), for every `N ≥ 2`:
`(R_K)^{cd}_{ab} = λ (-1)^{a+c} [b-d-1]! [N-1+c-a]! / ([c-d]! [b-a-1]!)`.
Here `f n = [n]! = [1] ⋯ [n]` with `[k] = (s^k - s^{-k})/(s - s⁻¹)`, and
`λ = s^{N²/2 - N/2 + 2 + c + d - 2b + (a-d)(c-b)} (s - s⁻¹)^{1-N} N / ([N-1]!)²`.  The source
prints the exponent of `s` in `λ` as `-N²/2 + N/2 + ⋯`, which is `(-1)^{N-1}` times this one. -/
theorem rMatrix_apply_of_lt_of_le_of_le {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℂ)
    (hf : ∀ n, f n =
      ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹))
    (a b c d : Fin N) (hab : a < b) (hca : c ≤ a) (hdc : d ≤ c) :
    rMatrix N (c, d) (a, b) =
      s N ^ (((N : ℤ) ^ 2 - N) / 2 + 2 + c + d - 2 * b + ((a : ℤ) - d) * ((c : ℤ) - b)) *
            (s N - (s N)⁻¹) ^ (1 - (N : ℤ)) * N / f (N - 1) ^ 2 *
        ((-1) ^ ((a : ℕ) + c) * f ((b : ℕ) - d - 1) * f (N - 1 + c - a) /
          (f ((c : ℕ) - d) * f ((b : ℕ) - a - 1))) := by
  have hN0 : N ≠ 0 := by omega
  have h0 : s N ≠ 0 := exp_ne_zero _
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  rw [Fin.le_def] at hca hdc
  rw [Fin.lt_def] at hab
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, (n : ℤ) = (b : ℤ) - a - 1 := ⟨b - a - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, (n : ℤ) = (a : ℤ) - c := ⟨a - c, by omega⟩
  obtain ⟨n₃, hn₃⟩ : ∃ n : ℕ, (n : ℤ) = (c : ℤ) - d := ⟨c - d, by omega⟩
  obtain ⟨n₄, hn₄⟩ : ∃ n : ℕ, (n : ℤ) = (d : ℤ) - b + N := ⟨N + d - b, by omega⟩
  have e1 : (b : ℕ) - d - 1 = N - 1 - n₄ := by omega
  have e2 : N - 1 + c - a = N - 1 - n₂ := by omega
  have e3 : (c : ℕ) - d = n₃ := by omega
  have e4 : (b : ℕ) - a - 1 = n₁ := by omega
  have hR : rMatrix N (c, d) (a, b) = rEntry N a b c d := rfl
  rw [e1, e2, e3, e4, lambda_mul_eq hN f hf n₄ n₂ n₃ n₁ (by omega), hR,
    rEntry_eq_prod hN0 a b c d n₁ n₂ n₃ n₄ (res_eq_natCast (by omega) 0 (by rw [hn₁]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₂]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₃]; ring))
      (res_eq_natCast (by omega) 1 (by rw [hn₄]; ring)) (by omega),
    neg_one_pow_eq_s_zpow hN0, ← zpow_add₀ h0]
  have hT₁ : 2 * ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = n₁ * (n₁ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₁
  have hT₂ : 2 * ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = n₂ * (n₂ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₂
  have hT₃ : 2 * ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = n₃ * (n₃ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₃
  have hT₄ : 2 * ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = n₄ * (n₄ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₄
  have hM : 2 * (((N : ℤ) ^ 2 - N) / 2) = (N : ℤ) ^ 2 - N := by
    have h2 := (Int.even_mul_pred_self (N : ℤ)).two_dvd
    rw [show (N : ℤ) * (N - 1) = (N : ℤ) ^ 2 - N by ring] at h2
    exact Int.mul_ediv_cancel' h2
  rw [hn₁] at hT₁
  rw [hn₂] at hT₂
  rw [hn₃] at hT₃
  rw [hn₄] at hT₄
  generalize ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = T₁ at hT₁ ⊢
  generalize ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = T₂ at hT₂ ⊢
  generalize ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = T₃ at hT₃ ⊢
  generalize ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = T₄ at hT₄ ⊢
  congr 1
  · congr 1
    refine s_zpow_eq hN0 (-((a : ℕ) : ℤ)) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
    push_cast
    rw [hn₁, hn₃]
    linear_combination hT₂ + hT₄ - hT₁ - hT₃ - hM
  · ring

/-- **The entries of Kashaev's R-matrix as quotients of quantum factorials, for
`c ≥ d ≥ b > a`** (Murakami–Murakami, Proposition 4.1, third case), for every `N ≥ 2`:
`(R_K)^{cd}_{ab} = λ (-1)^{b+d} [N-1+b-d]! [c-a-1]! / ([c-d]! [b-a-1]!)`.
Here `f n = [n]! = [1] ⋯ [n]` with `[k] = (s^k - s^{-k})/(s - s⁻¹)`, and
`λ = s^{N²/2 - N/2 + 2 + c + d - 2b + (a-d)(c-b)} (s - s⁻¹)^{1-N} N / ([N-1]!)²`.  The source
prints the exponent of `s` in `λ` as `-N²/2 + N/2 + ⋯`, which is `(-1)^{N-1}` times this one. -/
theorem rMatrix_apply_of_le_of_le_of_lt {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℂ)
    (hf : ∀ n, f n =
      ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹))
    (a b c d : Fin N) (hdc : d ≤ c) (hbd : b ≤ d) (hab : a < b) :
    rMatrix N (c, d) (a, b) =
      s N ^ (((N : ℤ) ^ 2 - N) / 2 + 2 + c + d - 2 * b + ((a : ℤ) - d) * ((c : ℤ) - b)) *
            (s N - (s N)⁻¹) ^ (1 - (N : ℤ)) * N / f (N - 1) ^ 2 *
        ((-1) ^ ((b : ℕ) + d) * f (N - 1 + b - d) * f ((c : ℕ) - a - 1) /
          (f ((c : ℕ) - d) * f ((b : ℕ) - a - 1))) := by
  have hN0 : N ≠ 0 := by omega
  have h0 : s N ≠ 0 := exp_ne_zero _
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  rw [Fin.le_def] at hdc hbd
  rw [Fin.lt_def] at hab
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, (n : ℤ) = (b : ℤ) - a - 1 := ⟨b - a - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, (n : ℤ) = (a : ℤ) - c + N := ⟨N + a - c, by omega⟩
  obtain ⟨n₃, hn₃⟩ : ∃ n : ℕ, (n : ℤ) = (c : ℤ) - d := ⟨c - d, by omega⟩
  obtain ⟨n₄, hn₄⟩ : ∃ n : ℕ, (n : ℤ) = (d : ℤ) - b := ⟨d - b, by omega⟩
  have e1 : N - 1 + b - d = N - 1 - n₄ := by omega
  have e2 : (c : ℕ) - a - 1 = N - 1 - n₂ := by omega
  have e3 : (c : ℕ) - d = n₃ := by omega
  have e4 : (b : ℕ) - a - 1 = n₁ := by omega
  have hR : rMatrix N (c, d) (a, b) = rEntry N a b c d := rfl
  rw [e1, e2, e3, e4, lambda_mul_eq hN f hf n₄ n₂ n₃ n₁ (by omega), hR,
    rEntry_eq_prod hN0 a b c d n₁ n₂ n₃ n₄ (res_eq_natCast (by omega) 0 (by rw [hn₁]; ring))
      (res_eq_natCast (by omega) 1 (by rw [hn₂]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₃]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₄]; ring)) (by omega),
    neg_one_pow_eq_s_zpow hN0, ← zpow_add₀ h0]
  have hT₁ : 2 * ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = n₁ * (n₁ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₁
  have hT₂ : 2 * ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = n₂ * (n₂ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₂
  have hT₃ : 2 * ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = n₃ * (n₃ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₃
  have hT₄ : 2 * ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = n₄ * (n₄ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₄
  have hM : 2 * (((N : ℤ) ^ 2 - N) / 2) = (N : ℤ) ^ 2 - N := by
    have h2 := (Int.even_mul_pred_self (N : ℤ)).two_dvd
    rw [show (N : ℤ) * (N - 1) = (N : ℤ) ^ 2 - N by ring] at h2
    exact Int.mul_ediv_cancel' h2
  rw [hn₁] at hT₁
  rw [hn₂] at hT₂
  rw [hn₃] at hT₃
  rw [hn₄] at hT₄
  generalize ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = T₁ at hT₁ ⊢
  generalize ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = T₂ at hT₂ ⊢
  generalize ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = T₃ at hT₃ ⊢
  generalize ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = T₄ at hT₄ ⊢
  congr 1
  · congr 1
    refine s_zpow_eq hN0 (-((d : ℕ) : ℤ)) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
    push_cast
    rw [hn₁, hn₃]
    linear_combination hT₂ + hT₄ - hT₁ - hT₃ - hM
  · ring

/-- **The entries of Kashaev's R-matrix as quotients of quantum factorials, for
`a ≥ c ≥ d ≥ b`** (Murakami–Murakami, Proposition 4.1, fourth case), for every `N ≥ 2`:
`(R_K)^{cd}_{ab} = λ (-1)^{c+d} [N-1+b-d]! [a-b]! / ([c-d]! [a-c]!)`.
Here `f n = [n]! = [1] ⋯ [n]` with `[k] = (s^k - s^{-k})/(s - s⁻¹)`, and
`λ = s^{N²/2 - N/2 + 2 + c + d - 2b + (a-d)(c-b)} (s - s⁻¹)^{1-N} N / ([N-1]!)²`.  The source
prints the exponent of `s` in `λ` as `-N²/2 + N/2 + ⋯`, which is `(-1)^{N-1}` times this one. -/
theorem rMatrix_apply_of_le_of_le_of_le {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℂ)
    (hf : ∀ n, f n =
      ∏ k ∈ Finset.range n, (s N ^ (k + 1) - (s N)⁻¹ ^ (k + 1)) / (s N - (s N)⁻¹))
    (a b c d : Fin N) (hca : c ≤ a) (hdc : d ≤ c) (hbd : b ≤ d) :
    rMatrix N (c, d) (a, b) =
      s N ^ (((N : ℤ) ^ 2 - N) / 2 + 2 + c + d - 2 * b + ((a : ℤ) - d) * ((c : ℤ) - b)) *
            (s N - (s N)⁻¹) ^ (1 - (N : ℤ)) * N / f (N - 1) ^ 2 *
        ((-1) ^ ((c : ℕ) + d) * f (N - 1 + b - d) * f ((a : ℕ) - b) /
          (f ((c : ℕ) - d) * f ((a : ℕ) - c))) := by
  have hN0 : N ≠ 0 := by omega
  have h0 : s N ≠ 0 := exp_ne_zero _
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hd := d.2
  rw [Fin.le_def] at hca hdc hbd
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, (n : ℤ) = (b : ℤ) - a - 1 + N := ⟨N + b - a - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, (n : ℤ) = (a : ℤ) - c := ⟨a - c, by omega⟩
  obtain ⟨n₃, hn₃⟩ : ∃ n : ℕ, (n : ℤ) = (c : ℤ) - d := ⟨c - d, by omega⟩
  obtain ⟨n₄, hn₄⟩ : ∃ n : ℕ, (n : ℤ) = (d : ℤ) - b := ⟨d - b, by omega⟩
  have e1 : N - 1 + b - d = N - 1 - n₄ := by omega
  have e2 : (a : ℕ) - b = N - 1 - n₁ := by omega
  have e3 : (c : ℕ) - d = n₃ := by omega
  have e4 : (a : ℕ) - c = n₂ := by omega
  have hR : rMatrix N (c, d) (a, b) = rEntry N a b c d := rfl
  rw [e1, e2, e3, e4, lambda_mul_eq hN f hf n₄ n₁ n₃ n₂ (by omega), hR,
    rEntry_eq_prod hN0 a b c d n₁ n₂ n₃ n₄ (res_eq_natCast (by omega) 1 (by rw [hn₁]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₂]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₃]; ring))
      (res_eq_natCast (by omega) 0 (by rw [hn₄]; ring)) (by omega),
    neg_one_pow_eq_s_zpow hN0, ← zpow_add₀ h0]
  have hT₁ : 2 * ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = n₁ * (n₁ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₁
  have hT₂ : 2 * ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = n₂ * (n₂ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₂
  have hT₃ : 2 * ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = n₃ * (n₃ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₃
  have hT₄ : 2 * ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = n₄ * (n₄ + 1) := by
    exact_mod_cast two_mul_sum_range_succ n₄
  have hM : 2 * (((N : ℤ) ^ 2 - N) / 2) = (N : ℤ) ^ 2 - N := by
    have h2 := (Int.even_mul_pred_self (N : ℤ)).two_dvd
    rw [show (N : ℤ) * (N - 1) = (N : ℤ) ^ 2 - N by ring] at h2
    exact Int.mul_ediv_cancel' h2
  rw [hn₁] at hT₁
  rw [hn₂] at hT₂
  rw [hn₃] at hT₃
  rw [hn₄] at hT₄
  generalize ((∑ k ∈ Finset.range n₁, (k + 1) : ℕ) : ℤ) = T₁ at hT₁ ⊢
  generalize ((∑ k ∈ Finset.range n₂, (k + 1) : ℕ) : ℤ) = T₂ at hT₂ ⊢
  generalize ((∑ k ∈ Finset.range n₃, (k + 1) : ℕ) : ℤ) = T₃ at hT₃ ⊢
  generalize ((∑ k ∈ Finset.range n₄, (k + 1) : ℕ) : ℤ) = T₄ at hT₄ ⊢
  congr 1
  · congr 1
    refine s_zpow_eq hN0 (-((d : ℕ) : ℤ)) (mul_left_cancel₀ (two_ne_zero' ℤ) ?_)
    push_cast
    rw [hn₁, hn₃]
    linear_combination hT₂ + hT₄ - hT₁ - hT₃ - hM
  · ring

/-- The sign in Proposition 4.1 of Murakami and Murakami for even `N`, on the smallest case:
for `N = 2` and `a = b = c = d = 0`, where the quantum factorials of the fourth case are all `1`,
the entry `-1` is minus the value `s^{-N²/2 + N/2 + 2} (s - s⁻¹)^{1-N} N` of the formula with the
exponent as the source prints it. -/
theorem rMatrix_two_apply_zero :
    rMatrix 2 (0, 0) (0, 0) =
      -(s 2 ^ (-(2 : ℤ) ^ 2 / 2 + 2 / 2 + 2) * (s 2 - (s 2)⁻¹) ^ (1 - 2 : ℤ) * 2) := by
  rw [rMatrix_two_apply, s_two_eq_I]
  norm_num
  rw [← two_mul, mul_inv, mul_comm (2 : ℂ)⁻¹, ← mul_assoc, mul_inv_cancel₀ I_ne_zero]
  norm_num

section Conjugation

open Kronecker YangBaxter

/-- **Kashaev's R-matrix is conjugate to the R-matrix of the coloured Jones polynomial**
(Murakami–Murakami, Proposition 4.2), for every `N ≥ 1`: with `z = exp (-2πi/(4N))`, so that
`s = z⁻²`, and with the change of basis `V_p` at the tensor factor number `p` (a discrete Fourier
transform followed by a diagonal matrix), `R_K (V_p ⊗ V_{p+1})` is `(V_p ⊗ V_{p+1}) B₊` times
`z^{(N+1)(N-3)} = s^{-(N+1)(N-3)/2}`, where `B₊` is the braiding matrix of the coloured Jones
polynomial of colour `N` at `T = z`. -/
theorem rMatrix_mul_siteGauge {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    rMatrix N * (siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1)) =
      ((zeta N : ℂˣ) : ℂ) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) •
        ((siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1)) *
          (ColoredJones.rPlus N).map (evalAt (zeta N))) := by
  have he : IsKashaevEntry (((zeta N : ℂˣ) : ℂ) ^ (-4 : ℤ)) N (rEntry N) := by
    rw [zeta_zpow_neg_four, ← s_sq_eq_exp]
    exact isKashaevEntry_rEntry hN
  rw [show ((N : ℤ) + 1) * ((N : ℤ) - 3) = (N : ℤ) ^ 2 - 2 * N - 3 by ring]
  exact he.mul_siteGauge (isPrimitiveRoot_zeta hN) hN (rMatrix N) (fun a b c d => rfl) p

/-- The change of basis on two neighbouring tensor factors is invertible. -/
theorem kronecker_siteGauge_mul {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    (siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1)) *
      (siteGaugeInv (zeta N) N p ⊗ₖ siteGaugeInv (zeta N) N (p + 1)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, siteGauge_mul_siteGaugeInv (isPrimitiveRoot_zeta hN) hN,
    siteGauge_mul_siteGaugeInv (isPrimitiveRoot_zeta hN) hN, Matrix.one_kronecker_one]

/-- The two braiding matrices of the coloured Jones polynomial are inverse to each other at
every value of `T`. -/
theorem map_rPlus_mul_map_rMinus (N : ℕ) (z : ℂˣ) :
    (ColoredJones.rPlus N).map (evalAt z) * (ColoredJones.rMinus N).map (evalAt z) = 1 := by
  rw [← Matrix.map_mul, ColoredJones.rPlus_mul_rMinus_eq_one, Matrix.map_one _ (map_zero _)
    (map_one _)]

/-- **The inverse of Kashaev's R-matrix** is conjugate to the inverse braiding matrix of the
coloured Jones polynomial, with the inverse scalar. -/
theorem rMatrix_inv_mul_siteGauge {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    (rMatrix N)⁻¹ * (siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1)) =
      (((zeta N : ℂˣ) : ℂ) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)))⁻¹ •
        ((siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1)) *
          (ColoredJones.rMinus N).map (evalAt (zeta N))) := by
  set G := siteGauge (zeta N) N p ⊗ₖ siteGauge (zeta N) N (p + 1) with hG
  set G' := siteGaugeInv (zeta N) N p ⊗ₖ siteGaugeInv (zeta N) N (p + 1) with hG'
  set κ := ((zeta N : ℂˣ) : ℂ) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) with hκ
  have hκ0 : κ ≠ 0 := zpow_ne_zero _ (zeta N).ne_zero
  have hGG : G * G' = 1 := kronecker_siteGauge_mul hN p
  have hGG' : G' * G = 1 := mul_eq_one_comm.mp hGG
  have hR : rMatrix N = κ • (G * (ColoredJones.rPlus N).map (evalAt (zeta N)) * G') := by
    have h := rMatrix_mul_siteGauge hN p
    calc rMatrix N = rMatrix N * G * G' := by rw [mul_assoc, hGG, mul_one]
      _ = κ • (G * (ColoredJones.rPlus N).map (evalAt (zeta N)) * G') := by
          rw [h, Matrix.smul_mul]
  have hinv : (rMatrix N)⁻¹ =
      κ⁻¹ • (G * (ColoredJones.rMinus N).map (evalAt (zeta N)) * G') := by
    apply Matrix.inv_eq_right_inv
    rw [hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ0, one_smul]
    calc G * (ColoredJones.rPlus N).map (evalAt (zeta N)) * G' *
          (G * (ColoredJones.rMinus N).map (evalAt (zeta N)) * G')
        = G * ((ColoredJones.rPlus N).map (evalAt (zeta N)) * (G' * G) *
            (ColoredJones.rMinus N).map (evalAt (zeta N))) * G' := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [hGG', mul_one, map_rPlus_mul_map_rMinus, mul_one, hGG]
  rw [hinv, Matrix.smul_mul, mul_assoc, hGG', mul_one]

/-- **Kashaev's R-matrix is invertible**, for every `N ≥ 1`. -/
theorem isUnit_det_rMatrix {N : ℕ} (hN : N ≠ 0) : IsUnit (rMatrix N).det := by
  set G := siteGauge (zeta N) N 0 ⊗ₖ siteGauge (zeta N) N (0 + 1) with hG
  set G' := siteGaugeInv (zeta N) N 0 ⊗ₖ siteGaugeInv (zeta N) N (0 + 1) with hG'
  set κ := ((zeta N : ℂˣ) : ℂ) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) with hκ
  have hκ0 : κ ≠ 0 := zpow_ne_zero _ (zeta N).ne_zero
  have hGG : G * G' = 1 := kronecker_siteGauge_mul hN 0
  have hGG' : G' * G = 1 := mul_eq_one_comm.mp hGG
  have h := rMatrix_mul_siteGauge hN 0
  refine Matrix.isUnit_det_of_right_inverse
    (B := κ⁻¹ • (G * (ColoredJones.rMinus N).map (evalAt (zeta N)) * G')) ?_
  rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, h, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hκ0, one_smul, mul_assoc G, map_rPlus_mul_map_rMinus, mul_one, hGG]

/-- **The operator of a braid word for Kashaev's R-matrix is conjugate to the operator of the
word for the coloured Jones polynomial** (Murakami–Murakami, Lemma 4.8), for every `N ≥ 1`: the
tensor product of the changes of basis `V₀, …, V_{m-1}` carries one to the other, up to the
scalar `z^{(N+1)(N-3)}` to the power of the exponent sum of the word. -/
theorem wordMatrix_rMatrix_mul_siteTensor {N : ℕ} (hN : N ≠ 0) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w *
        siteTensor (fun j : Fin m => siteGauge (zeta N) N j) =
      ((zeta N : ℂˣ) : ℂ) ^ ((((N : ℤ) + 1) * ((N : ℤ) - 3)) * wordExponent w) •
        (siteTensor (fun j : Fin m => siteGauge (zeta N) N j) *
          (ColoredJones.braidMatrix N m w).map (evalAt (zeta N))) := by
  have h := wordMatrix_mul_siteTensor (rMatrix N) (rMatrix N)⁻¹
    ((((zeta N) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) : ℂˣ) : ℂ) •
      (ColoredJones.rPlus N).map (evalAt (zeta N)))
    (((((zeta N) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)))⁻¹ : ℂˣ) : ℂ) •
      (ColoredJones.rMinus N).map (evalAt (zeta N)))
    (fun j : Fin m => siteGauge (zeta N) N j)
    (fun p hp => by
      rw [Matrix.mul_smul, Units.val_zpow_eq_zpow_val]
      exact rMatrix_mul_siteGauge hN p)
    (fun p hp => by
      rw [Matrix.mul_smul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
      exact rMatrix_inv_mul_siteGauge hN p) w
  rw [h, wordMatrix_units_smul, wordMatrix_map, Matrix.mul_smul, ← zpow_mul,
    Units.val_zpow_eq_zpow_val]
  rfl

/-- The tensor product of the changes of basis is invertible. -/
theorem siteTensor_siteGauge_mul {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    siteTensor (fun j : Fin m => siteGauge (zeta N) N j) *
      siteTensor (fun j : Fin m => siteGaugeInv (zeta N) N j) = 1 := by
  rw [siteTensor_mul, ← siteTensor_one]
  congr 1
  funext j
  exact siteGauge_mul_siteGaugeInv (isPrimitiveRoot_zeta hN) hN j

/-- **The operator of a braid word for Kashaev's R-matrix depends only on the braid**: the
matrices `R_K` and `R_K⁻¹` define a representation of the braid group, for every `N ≥ 1`. -/
theorem wordMatrix_rMatrix_congr {N : ℕ} (hN : N ≠ 0) {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w = wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w' := by
  have h1 := wordMatrix_rMatrix_mul_siteTensor hN m w
  have h2 := wordMatrix_rMatrix_mul_siteTensor hN m w'
  have he : wordExponent w = wordExponent w' := ColoredJones.wordExponent_congr h
  rw [ColoredJones.braidMatrix_congr N m h, he, ← h2] at h1
  have h3 := congrArg (· * siteTensor (fun j : Fin m => siteGaugeInv (zeta N) N j)) h1
  simpa only [mul_assoc, siteTensor_siteGauge_mul hN m, mul_one] using h3

/-- **The Yang–Baxter equation for Kashaev's R-matrix** (Murakami–Murakami, Proposition 4.4),
for every `N ≥ 1`: `(R_K ⊗ 1)(1 ⊗ R_K)(R_K ⊗ 1) = (1 ⊗ R_K)(R_K ⊗ 1)(1 ⊗ R_K)` on the third
tensor power. -/
theorem rMatrix_yangBaxter {N : ℕ} (hN : N ≠ 0) :
    letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) =
      letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (0, true) *
        letterMatrix (rMatrix N) (rMatrix N)⁻¹ 3 (1, true) := by
  have hb : Braid.BraidGroup.mk 3
        (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) := by
    have e1 : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, true), (0, true)] :
        FreeGroup (Fin (3 - 1))) = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 := rfl
    have e2 : (FreeGroup.mk [((1 : Fin (3 - 1)), true), (0, true), (1, true)] :
        FreeGroup (Fin (3 - 1))) = FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 := rfl
    rw [e1, e2, map_mul, map_mul, map_mul, map_mul, Braid.BraidGroup.mk_of,
      Braid.BraidGroup.mk_of]
    exact Braid.BraidGroup.σ_braid rfl
  have h := wordMatrix_rMatrix_congr hN hb
  simpa only [wordMatrix_cons, wordMatrix_nil, mul_one, mul_assoc] using h

/-- **Kashaev's R-matrix is conjugate, up to a scalar, to the R-matrix of the coloured Jones
polynomial at a root of unity** (Murakami–Murakami, Proposition 4.2), for every `N ≥ 1`, with
nothing hidden: there is an invertible matrix `G` with `R_K = s^{-(N+1)(N-3)/2} G B₊ G⁻¹`, where
`B₊` is the braiding matrix of the coloured Jones polynomial of colour `N` at
`T = exp (-2πi/(4N))` and the scalar is written as a power of that number. -/
theorem rMatrix_conj_rPlus {N : ℕ} (hN : N ≠ 0) :
    ∃ G G' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, G * G' = 1 ∧
      rMatrix N = exp (-(2 * Real.pi * I / N / 4)) ^ (((N : ℤ) + 1) * ((N : ℤ) - 3)) •
        (G * (ColoredJones.rPlus N).map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _))) * G') := by
  have hGG := kronecker_siteGauge_mul hN 0
  refine ⟨_, _, hGG, ?_⟩
  have h := rMatrix_mul_siteGauge hN 0
  calc rMatrix N = rMatrix N * (siteGauge (zeta N) N 0 ⊗ₖ siteGauge (zeta N) N (0 + 1)) *
        (siteGaugeInv (zeta N) N 0 ⊗ₖ siteGaugeInv (zeta N) N (0 + 1)) := by
        rw [mul_assoc, hGG, mul_one]
    _ = _ := by
        rw [h, Matrix.smul_mul]
        rfl

/-- **The representations of the braid groups given by Kashaev's R-matrix and by the coloured
Jones polynomial at a root of unity are conjugate, up to a character** (Murakami–Murakami,
Lemma 4.8), for every `N ≥ 1`, with nothing hidden: one invertible matrix `A` conjugates the
operator of every braid word `w` on `m` strands for `R_K` to the operator of `w` for the
coloured Jones polynomial at `T = exp (-2πi/(4N))`, times `s^{-(N+1)(N-3)/2}` to the power of
the exponent sum of `w`. -/
theorem wordMatrix_rMatrix_conj {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    ∃ A A' : Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ, A * A' = 1 ∧
      ∀ w : List (Fin (m - 1) × Bool),
        wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w =
          exp (-(2 * Real.pi * I / N / 4)) ^
              (((N : ℤ) + 1) * ((N : ℤ) - 3) * wordExponent w) •
            (A * (ColoredJones.braidMatrix N m w).map (LaurentPolynomial.eval₂
              (Int.castRingHom ℂ)
              (Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _))) * A') := by
  have hAA := siteTensor_siteGauge_mul hN m
  refine ⟨_, _, hAA, fun w => ?_⟩
  have h := wordMatrix_rMatrix_mul_siteTensor hN m w
  calc wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w =
        wordMatrix (rMatrix N) (rMatrix N)⁻¹ m w *
          siteTensor (fun j : Fin m => siteGauge (zeta N) N j) *
          siteTensor (fun j : Fin m => siteGaugeInv (zeta N) N j) := by
        rw [mul_assoc, hAA, mul_one]
    _ = _ := by
        rw [h, Matrix.smul_mul]
        rfl

end Conjugation

end Kashaev
