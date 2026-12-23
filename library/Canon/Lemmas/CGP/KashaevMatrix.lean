/-
The braiding of the module `V_0` of the unrolled quantum group of `sl(2)` in coordinates: the
matrices of the coloured Jones state sum at a root of unity.
-/
import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RelativeModular.UnrolledKirby

/-!
# The braiding on `V_0 ⊗ V_0` and the coloured Jones state sum

At `q = exp (π i / r)`, `r ≥ 2`, the module `V_0` of the unrolled quantum group of `sl(2)` has
the basis `v_0, …, v_(r-1)` with `H v_a = (r - 1 - 2 a) v_a`, `F v_a = v_(a+1)` and
`E v_a = [a]² v_(a-1)`.  In the rescaled basis `v_a / δ_a`, `δ_a = [a]! q ^ (a²)`, the braiding
of `V_0 ⊗ V_0` has the matrix `B₊` of the state sum of Garoufalidis and Lê for the coloured
Jones polynomial of colour `r`, evaluated at `T = exp (-π i / (2 r))` (so that `v = T² = q⁻¹`),
and its inverse has the matrix `B₋`.  The element `K ^ (1 - r)` acts on `v_a` as `(-1) ^ (r - 1)`
times the entry of `K⁻¹` used in the state sum.  The diagonal entries of the matrix of a braid
word do not change under a rescaling of the basis.

## Main results

* `YangBaxter.wordMatrix_gaugeMatrix`, `YangBaxter.wordMatrix_gaugeMatrix_diag`: the matrix of a
  braid word after a rescaling of the basis.
* `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_typicalModule_zero_hom_apply_single`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_typicalModule_zero_inv_apply_single`: the
  braiding of `V_0 ⊗ V_0` and its inverse on `v_a ⊗ v_b`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.typicalModule_zero_Kinv_pow_single`: the action of
  `K ^ (1 - r)` on `v_a`.
-/

open CategoryTheory MonoidalCategory LaurentPolynomial
open scoped TensorProduct

namespace YangBaxter

variable {k : Type*} [CommRing k] {N : ℕ}

/-- The matrix of an operator on the tensor square after the basis vectors `e_a` are replaced by
`e_a / δ_a`: the entry at row `(c, d)` and column `(a, b)` is multiplied by
`δ_a δ_b / (δ_c δ_d)`. -/
def gaugeMatrix (δ : Fin N → kˣ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) k :=
  fun cd ab => (δ ab.1 : k) * (δ ab.2 : k) * ((δ cd.1)⁻¹ : kˣ) * ((δ cd.2)⁻¹ : kˣ) * R cd ab

/-- The product of the factors `δ` over the labels of a labelling of the strands. -/
def gaugeProd (δ : Fin N → kˣ) {m : ℕ} (a : Fin m → Fin N) : kˣ :=
  ∏ j, δ (a j)

/-- The matrix of a letter for the rescaled operators is the conjugate of the matrix of the
letter by the diagonal matrix of the products of the factors `δ`. -/
theorem letterMatrix_gaugeMatrix (δ : Fin N → kˣ)
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (x : Fin (m - 1) × Bool)
    (b a : Fin m → Fin N) :
    letterMatrix (gaugeMatrix δ R) (gaugeMatrix δ R') m x b a =
      ((gaugeProd δ b)⁻¹ : kˣ) * letterMatrix R R' m x b a * (gaugeProd δ a : kˣ) := by
  unfold letterMatrix
  by_cases h : ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j
  · rw [if_pos h, if_pos h]
    have hx := x.1.2
    set i : Fin m := ⟨x.1.val, by omega⟩ with hi
    set i' : Fin m := ⟨x.1.val + 1, by omega⟩ with hi'
    have hne : i' ≠ i := by
      intro h1
      rw [hi, hi', Fin.ext_iff] at h1
      simp at h1
    have hrest : ∀ c : Fin m → Fin N, gaugeProd δ c =
        δ (c i) * (δ (c i') * ∏ j ∈ (Finset.univ.erase i).erase i', δ (c j)) := by
      intro c
      unfold gaugeProd
      rw [← Finset.mul_prod_erase Finset.univ (fun j => δ (c j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => δ (c j))
          (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i'⟩)]
    have hcongr : ∏ j ∈ (Finset.univ.erase i).erase i', δ (b j) =
        ∏ j ∈ (Finset.univ.erase i).erase i', δ (a j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [h j (fun h1 => hj.2.1 (Fin.ext h1)) (fun h1 => hj.1 (Fin.ext h1))]
    have hmul : gaugeProd δ a * (δ (b i) * δ (b i')) =
        gaugeProd δ b * (δ (a i) * δ (a i')) := by
      rw [hrest a, hrest b, hcongr]
      ac_rfl
    have hkey : ((gaugeProd δ b)⁻¹ : kˣ) * gaugeProd δ a =
        δ (a i) * δ (a i') * (δ (b i))⁻¹ * (δ (b i'))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_of_mul_eq hmul, mul_inv]
      ac_rfl
    have hkey' := congrArg (fun u : kˣ => (u : k)) hkey
    simp only [Units.val_mul] at hkey'
    cases x.2 with
    | true =>
      simp only [cond_true, gaugeMatrix]
      linear_combination (R (b i, b i') (a i, a i')) * (-hkey')
    | false =>
      simp only [cond_false, gaugeMatrix]
      linear_combination (R' (b i, b i') (a i, a i')) * (-hkey')
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

/-- The matrix of a braid word for the rescaled operators is the conjugate of the matrix of the
word by the diagonal matrix of the products of the factors `δ`. -/
theorem wordMatrix_gaugeMatrix (δ : Fin N → kˣ)
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (b a : Fin m → Fin N) :
    wordMatrix (gaugeMatrix δ R) (gaugeMatrix δ R') m w b a =
      ((gaugeProd δ b)⁻¹ : kˣ) * wordMatrix R R' m w b a * (gaugeProd δ a : kˣ) := by
  induction w generalizing b a with
  | nil =>
    unfold wordMatrix
    rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      rw [if_pos rfl, mul_one, Units.inv_mul]
    · rw [if_neg h, mul_zero, zero_mul]
  | cons x w ih =>
    have h1 : ∀ S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k,
        wordMatrix S S' m (x :: w) = letterMatrix S S' m x * wordMatrix S S' m w := by
      intro S S'
      unfold wordMatrix
      rw [List.map_cons, List.prod_cons]
    rw [h1, h1, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [letterMatrix_gaugeMatrix, ih]
    have h2 : ((gaugeProd δ c : kˣ) : k) * ((gaugeProd δ c)⁻¹ : kˣ) = 1 := Units.mul_inv _
    linear_combination ((gaugeProd δ b)⁻¹ : kˣ) * letterMatrix R R' m x b c *
      wordMatrix R R' m w c a * (gaugeProd δ a : kˣ) * h2

/-- The diagonal entries of the matrix of a braid word do not change when the basis vectors are
rescaled. -/
theorem wordMatrix_gaugeMatrix_diag (δ : Fin N → kˣ)
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (a : Fin m → Fin N) :
    wordMatrix (gaugeMatrix δ R) (gaugeMatrix δ R') m w a a = wordMatrix R R' m w a a := by
  rw [wordMatrix_gaugeMatrix]
  have h2 : (((gaugeProd δ a)⁻¹ : kˣ) : k) * (gaugeProd δ a : kˣ) = 1 := Units.inv_mul _
  linear_combination wordMatrix R R' m w a a * h2

end YangBaxter

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ}

/-- The factor `δ_a = [a]! q ^ (a²)`, `[a]! = {a}! / {1} ^ a`, by which the basis vector `v_a` of
the module `V_0` is divided to match the basis of the coloured Jones state sum. -/
noncomputable def jonesGauge (r a : ℕ) : ℂ :=
  CGP.qBraceFactorial r a / CGP.qBrace r 1 ^ a * CGP.qPow r ((a : ℂ) ^ 2)

/-- The factor `δ_a` does not vanish for `a < r`. -/
theorem jonesGauge_ne_zero (hr : 2 ≤ r) {a : ℕ} (ha : a < r) : jonesGauge r a ≠ 0 := by
  unfold jonesGauge
  exact mul_ne_zero (div_ne_zero (CGP.QBraceFactorial.ne_zero ha)
    (pow_ne_zero _ (CGP.QBrace.one_ne_zero (by omega)))) (CGP.QPow.ne_zero r _)

/-! ### Values of Laurent polynomials at `T = exp (-π i / (2 r))` -/

section Eval

variable (ζ : ℂˣ) (hζ : (ζ : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (2 * r)))

include hζ

/-- The value of the monomial `T ^ n` at `T = exp (-π i / (2 r))` is `q ^ (-n / 2)`. -/
theorem eval₂_T_eq_qPow (n : ℤ) :
    eval₂ (Int.castRingHom ℂ) ζ (T n) = CGP.qPow r (-(n : ℂ) / 2) := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, hζ, ← Complex.exp_int_mul]
  unfold CGP.qPow
  congr 1
  ring

/-- The value of `{j} = v ^ j - v ^ (-j)` at `T = exp (-π i / (2 r))`, where `v = T²`, is
`-{j}` for `q = exp (π i / r)`. -/
theorem eval₂_brace_eq (j : ℤ) :
    eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.brace j) = -CGP.qBrace r j := by
  unfold ColoredJones.brace CGP.qBrace
  rw [map_sub, eval₂_T_eq_qPow ζ hζ, eval₂_T_eq_qPow ζ hζ]
  have h1 : -(((2 * j : ℤ) : ℂ)) / 2 = -(j : ℂ) := by push_cast; ring
  have h2 : -(((-(2 * j) : ℤ) : ℂ)) / 2 = (j : ℂ) := by push_cast; ring
  rw [h1, h2]
  ring

/-- The value of the falling product `{N}_k` at `T = exp (-π i / (2 r))`. -/
theorem eval₂_braceFactorial_eq (N : ℤ) (k : ℕ) :
    eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.braceFactorial N k) =
      ∏ i ∈ Finset.range k, -CGP.qBrace r ((N - i : ℤ) : ℂ) := by
  unfold ColoredJones.braceFactorial
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => eval₂_brace_eq ζ hζ _

/-- The image of the unit `v = T²` under the evaluation at `T = exp (-π i / (2 r))` is
`q⁻¹`. -/
theorem val_map_eval₂_v :
    ((Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ) ColoredJones.v : ℂˣ) : ℂ) =
      CGP.qPow r (-1) := by
  have h := eval₂_T_eq_qPow ζ hζ 2
  have h2 : -(((2 : ℤ) : ℂ)) / 2 = -1 := by push_cast; ring
  rw [h2] at h
  exact h

/-- The quantum integer `[m]` at `v = q⁻¹` is `{m} / {1}` for `q = exp (π i / r)`, `r ≥ 2`. -/
theorem qInt_map_eval₂_v (hr : 2 ≤ r) (m : ℤ) :
    qInt (Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ) ColoredJones.v) m =
      CGP.qBrace r m / CGP.qBrace r 1 := by
  have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
  have hv := val_map_eval₂_v ζ hζ
  have hne : CGP.qPow r (-1) - (CGP.qPow r (-1))⁻¹ ≠ 0 := by
    rw [← CGP.QPow.neg, neg_neg]
    intro h
    apply h1
    unfold CGP.qBrace
    linear_combination -h
  rw [qInt_eq_div _ (by rw [hv]; exact hne), hv, ← CGP.QPow.neg, neg_neg]
  have h2 : ∀ k : ℤ, CGP.qPow r (-1) ^ k = CGP.qPow r (-(k : ℂ)) := by
    intro k
    unfold CGP.qPow
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  rw [h2, h2]
  have h3 : CGP.qPow r 1 - CGP.qPow r (-1) ≠ 0 := h1
  have h4 : CGP.qPow r (-1) - CGP.qPow r 1 ≠ 0 := fun h => h3 (by linear_combination -h)
  unfold CGP.qBrace
  rw [div_eq_div_iff h4 h3, show -(((-m : ℤ) : ℂ)) = (m : ℂ) by push_cast; ring]
  ring

/-- The quantum factorial `[k]!` at `v = q⁻¹` is `{k}! / {1} ^ k`. -/
theorem qFactorial_map_eval₂_v (hr : 2 ≤ r) (k : ℕ) :
    qFactorial (Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ)
        ColoredJones.v) k =
      CGP.qBraceFactorial r k / CGP.qBrace r 1 ^ k := by
  have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
  induction k with
  | zero => simp [CGP.QBraceFactorial.zero]
  | succ k ih =>
    rw [qFactorial_succ, ih, qInt_map_eval₂_v ζ hζ hr, CGP.QBraceFactorial.succ, pow_succ]
    push_cast
    field_simp

omit hζ in
/-- `{a - n}! {a - n + 1} ⋯ {a} = {a}!` for `n ≤ a`. -/
theorem qBraceFactorial_sub_mul_prod {a n : ℕ} (hna : n ≤ a) :
    CGP.qBraceFactorial r (a - n) *
        ∏ t ∈ Finset.range n, CGP.qBrace r ((a - n + t + 1 : ℕ) : ℂ) =
      CGP.qBraceFactorial r a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega)
    rw [Finset.prod_range_succ']
    have h1 : ∀ t ∈ Finset.range n,
        CGP.qBrace r ((a - (n + 1) + (t + 1) + 1 : ℕ) : ℂ) =
          CGP.qBrace r ((a - n + t + 1 : ℕ) : ℂ) := by
      intro t _
      congr 2
      omega
    rw [Finset.prod_congr rfl h1]
    have h2 : CGP.qBraceFactorial r (a - n) =
        CGP.qBraceFactorial r (a - (n + 1)) * CGP.qBrace r ((a - (n + 1) + 0 + 1 : ℕ) : ℂ) := by
      have h3 : a - n = a - (n + 1) + 1 := by omega
      rw [h3, CGP.QBraceFactorial.succ]
      congr 2
      push_cast
      ring
    rw [← ih', h2]
    ring

/-- The value at `T = exp (-π i / (2 r))` of the building block `f₊(r, r; a, b, n)` of the
braiding operator of the coloured Jones state sum, in terms of the factorials `{j}!` at
`q = exp (π i / r)`. -/
theorem eval₂_fPlus_mul (hr : 2 ≤ r) {a b n : ℕ} (hna : n ≤ a) :
    eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.fPlus r r a b n) *
        (CGP.qBraceFactorial r n * CGP.qBraceFactorial r b * CGP.qBraceFactorial r (a - n)) =
      CGP.qPow r ((((r : ℂ) - 1 - 2 * a) * ((r : ℂ) - 1 - 2 * b) + n * ((n : ℂ) - 1)) / 2) *
        CGP.qBraceFactorial r (b + n) * CGP.qBraceFactorial r a := by
  have hr0 : r ≠ 0 := by omega
  have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
  unfold ColoredJones.fPlus
  rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, eval₂_T_eq_qPow ζ hζ,
    QuantumGroup.map_qBinomial, eval₂_braceFactorial_eq ζ hζ]
  -- the Gaussian binomial coefficient
  have hbin := qBinomial_mul_qFactorial
    (Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ) ColoredJones.v)
    (show n ≤ b + n by omega)
  rw [qFactorial_map_eval₂_v ζ hζ hr, qFactorial_map_eval₂_v ζ hζ hr,
    qFactorial_map_eval₂_v ζ hζ hr, Nat.add_sub_cancel] at hbin
  have hbin' : qBinomial
      (Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ) ColoredJones.v)
      (b + n) n * (CGP.qBraceFactorial r n * CGP.qBraceFactorial r b) =
        CGP.qBraceFactorial r (b + n) := by
    have h2 : CGP.qBrace r 1 ^ (b + n) ≠ 0 := pow_ne_zero _ h1
    have h3 : CGP.qBrace r 1 ^ n ≠ 0 := pow_ne_zero _ h1
    have h4 : CGP.qBrace r 1 ^ b ≠ 0 := pow_ne_zero _ h1
    field_simp at hbin
    rw [pow_add] at hbin
    have h5 := mul_right_cancel₀ h2 (by rw [pow_add]; linear_combination hbin :
      qBinomial
        (Units.map (eval₂ (Int.castRingHom ℂ) ζ : LaurentPolynomial ℤ →* ℂ) ColoredJones.v)
        (b + n) n * (CGP.qBraceFactorial r n * CGP.qBraceFactorial r b) *
          CGP.qBrace r 1 ^ (b + n) =
        CGP.qBraceFactorial r (b + n) * CGP.qBrace r 1 ^ (b + n))
    exact h5
  -- the falling product of brackets
  have hbr : ∀ x : ℂ, CGP.qBrace r ((r : ℂ) - x) = CGP.qBrace r x := by
    intro x
    have h2 := CGP.qBrace_sub_cast_self hr0 x
    have h3 : CGP.qBrace r ((r : ℂ) - x) = -CGP.qBrace r (x - r) := by
      unfold CGP.qBrace
      rw [show -((r : ℂ) - x) = x - r by ring, show -(x - (r : ℂ)) = r - x by ring]
      ring
    rw [h3, h2, neg_neg]
  have hprod : ∏ i ∈ Finset.range n, -CGP.qBrace r ((((r : ℤ) - 1 + n - a - i : ℤ)) : ℂ) =
      (-1) ^ n * ∏ t ∈ Finset.range n, CGP.qBrace r ((a - n + t + 1 : ℕ) : ℂ) := by
    rw [Finset.prod_neg, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hbr]
    congr 1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hna]
    push_cast
    ring
  rw [hprod]
  have hfac := qBraceFactorial_sub_mul_prod (r := r) hna
  have hsign : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hexp :
      -(((-(((r : ℤ) - 1 - 2 * a) * ((r : ℤ) - 1 - 2 * b) + n * ((n : ℤ) - 1)) : ℤ)) : ℂ) / 2 =
        (((r : ℂ) - 1 - 2 * a) * ((r : ℂ) - 1 - 2 * b) + n * ((n : ℂ) - 1)) / 2 := by
    push_cast
    ring
  rw [hexp]
  linear_combination
    CGP.qPow r ((((r : ℂ) - 1 - 2 * a) * ((r : ℂ) - 1 - 2 * b) + n * ((n : ℂ) - 1)) / 2) *
      ((-1 : ℂ) ^ n * (-1) ^ n *
        (∏ t ∈ Finset.range n, CGP.qBrace r ((a - n + t + 1 : ℕ) : ℂ)) *
          CGP.qBraceFactorial r (a - n) * hbin' +
      (-1 : ℂ) ^ n * (-1) ^ n * CGP.qBraceFactorial r (b + n) * hfac +
      CGP.qBraceFactorial r (b + n) * CGP.qBraceFactorial r a * hsign)

omit hζ in
/-- On the module `V_0` the coefficient of `E` is `c_i = {i}² / {1}²`. -/
theorem hwCoeff_zero_add_cast_sub_one (hr0 : r ≠ 0) (i : ℕ) :
    hwCoeff r ((0 : ℂ) + r - 1) i = CGP.qBrace r i ^ 2 / CGP.qBrace r 1 ^ 2 := by
  unfold hwCoeff
  have h2 := CGP.qBrace_sub_cast_self hr0 (i : ℂ)
  have h3 : CGP.qBrace r ((0 : ℂ) + r - 1 + 1 - i) = -CGP.qBrace r ((i : ℂ) - r) := by
    unfold CGP.qBrace
    rw [show -((0 : ℂ) + r - 1 + 1 - i) = (i : ℂ) - r by ring,
      show -((i : ℂ) - (r : ℂ)) = (0 : ℂ) + r - 1 + 1 - i by ring]
    ring
  rw [h3, h2, neg_neg, ← sq]

omit hζ in
/-- The coefficient of `F ^ n v_b ⊗ E ^ n v_(d+n)` in the R-matrix on `V_0 ⊗ V_0`, without its
Cartan factor, in terms of the factorials `{j}!`. -/
theorem rCoeff_mul_prod_hwCoeff_mul (hr : 2 ≤ r) {d n : ℕ} (hnr : n < r) :
    rCoeff r n * (∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1)) *
        (CGP.qBraceFactorial r n * CGP.qBraceFactorial r d ^ 2) =
      CGP.qPow r (n * ((n : ℂ) - 1) / 2) * CGP.qBraceFactorial r (d + n) ^ 2 := by
  have hr0 : r ≠ 0 := by omega
  have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
  have hN := CGP.QBraceFactorial.ne_zero hnr
  have hfac := qBraceFactorial_sub_mul_prod (r := r) (show n ≤ d + n by omega)
  rw [Nat.add_sub_cancel] at hfac
  have hprod : ∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1) =
      (∏ t ∈ Finset.range n, CGP.qBrace r ((d + t + 1 : ℕ) : ℂ)) ^ 2 /
        CGP.qBrace r 1 ^ (2 * n) := by
    rw [Finset.prod_congr rfl fun t _ => hwCoeff_zero_add_cast_sub_one hr0 (d + t + 1),
      Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hprod]
  unfold rCoeff
  have h2 : CGP.qBrace r 1 ^ (2 * n) ≠ 0 := pow_ne_zero _ h1
  field_simp
  linear_combination
    CGP.qPow r (n * ((n : ℂ) - 1) / 2) *
      (CGP.qBraceFactorial r d * (∏ t ∈ Finset.range n, CGP.qBrace r ((d + t + 1 : ℕ) : ℂ)) +
        CGP.qBraceFactorial r (d + n)) * hfac

/-- The coefficient of `v_(b+n) ⊗ v_d` in the braiding of `v_(d+n) ⊗ v_b` on `V_0 ⊗ V_0` is the
value at `T = exp (-π i / (2 r))` of the building block `f₊(r, r; d + n, b, n)` of the coloured
Jones state sum, up to the factors `δ`. -/
theorem rCoeff_mul_qPow_mul_prod_hwCoeff_eq (hr : 2 ≤ r) {b d n : ℕ} (hdn : d + n < r)
    (hbn : b + n < r) :
    rCoeff r n *
        CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) + 2 * n) *
          (((r : ℂ) - 1 - 2 * (b : ℂ)) - 2 * n) / 2) *
        ∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1) =
      jonesGauge r (d + n) * jonesGauge r b / (jonesGauge r (b + n) * jonesGauge r d) *
        eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.fPlus r r (d + n) b n) := by
  have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
  have hN := CGP.QBraceFactorial.ne_zero (show n < r by omega)
  have hB := CGP.QBraceFactorial.ne_zero (show b < r by omega)
  have hD := CGP.QBraceFactorial.ne_zero (show d < r by omega)
  have hC := CGP.QBraceFactorial.ne_zero hbn
  have hA := CGP.QBraceFactorial.ne_zero hdn
  have hx := eval₂_fPlus_mul ζ hζ hr (a := d + n) (b := b) (n := n) (by omega)
  rw [Nat.add_sub_cancel] at hx
  have hy := rCoeff_mul_prod_hwCoeff_mul hr (d := d) (n := n) (by omega)
  have hq : CGP.qPow r (n * ((n : ℂ) - 1) / 2) *
        CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) + 2 * n) *
          (((r : ℂ) - 1 - 2 * (b : ℂ)) - 2 * n) / 2) *
        CGP.qPow r (((b + n : ℕ) : ℂ) ^ 2) * CGP.qPow r ((d : ℂ) ^ 2) =
      CGP.qPow r (((d + n : ℕ) : ℂ) ^ 2) * CGP.qPow r ((b : ℂ) ^ 2) *
        CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) * ((r : ℂ) - 1 - 2 * b) +
          n * ((n : ℂ) - 1)) / 2) := by
    rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
    apply CGP.QPow.congr
    push_cast
    ring
  have hxe : eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.fPlus r r (d + n) b n) =
      CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) * ((r : ℂ) - 1 - 2 * b) +
          n * ((n : ℂ) - 1)) / 2) * CGP.qBraceFactorial r (b + n) *
        CGP.qBraceFactorial r (d + n) /
        (CGP.qBraceFactorial r n * CGP.qBraceFactorial r b * CGP.qBraceFactorial r d) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN hB) hD)]
    exact hx
  have hye : rCoeff r n * (∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1)) =
      CGP.qPow r (n * ((n : ℂ) - 1) / 2) * CGP.qBraceFactorial r (d + n) ^ 2 /
        (CGP.qBraceFactorial r n * CGP.qBraceFactorial r d ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hN (pow_ne_zero _ hD))]
    exact hy
  have hgoal : rCoeff r n *
        CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) + 2 * n) *
          (((r : ℂ) - 1 - 2 * (b : ℂ)) - 2 * n) / 2) *
        ∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1) =
      rCoeff r n * (∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) (d + t + 1)) *
        CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) + 2 * n) *
          (((r : ℂ) - 1 - 2 * (b : ℂ)) - 2 * n) / 2) := by ring
  rw [hgoal, hye, hxe]
  unfold jonesGauge
  have hQ1 := CGP.QPow.ne_zero r (((b + n : ℕ) : ℂ) ^ 2)
  have hQ2 := CGP.QPow.ne_zero r ((d : ℂ) ^ 2)
  have hs1 : CGP.qBrace r 1 ^ (d + n) ≠ 0 := pow_ne_zero _ h1
  have hs2 : CGP.qBrace r 1 ^ b ≠ 0 := pow_ne_zero _ h1
  have hs3 : CGP.qBrace r 1 ^ (b + n) ≠ 0 := pow_ne_zero _ h1
  have hs4 : CGP.qBrace r 1 ^ d ≠ 0 := pow_ne_zero _ h1
  generalize CGP.qPow r (n * ((n : ℂ) - 1) / 2) = P0 at hq ⊢
  generalize CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) + 2 * n) *
    (((r : ℂ) - 1 - 2 * (b : ℂ)) - 2 * n) / 2) = P2 at hq ⊢
  generalize CGP.qPow r (((b + n : ℕ) : ℂ) ^ 2) = Qc at hq hQ1 ⊢
  generalize CGP.qPow r ((d : ℂ) ^ 2) = Qd at hq hQ2 ⊢
  generalize CGP.qPow r (((d + n : ℕ) : ℂ) ^ 2) = Qa at hq ⊢
  generalize CGP.qPow r ((b : ℂ) ^ 2) = Qb at hq ⊢
  generalize CGP.qPow r ((((r : ℂ) - 1 - 2 * ((d + n : ℕ) : ℂ)) * ((r : ℂ) - 1 - 2 * b) +
    n * ((n : ℂ) - 1)) / 2) = P1 at hq ⊢
  field_simp
  linear_combination CGP.qBrace r 1 ^ (d + n) * CGP.qBrace r 1 ^ b * hq

omit hζ in
/-- A vector of `ℂ ^ r` is the sum of its coordinates times the standard basis vectors. -/
theorem pi_eq_sum_smul_single (w : Fin r → ℂ) :
    w = ∑ c, w c • (Pi.single c 1 : Fin r → ℂ) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    simp [hci.symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable [NeZero r]

omit hζ [NeZero r] in
/-- The coordinates of `F ^ n v_b` in the module `V_0`. -/
theorem typicalModule_zero_F_pow_single_apply (n : ℕ) (b c : Fin r) :
    (((typicalModule r 0).obj.ρ F ^ n) (Pi.single b 1 : Fin r → ℂ)) c =
      if (b : ℕ) + n = c then 1 else 0 := by
  have hc := hwCoeff_cast_self r ((0 : ℂ) + r - 1)
  change (((highestWeightRep r r ((0 : ℂ) + r - 1) hc).ρ F ^ n) (Pi.single b 1)) c = _
  rw [highestWeightRep_F_pow_apply]
  by_cases h : n ≤ (c : ℕ)
  · rw [if_pos h, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    constructor <;> intro h1 <;> simp only at h1 ⊢ <;> omega
  · rw [if_neg h, if_neg (by omega)]

omit hζ [NeZero r] in
/-- The coordinates of `E ^ n v_a` in the module `V_0`. -/
theorem typicalModule_zero_E_pow_single_apply (n : ℕ) (a d : Fin r) :
    (((typicalModule r 0).obj.ρ E ^ n) (Pi.single a 1 : Fin r → ℂ)) d =
      if (d : ℕ) + n = a then
        ∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) ((d : ℕ) + t + 1) else 0 := by
  have hc := hwCoeff_cast_self r ((0 : ℂ) + r - 1)
  change (((highestWeightRep r r ((0 : ℂ) + r - 1) hc).ρ E ^ n) (Pi.single a 1)) d = _
  rw [highestWeightRep_E_pow_apply]
  by_cases h : (d : ℕ) + n < r
  · rw [dif_pos h, Pi.single_apply]
    by_cases h1 : (d : ℕ) + n = a
    · rw [if_pos h1, if_pos (Fin.ext h1), mul_one]
    · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [← h2])), mul_zero]
  · rw [dif_neg h, if_neg (by have := a.2; omega)]

/-- The braiding of `V_0 ⊗ V_0` in the basis `v_a ⊗ v_b`: its matrix is the value at
`T = exp (-π i / (2 r))` of the matrix `B₊` of the coloured Jones state sum for the colour `r`,
conjugated by the diagonal matrix of the factors `δ_a δ_b`. -/
theorem braiding_typicalModule_zero_hom_apply_single (hr : 2 ≤ r) (a b : Fin r) :
    (β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1
        ((Pi.single a 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin r → ℂ)) =
      ∑ c : Fin r, ∑ d : Fin r,
        (jonesGauge r a * jonesGauge r b / (jonesGauge r c * jonesGauge r d) *
          eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rPlus r (c, d) (a, b))) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
  have hc := hwCoeff_cast_self r ((0 : ℂ) + r - 1)
  have hH : ∀ j : Fin r, (typicalModule r 0).obj.ρ H (Pi.single j 1 : Fin r → ℂ) =
      ((r : ℂ) - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := by
    intro j
    have h := highestWeightRep_H_single hc j
    rw [show (r : ℂ) - 1 - 2 * (j : ℕ) = (0 : ℂ) + r - 1 - 2 * (j : ℕ) by ring]
    exact h
  rw [braiding_apply_tmul (hH a) (hH b)]
  have hterm : ∀ n ∈ Finset.range r,
      (rCoeff r n * CGP.qPow r (((r : ℂ) - 1 - 2 * (a : ℕ) + 2 * n) *
          ((r : ℂ) - 1 - 2 * (b : ℕ) - 2 * n) / 2)) •
        ((((typicalModule r 0).obj.ρ F ^ n) (Pi.single b 1 : Fin r → ℂ)) ⊗ₜ[ℂ]
          (((typicalModule r 0).obj.ρ E ^ n) (Pi.single a 1 : Fin r → ℂ))) =
      ∑ c : Fin r, ∑ d : Fin r,
        (rCoeff r n * CGP.qPow r (((r : ℂ) - 1 - 2 * (a : ℕ) + 2 * n) *
            ((r : ℂ) - 1 - 2 * (b : ℕ) - 2 * n) / 2) *
          ((if (b : ℕ) + n = c then (1 : ℂ) else 0) *
            (if (d : ℕ) + n = a then
              ∏ t ∈ Finset.range n, hwCoeff r ((0 : ℂ) + r - 1) ((d : ℕ) + t + 1) else 0))) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
    intro n _
    conv_lhs =>
      rw [pi_eq_sum_smul_single (((typicalModule r 0).obj.ρ F ^ n) (Pi.single b 1 : Fin r → ℂ)),
        pi_eq_sum_smul_single (((typicalModule r 0).obj.ρ E ^ n) (Pi.single a 1 : Fin r → ℂ))]
    rw [TensorProduct.sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [TensorProduct.smul_tmul_smul, smul_smul, typicalModule_zero_F_pow_single_apply,
      typicalModule_zero_E_pow_single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hR : ColoredJones.rPlus r (c, d) (a, b) =
      if (b : ℕ) ≤ c ∧ (c : ℕ) + d = a + b then ColoredJones.fPlus r r a b ((c : ℕ) - b)
      else 0 := rfl
  rw [hR]
  by_cases hcase : (b : ℕ) ≤ c ∧ (c : ℕ) + d = a + b
  · rw [if_pos hcase, Finset.sum_eq_single ((c : ℕ) - b)]
    · obtain ⟨n, hn⟩ : ∃ n, (c : ℕ) = b + n := ⟨c - b, by omega⟩
      have ha : (a : ℕ) = d + n := by omega
      rw [hn, ha, Nat.add_sub_cancel_left, if_pos rfl, if_pos rfl, one_mul]
      have hdn : (d : ℕ) + n < r := by have := a.2; omega
      have hbn : (b : ℕ) + n < r := by have := c.2; omega
      exact rCoeff_mul_qPow_mul_prod_hwCoeff_eq ζ hζ hr hdn hbn
    · intro n _ hne
      rw [if_neg (by omega), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by have := c.2; omega)) h
  · rw [if_neg hcase, map_zero, mul_zero]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases h1 : (b : ℕ) + n = c
    · rw [if_pos h1, if_neg (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, zero_mul, mul_zero]

omit [NeZero r] in
/-- The element `K ^ (1 - r)`, through which the strands of a diagram of weight modules are
closed, acts on the basis vector `v_a` of `V_0` by `(-1) ^ (r - 1)` times the value at
`T = exp (-π i / (2 r))` of the entry `v ^ (-(r - 1 - 2 a))` of `K⁻¹` in the coloured Jones state
sum. -/
theorem typicalModule_zero_Kinv_pow_single (hr : 2 ≤ r) (a : Fin r) :
    ((typicalModule r 0).obj.ρ Kinv ^ (r - 1)) (Pi.single a 1 : Fin r → ℂ) =
      ((-1) ^ (r - 1) *
        eval₂ (Int.castRingHom ℂ) ζ (T (-(2 * ((r : ℤ) - 1 - 2 * (a : ℕ)))))) •
        (Pi.single a 1 : Fin r → ℂ) := by
  have hr0 : r ≠ 0 := by omega
  have hc := hwCoeff_cast_self r ((0 : ℂ) + r - 1)
  funext i
  change (((highestWeightRep r r ((0 : ℂ) + r - 1) hc).ρ Kinv ^ (r - 1)) (Pi.single a 1)) i = _
  rw [highestWeightRep_Kinv_pow_apply, Pi.smul_apply, smul_eq_mul, eval₂_T_eq_qPow ζ hζ]
  by_cases hia : i = a
  · subst hia
    rw [Pi.single_eq_same, mul_one, mul_one]
    have h1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h2 : (-1 : ℂ) ^ (r - 1) = CGP.qPow r (((r - 1 : ℕ) : ℂ) * r) := by
      rw [CGP.QPow.natCast_mul, CGP.qPow_cast_self hr0]
    have h3 : CGP.qPow r ((((i : ℕ) : ℤ) - ((r : ℤ) - 1) : ℤ) * (2 * (r : ℂ))) = 1 := by
      rw [CGP.QPow.eq_one_iff hr0]
      exact ⟨_, rfl⟩
    have key : CGP.qPow r (-(((0 : ℂ) + r - 1 - 2 * ((i : ℕ) : ℂ)) * ((r - 1 : ℕ) : ℂ))) =
        CGP.qPow r (((r - 1 : ℕ) : ℂ) * r) *
          CGP.qPow r (-(((-(2 * ((r : ℤ) - 1 - 2 * ((i : ℕ) : ℤ))) : ℤ)) : ℂ) / 2) *
          CGP.qPow r ((((i : ℕ) : ℤ) - ((r : ℤ) - 1) : ℤ) * (2 * (r : ℂ))) := by
      rw [← CGP.QPow.add, ← CGP.QPow.add]
      apply CGP.QPow.congr
      rw [h1]
      push_cast
      ring
    rw [key, h3, mul_one, ← h2]
  · rw [Pi.single_eq_of_ne hia, mul_zero, mul_zero]

/-- The inverse of the braiding of `V_0 ⊗ V_0` in the basis `v_a ⊗ v_b`: its matrix is the value
at `T = exp (-π i / (2 r))` of the matrix `B₋` of the coloured Jones state sum for the colour
`r`, conjugated by the diagonal matrix of the factors `δ_a δ_b`. -/
theorem braiding_typicalModule_zero_inv_apply_single (hr : 2 ≤ r) (a b : Fin r) :
    (β_ (typicalModule r 0) (typicalModule r 0)).inv.hom.1
        ((Pi.single a 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin r → ℂ)) =
      ∑ c : Fin r, ∑ d : Fin r,
        (jonesGauge r a * jonesGauge r b / (jonesGauge r c * jonesGauge r d) *
          eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r (c, d) (a, b))) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
  -- notation for pairs of labels
  set E : Fin r × Fin r → (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ) := fun p =>
    (Pi.single p.1 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 1 : Fin r → ℂ) with hE
  set g : Fin r × Fin r → ℂ := fun p => jonesGauge r p.1 * jonesGauge r p.2 with hg
  have hg0 : ∀ p, g p ≠ 0 := fun p =>
    mul_ne_zero (jonesGauge_ne_zero hr p.1.2) (jonesGauge_ne_zero hr p.2.2)
  have hB : ∀ s : Fin r × Fin r,
      (β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1 (E s) =
        ∑ t : Fin r × Fin r,
          (g s / g t * eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rPlus r t s)) • E t := by
    intro s
    rw [Fintype.sum_prod_type]
    exact braiding_typicalModule_zero_hom_apply_single ζ hζ hr s.1 s.2
  have hgoal : ∑ c : Fin r, ∑ d : Fin r,
        (jonesGauge r a * jonesGauge r b / (jonesGauge r c * jonesGauge r d) *
          eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r (c, d) (a, b))) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) =
      ∑ p : Fin r × Fin r,
        (g (a, b) / g p * eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b))) • E p := by
    rw [Fintype.sum_prod_type]
  rw [hgoal]
  have hS : (β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1
      (∑ p : Fin r × Fin r,
        (g (a, b) / g p * eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b))) • E p) =
      E (a, b) := by
    rw [map_sum]
    have h1 : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin r)),
        (β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1
          ((g (a, b) / g p * eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b))) •
            E p) =
        ∑ t : Fin r × Fin r,
          (g (a, b) / g t * (eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rPlus r t p) *
            eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b)))) • E t := by
      intro p _
      rw [map_smul, hB, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul]
      congr 1
      have := hg0 p
      have := hg0 t
      field_simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ t ∈ (Finset.univ : Finset (Fin r × Fin r)),
        ∑ p : Fin r × Fin r,
          (g (a, b) / g t * (eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rPlus r t p) *
            eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b)))) • E t =
        (if t = (a, b) then (1 : ℂ) else 0) • E t := by
      intro t _
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      congr 1
      have h3 : ∑ p : Fin r × Fin r, eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rPlus r t p) *
          eval₂ (Int.castRingHom ℂ) ζ (ColoredJones.rMinus r p (a, b)) =
          eval₂ (Int.castRingHom ℂ) ζ
            ((ColoredJones.rPlus r * ColoredJones.rMinus r) t (a, b)) := by
        rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => (map_mul _ _ _).symm
      rw [h3, ColoredJones.rPlus_mul_rMinus_eq_one, Matrix.one_apply]
      by_cases ht : t = (a, b)
      · rw [if_pos ht, if_pos ht, map_one, mul_one, ht, div_self (hg0 _)]
      · rw [if_neg ht, if_neg ht, map_zero, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_eq_single (a, b)]
    · rw [if_pos rfl, one_smul]
    · intro t _ ht
      rw [if_neg ht, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hinv : ∀ x : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ),
      (β_ (typicalModule r 0) (typicalModule r 0)).inv.hom.1
        ((β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1 x) = x := by
    intro x
    change ((β_ (typicalModule r 0) (typicalModule r 0)).hom ≫
      (β_ (typicalModule r 0) (typicalModule r 0)).inv).hom.1 x = x
    rw [Iso.hom_inv_id]
    rfl
  have hE' : (Pi.single a 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin r → ℂ) = E (a, b) := rfl
  rw [hE', ← hS, hinv]

end Eval

/-! ### The matrices of the braiding as rescaled matrices of the state sum -/

/-- The factors `δ_a`, `a < r`, as units. -/
noncomputable def jonesGaugeUnit (hr : 2 ≤ r) (a : Fin r) : ℂˣ :=
  Units.mk0 (jonesGauge r a) (jonesGauge_ne_zero hr a.2)

variable [NeZero r] (ζ : ℂˣ) (hζ : (ζ : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (2 * r)))

include hζ

/-- The braiding of `V_0 ⊗ V_0` in the basis `v_a ⊗ v_b` has the matrix
`YangBaxter.gaugeMatrix δ B₊(ζ)`, where `B₊(ζ)` is the matrix `B₊` of the coloured Jones state
sum for the colour `r` at `T = ζ = exp (-π i / (2 r))`. -/
theorem braiding_typicalModule_zero_hom_apply_single_eq_gaugeMatrix (hr : 2 ≤ r) (a b : Fin r) :
    (β_ (typicalModule r 0) (typicalModule r 0)).hom.hom.1
        ((Pi.single a 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin r → ℂ)) =
      ∑ c : Fin r, ∑ d : Fin r,
        YangBaxter.gaugeMatrix (jonesGaugeUnit hr)
          ((ColoredJones.rPlus r).map (eval₂ (Int.castRingHom ℂ) ζ)) (c, d) (a, b) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
  rw [braiding_typicalModule_zero_hom_apply_single ζ hζ hr]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  unfold YangBaxter.gaugeMatrix jonesGaugeUnit
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val, Matrix.map_apply]
  have hc := jonesGauge_ne_zero hr c.2
  have hd := jonesGauge_ne_zero hr d.2
  field_simp

/-- The inverse braiding of `V_0 ⊗ V_0` in the basis `v_a ⊗ v_b` has the matrix
`YangBaxter.gaugeMatrix δ B₋(ζ)`, where `B₋(ζ)` is the matrix `B₋` of the coloured Jones state
sum for the colour `r` at `T = ζ = exp (-π i / (2 r))`. -/
theorem braiding_typicalModule_zero_inv_apply_single_eq_gaugeMatrix (hr : 2 ≤ r) (a b : Fin r) :
    (β_ (typicalModule r 0) (typicalModule r 0)).inv.hom.1
        ((Pi.single a 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin r → ℂ)) =
      ∑ c : Fin r, ∑ d : Fin r,
        YangBaxter.gaugeMatrix (jonesGaugeUnit hr)
          ((ColoredJones.rMinus r).map (eval₂ (Int.castRingHom ℂ) ζ)) (c, d) (a, b) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
  rw [braiding_typicalModule_zero_inv_apply_single ζ hζ hr]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  unfold YangBaxter.gaugeMatrix jonesGaugeUnit
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val, Matrix.map_apply]
  have hc := jonesGauge_ne_zero hr c.2
  have hd := jonesGauge_ne_zero hr d.2
  field_simp

end QuantumGroup.UnrolledSl2.WeightModuleB

