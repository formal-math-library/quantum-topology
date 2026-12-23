import Canon.Topology.Knot.ColoredJones.Murakami
import Canon.Lemmas.ColoredJones.MurakamiRMatrix
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.CGP.KashaevMatrix
import Canon.Lemmas.YangBaxter.ColoredJones

/-!
# The polynomial of the R-matrix of Murakami and the state sum of Garoufalidis and Lê

The coloured Jones polynomial `ColoredJones.coloredJonesPolynomial` is built from the R-matrix of
Murakami, with a formal fourth root `r` of `q`; the polynomial `ColoredJones.normalized` is built
from the braiding operators of Garoufalidis and Lê, with the Laurent variable `T`.  In the basis
`g_x e_x`, `g_x = {x}! {N - 1 - x}! T^{-x²}`, the R-matrix of Murakami is the inverse braiding
operator, so that a braid word has the same diagonal entries for both up to the exchange of the
generators with their inverses.  Hence the two polynomials of a word agree up to the substitution
`T ↦ r⁻¹`.

## Main results

* `ColoredJones.murakamiRMatrix_eq_gaugeMatrix`, `ColoredJones.inv_murakamiRMatrix_eq_gaugeMatrix`:
  the R-matrix of Murakami and its inverse are the values at `T = r` of the inverse braiding
  operator and of the braiding operator, in the rescaled basis.
* `ColoredJones.murakamiWordMatrix_apply_self`: the diagonal entries of the matrix of a word.
* `ColoredJones.coloredJonesPolynomial_eq_eval₂_normalized`: the polynomial of a word is the value
  at `T = r⁻¹` of the normalised polynomial of the word.
-/

open LaurentPolynomial

namespace YangBaxter

variable {k : Type*} [CommRing k] {N : ℕ}

/-- Rescaling the basis is compatible with the product of operators on the tensor square. -/
theorem gaugeMatrix_mul (δ : Fin N → kˣ) (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    gaugeMatrix δ A * gaugeMatrix δ B = gaugeMatrix δ (A * B) := by
  ext cd ab
  simp only [Matrix.mul_apply, gaugeMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ef _ => ?_
  have h : ((δ ef.1 : kˣ) : k) * ((δ ef.1)⁻¹ : kˣ) *
      (((δ ef.2 : kˣ) : k) * ((δ ef.2)⁻¹ : kˣ)) = 1 := by
    rw [Units.mul_inv, Units.mul_inv, mul_one]
  linear_combination ((δ ab.1 : k) * (δ ab.2 : k) * ((δ cd.1)⁻¹ : kˣ) * ((δ cd.2)⁻¹ : kˣ) *
    A cd ef * B ef ab) * h

/-- Rescaling the basis does not change the identity of the tensor square. -/
theorem gaugeMatrix_one (δ : Fin N → kˣ) :
    gaugeMatrix δ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) k) = 1 := by
  ext cd ab
  rw [gaugeMatrix, Matrix.one_apply]
  split_ifs with h
  · subst h
    have h : ((δ cd.1 : kˣ) : k) * ((δ cd.1)⁻¹ : kˣ) *
        (((δ cd.2 : kˣ) : k) * ((δ cd.2)⁻¹ : kˣ)) = 1 := by
      rw [Units.mul_inv, Units.mul_inv, mul_one]
    linear_combination h
  · rw [mul_zero]

end YangBaxter

namespace ColoredJones

variable {K : Type*} [Field K]

/-- The value at `T = r` of the element `{n} = vⁿ - v⁻ⁿ` of `ℤ[T;T⁻¹]` is the element `{n}` of
the field for the unit `r`. -/
theorem eval₂_brace (r : Kˣ) (n : ℤ) :
    eval₂ (Int.castRingHom K) r (brace n) = murakamiBracket r n := by
  rw [brace, murakamiBracket, map_sub, eval₂_T, eval₂_T]

/-- The value at `T = r` of the product `{x} {x - 1} ⋯ {1}` of `ℤ[T;T⁻¹]` is the product `{x}!`
of the field for the unit `r`. -/
theorem eval₂_braceFactorial_self (r : Kˣ) (x : ℕ) :
    eval₂ (Int.castRingHom K) r (braceFactorial (x : ℤ) x) = murakamiBracketFactorial r x := by
  rw [braceFactorial, murakamiBracketFactorial, map_prod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [eval₂_brace]
  congr 1
  push_cast [Nat.cast_sub (show j ≤ x - 1 by omega), Nat.cast_sub (show 1 ≤ x by omega)]
  ring

/-- The products `{x}!` for `x < N` do not vanish when the elements `{1}, …, {N - 1}` do not. -/
theorem murakamiBracketFactorial_ne_zero {r : Kˣ} {N : ℕ}
    (hr : ∀ j : ℕ, 1 ≤ j → j < N → murakamiBracket r j ≠ 0) {x : ℕ} (hx : x < N) :
    murakamiBracketFactorial r x ≠ 0 := by
  rw [murakamiBracketFactorial, Finset.prod_ne_zero_iff]
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact_mod_cast hr (j + 1) (by omega) (by omega)

/-- The value at `T = r` of the factor `g_x = {x}! {N - 1 - x}! T^{-x²}` of the change of
basis. -/
theorem eval₂_murakamiGauge (r : Kˣ) (N x : ℕ) :
    eval₂ (Int.castRingHom K) r (murakamiGauge N x) =
      murakamiBracketFactorial r x * murakamiBracketFactorial r (N - 1 - x) *
        ((r ^ (-((x : ℤ) ^ 2)) : Kˣ) : K) := by
  rw [murakamiGauge, map_mul, map_mul, eval₂_braceFactorial_self, eval₂_braceFactorial_self,
    eval₂_T]

/-- The value at `T = r` of the factor `g_x` of the change of basis, as a unit of the field: it
does not vanish for `x < N` when the elements `{1}, …, {N - 1}` do not. -/
noncomputable def murakamiGaugeUnit (r : Kˣ) (N : ℕ)
    (hr : ∀ j : ℕ, 1 ≤ j → j < N → murakamiBracket r j ≠ 0) (x : Fin N) : Kˣ :=
  Units.mk0 (eval₂ (Int.castRingHom K) r (murakamiGauge N x)) <| by
    rw [eval₂_murakamiGauge]
    exact mul_ne_zero (mul_ne_zero (murakamiBracketFactorial_ne_zero hr x.isLt)
      (murakamiBracketFactorial_ne_zero hr (by have := x.isLt; omega))) (Units.ne_zero _)

/-- **The R-matrix of Murakami is the inverse braiding operator in the rescaled basis**: for a
unit `r` of a field for which the elements `{1}, …, {N - 1}` do not vanish, the R-matrix is the
value at `T = r` of the matrix `B₋(N, N)`, with the basis vectors `e_x` divided by the values of
the factors `g_x`. -/
theorem murakamiRMatrix_eq_gaugeMatrix (r : Kˣ) (N : ℕ)
    (hr : ∀ j : ℕ, 1 ≤ j → j < N → murakamiBracket r j ≠ 0) :
    murakamiRMatrix r N = YangBaxter.gaugeMatrix (murakamiGaugeUnit r N hr)
      ((rMinus N).map (eval₂ (Int.castRingHom K) r)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [YangBaxter.gaugeMatrix, Matrix.map_apply, murakamiRMatrix, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, (l : ℕ) = i + m := ⟨l - i, by omega⟩
    have hjm : (j : ℕ) = k + m := by omega
    have key := congrArg (eval₂ (Int.castRingHom K) r) (murakamiGauge_mul_rMinus N i j k l m hm hjm)
    simp only [map_mul, eval₂_braceFactorial_self, eval₂_T] at key
    have hFi := murakamiBracketFactorial_ne_zero hr hi
    have hFm := murakamiBracketFactorial_ne_zero hr (show m < N by omega)
    have hFj := murakamiBracketFactorial_ne_zero hr (show N - 1 - (j : ℕ) < N by omega)
    have hE : (r ^ ((2 * ((i : ℕ) : ℤ) - (N : ℤ) + 1) * (2 * ((j : ℕ) : ℤ) - (N : ℤ) + 1) -
        2 * (((l : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) -
        (((l : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (((l : ℕ) : ℤ) - ((i : ℕ) : ℤ) + 1)) : Kˣ) =
        r ^ ((2 * ((i : ℕ) : ℤ) - ((N : ℤ) - 1)) * (2 * ((j : ℕ) : ℤ) - ((N : ℤ) - 1)) -
          2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1)) := by
      congr 1
      push_cast [hm]
      ring
    have hlm : (l : ℕ) - (i : ℕ) = m := by omega
    rw [hE, hlm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero hFi hFm) hFj)]
    have hgi : (((murakamiGaugeUnit r N hr i)⁻¹ : Kˣ) : K) *
        eval₂ (Int.castRingHom K) r (murakamiGauge N i) = 1 :=
      Units.inv_mul (murakamiGaugeUnit r N hr i)
    have hgj : (((murakamiGaugeUnit r N hr j)⁻¹ : Kˣ) : K) *
        eval₂ (Int.castRingHom K) r (murakamiGauge N j) = 1 :=
      Units.inv_mul (murakamiGaugeUnit r N hr j)
    have hgij : (((murakamiGaugeUnit r N hr i)⁻¹ : Kˣ) : K) *
        eval₂ (Int.castRingHom K) r (murakamiGauge N i) *
        ((((murakamiGaugeUnit r N hr j)⁻¹ : Kˣ) : K) *
          eval₂ (Int.castRingHom K) r (murakamiGauge N j)) = 1 := by
      rw [hgi, hgj, mul_one]
    change _ = eval₂ (Int.castRingHom K) r (murakamiGauge N k) *
      eval₂ (Int.castRingHom K) r (murakamiGauge N l) * _ * _ * _ * _
    linear_combination
      (-((((murakamiGaugeUnit r N hr i)⁻¹ : Kˣ) : K) *
        (((murakamiGaugeUnit r N hr j)⁻¹ : Kˣ) : K))) * key +
      (-(murakamiBracketFactorial r l * murakamiBracketFactorial r (N - 1 - k) *
        ((r ^ ((2 * ((i : ℕ) : ℤ) - ((N : ℤ) - 1)) * (2 * ((j : ℕ) : ℤ) - ((N : ℤ) - 1)) -
          2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1)) : Kˣ) : K))) *
        hgij
  · rw [rMinus_eq_zero_of_forall_not N i j k l
      (by rintro m ⟨h1, h2⟩; exact h ⟨by omega, by omega⟩), map_zero, mul_zero]

/-- **The inverse of the R-matrix of Murakami is the braiding operator in the rescaled basis**:
the value at `T = r` of the matrix `B₊(N, N)`, with the basis vectors `e_x` divided by the values
of the factors `g_x`. -/
theorem inv_murakamiRMatrix_eq_gaugeMatrix (r : Kˣ) (N : ℕ)
    (hr : ∀ j : ℕ, 1 ≤ j → j < N → murakamiBracket r j ≠ 0) :
    (murakamiRMatrix r N)⁻¹ = YangBaxter.gaugeMatrix (murakamiGaugeUnit r N hr)
      ((rPlus N).map (eval₂ (Int.castRingHom K) r)) := by
  rw [murakamiRMatrix_eq_gaugeMatrix r N hr]
  refine Matrix.inv_eq_left_inv ?_
  rw [YangBaxter.gaugeMatrix_mul, ← Matrix.map_mul, rPlus_mul_rMinus_eq_one,
    Matrix.map_one _ (map_zero _) (map_one _), YangBaxter.gaugeMatrix_one]

/-- The matrix of a braid word is the matrix of the word for the R-matrix, for the generators,
and its inverse, for their inverses. -/
theorem murakamiWordMatrix_eq_wordMatrix (r : Kˣ) (N n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    murakamiWordMatrix r N n w =
      YangBaxter.wordMatrix (murakamiRMatrix r N) (murakamiRMatrix r N)⁻¹ n w := by
  unfold murakamiWordMatrix YangBaxter.wordMatrix
  congr 1
  refine List.map_congr_left fun c _ => ?_
  ext x y
  simp only [YangBaxter.letterMatrix, Matrix.of_apply]
  cases c.2 <;> rfl

/-- **The diagonal entries of the matrix of a braid word** for the R-matrix of Murakami are the
values at `T = r` of the diagonal entries of the operator of the mirror image of the word, in
which every generator is exchanged with its inverse, for the braiding operators. -/
theorem murakamiWordMatrix_apply_self (r : Kˣ) (N n : ℕ)
    (hr : ∀ j : ℕ, 1 ≤ j → j < N → murakamiBracket r j ≠ 0) (w : List (Fin (n - 1) × Bool))
    (x : Fin n → Fin N) :
    murakamiWordMatrix r N n w x x =
      eval₂ (Int.castRingHom K) r (braidMatrix N n (w.map fun a => (a.1, !a.2)) x x) := by
  rw [murakamiWordMatrix_eq_wordMatrix, inv_murakamiRMatrix_eq_gaugeMatrix r N hr,
    murakamiRMatrix_eq_gaugeMatrix r N hr, YangBaxter.wordMatrix_gaugeMatrix_diag,
    YangBaxter.wordMatrix_map, Matrix.map_apply, braidMatrix, YangBaxter.wordMatrix_mirror]

/-- The iterated partial trace over all the tensor factors is the trace of the matrix. -/
theorem murakamiPartialTraces_eq_trace {N : ℕ} :
    ∀ (n : ℕ) (A : Matrix (Fin n → Fin N) (Fin n → Fin N) K),
      murakamiPartialTraces n A = A.trace
  | 0, A => by
      rw [murakamiPartialTraces, Matrix.trace]
      exact (Fintype.sum_subsingleton (fun x => A x x) default).symm
  | n + 1, A => by
      rw [murakamiPartialTraces, murakamiPartialTraces_eq_trace n, Matrix.trace, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.of_apply]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin N)) _ _
        fun _ => rfl

/-- The tensor power of `μ` is the diagonal matrix whose entry at `e_{x 0} ⊗ ⋯ ⊗ e_{x (n-1)}` is
the product of the entries `r^{2(2 x_t - N + 1)}` of `μ`. -/
theorem murakamiMu_tensorPower (r : Kˣ) (N n : ℕ) :
    (Matrix.of fun x y : Fin n → Fin N => ∏ t : Fin n, murakamiMu r N (x t) (y t)) =
      Matrix.diagonal fun x =>
        ∏ t : Fin n, ((r ^ (2 * (2 * ((x t : ℕ) : ℤ) - (N : ℤ) + 1)) : Kˣ) : K) := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [murakamiMu]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ t)
      (by simp [murakamiMu, Matrix.diagonal_apply_ne _ ht])

/-- In the field `ℚ(r)` the element `{m}` for the indeterminate is not zero for `m ≥ 1`. -/
theorem murakamiBracket_X_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    murakamiBracket (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) (m : ℤ) ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  simp only [murakamiBracket, zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, sub_eq_zero] at h
  have h2 : (RatFunc.X : RatFunc ℚ) ^ (2 * (m : ℤ)) * (RatFunc.X : RatFunc ℚ) ^ (2 * (m : ℤ)) =
      1 := by
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hX)
  have e : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e, zpow_natCast, ← pow_add, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h2
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective (K := ℚ) h2)
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one,
    Polynomial.natDegree_one] at h3
  omega

/-- The exponent sum of a word, written with `if` or with `bif`. -/
theorem sum_map_ite_eq_wordExponent {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (w.map fun c => if c.2 then (1 : ℤ) else -1).sum = wordExponent w := by
  unfold wordExponent
  congr 1
  refine List.map_congr_left fun c _ => ?_
  cases c.2 <;> rfl

/-- **The polynomial of the R-matrix of Murakami is the normalised state sum at `T = r⁻¹`.**
For a colour `N ≥ 1` and a braid word `w` on `n ≥ 1` strands the coloured Jones polynomial
`ColoredJones.coloredJonesPolynomial N n w`, an element of `ℚ(r)`, is the value at `T = r⁻¹` of
the Laurent polynomial `ColoredJones.normalized N n w`. -/
theorem coloredJonesPolynomial_eq_eval₂_normalized (N n : ℕ) (hN : N ≠ 0) (hn : n ≠ 0)
    (w : List (Fin (n - 1) × Bool)) :
    coloredJonesPolynomial N n w =
      eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ)⁻¹ (normalized N n w) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coloredJonesPolynomial]
  set r : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hb : ∀ j : ℕ, 1 ≤ j → j < k + 1 → murakamiBracket r j ≠ 0 :=
    fun j hj _ => murakamiBracket_X_ne_zero j hj
  have hN' : murakamiBracket r ((k + 1 : ℕ) : ℤ) ≠ 0 := murakamiBracket_X_ne_zero (k + 1) (by omega)
  -- the quantum integer
  have hv : Units.map ((eval₂ (Int.castRingHom (RatFunc ℚ)) r : ℤ[T;T⁻¹] →+* RatFunc ℚ) :
      ℤ[T;T⁻¹] →* RatFunc ℚ) v = r ^ 2 := by
    refine Units.ext ?_
    change eval₂ (Int.castRingHom (RatFunc ℚ)) r (T 2) = _
    rw [eval₂_T]
    rfl
  have hq : murakamiBracket r 1 * eval₂ (Int.castRingHom (RatFunc ℚ)) r
      (QuantumGroup.qInt v ((k + 1 : ℕ) : ℤ)) = murakamiBracket r ((k + 1 : ℕ) : ℤ) := by
    have e1 : r ^ (2 * (1 : ℤ)) = r ^ 2 := by
      rw [mul_one]
      exact zpow_ofNat r 2
    have e3 : ∀ j : ℤ, r ^ (2 * j) = (r ^ 2) ^ j := fun j => by
      rw [zpow_mul]
      congr 1
    have h := QuantumGroup.sub_inv_mul_qInt (r ^ 2) ((k + 1 : ℕ) : ℤ)
    rw [QuantumGroup.map_qInt, hv, murakamiBracket, murakamiBracket, zpow_neg, e1, ← mul_neg, e3,
      e3]
    exact h
  -- the exponent of the framing and the entries of the tensor power of `μ`
  have hexp : ((r ^ (((k + 1 : ℕ) : ℤ) ^ 2 - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
      (-(w.map fun c => if c.2 then (1 : ℤ) else -1).sum) =
      ((r ^ (((k : ℤ) ^ 2 + 2 * (k : ℤ)) * -wordExponent w) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [← Units.val_zpow_eq_zpow_val, ← zpow_mul, sum_map_ite_eq_wordExponent]
    congr 2
    push_cast
    ring
  have hprod : ∀ x : Fin (m + 1) → Fin (k + 1),
      ∏ t : Fin (m + 1), ((r ^ (2 * (2 * ((x t : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      eval₂ (Int.castRingHom (RatFunc ℚ)) r
        (T (-(2 * ∑ j, ((k : ℤ) - 2 * (((x j : Fin (k + 1)) : ℕ) : ℤ))))) := by
    intro x
    rw [eval₂_T, ← Units.coe_prod, ← YangBaxter.zpow_finsetSum]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  -- the state sum
  have hU := congrArg (eval₂ (Int.castRingHom (RatFunc ℚ)) r)
    (unnormalized_eq_sum k m (w.map fun a => (a.1, !a.2)))
  rw [map_mul, map_sum, eval₂_T, wordExponent_map_not, unnormalized_succ, map_mul,
    normalized_mirror, eval₂_invert] at hU
  rw [murakamiPartialTraces_eq_trace, murakamiMu_tensorPower, Matrix.trace, hexp]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, murakamiWordMatrix_apply_self r _ _ hb, hprod,
    ← map_mul]
  rw [← hU, mul_comm (eval₂ (Int.castRingHom (RatFunc ℚ)) r (QuantumGroup.qInt v _)), mul_assoc,
    ← mul_div_assoc, mul_comm (eval₂ (Int.castRingHom (RatFunc ℚ)) r (QuantumGroup.qInt v _)),
    hq, div_self hN', mul_one]

end ColoredJones
