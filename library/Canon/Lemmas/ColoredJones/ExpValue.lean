/-
Values of the coloured Jones polynomials of a knot at `T = exp x`.
-/
import Canon.Lemmas.MelvinMorton.ColourExpansion
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Values of the coloured Jones polynomials at exponentials

The coloured Jones polynomial `ColoredJones.ofLink K N` of a knot is a Laurent polynomial in
`T = q^{1/4}`; its product with the quantum integer `[N]` in `v = T²` is the polynomial with the
value `[N]` on the unknot.  This file computes values of such products at `T = exp x`.

## Main results

* `ColoredJones.eval₂_qInt_v`: the value at `T = t` of the quantum integer `[n]` in `v = T²` is
  the quantum integer in `t²`.
* `ColoredJones.eval₂_mapDomain_four_mul`: the value at `T = t` of a Laurent polynomial in
  `q = T⁴` is its value at `q = t⁴`.
* `ColoredJones.eval₂_mk0_exp_qInt_v_mul`: the value at `T = exp x` of `[N]` times a Laurent
  polynomial is the sum of the powers `exp (2x) ^ (N - 1 - 2i)`, `0 ≤ i < N`, times the value of
  the polynomial.
* `ColoredJones.eval₂_mk0_exp_ofLink_rightTrefoil_two`,
  `ColoredJones.eval₂_mk0_exp_ofLink_leftTrefoil_two`: the values for the two trefoils and the
  colour `2`.
* `ColoredJones.eval₂_castRingHom_isUnit_T_unit`: reading an integral Laurent polynomial at the
  variable gives the polynomial back.
* `ColoredJones.exp_sub_inv_ne_zero`: `exp (πi/k) - exp (-πi/k) ≠ 0` for `|k| ≥ 2`.
* `ColoredJones.eval₂_qInt_two_mul_ofLink_rightTrefoil_two`,
  `ColoredJones.eval₂_neg_qInt_two_mul_ofLink_rightTrefoil_two`,
  `ColoredJones.eval₂_qInt_two_mul_ofLink_leftTrefoil_two`: at `q = exp (πi/3)` the polynomial
  `[2] J_2` of the right-handed trefoil has the value `-3i`, at `q = exp (-πi/3)` the value `3i`,
  and that of the left-handed trefoil has the value `3i` at `q = exp (πi/3)`.
-/

open scoped Manifold Real

open LaurentPolynomial

namespace ColoredJones

/-- The value at `T = t` of the quantum integer `[n]` in `v = T²` is the quantum integer in
`t²`. -/
theorem eval₂_qInt_v {S : Type*} [CommRing S] (t : Sˣ) (n : ℤ) :
    eval₂ (Int.castRingHom S) t (QuantumGroup.qInt v n) = QuantumGroup.qInt (t ^ 2) n := by
  rw [QuantumGroup.map_qInt]
  congr 1
  apply Units.ext
  rw [Units.coe_map]
  change eval₂ (Int.castRingHom S) t (T 2) = _
  rw [eval₂_T]
  rfl

/-- The value at `T = t` of a Laurent polynomial in `q = T⁴` is its value at `q = t⁴`. -/
theorem eval₂_mapDomain_four_mul {S : Type*} [CommRing S] (t : Sˣ) (P : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom S) t (AddMonoidAlgebra.mapDomain (fun n : ℤ => 4 * n) P) =
      eval₂ (Int.castRingHom S) (t ^ 4) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T,
      single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T, ← zpow_natCast, ← zpow_mul]
    rfl

/-- The integer powers of the unit `exp x` of `ℂ` are the units `exp (n x)`. -/
theorem mk0_exp_zpow (x : ℂ) (n : ℤ) :
    Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x) ^ n =
      Units.mk0 (Complex.exp (n * x)) (Complex.exp_ne_zero _) := by
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0, Complex.exp_int_mul]

/-- The natural powers of the unit `exp x` of `ℂ` are the units `exp (n x)`. -/
theorem mk0_exp_pow (x : ℂ) (n : ℕ) :
    Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x) ^ n =
      Units.mk0 (Complex.exp (n * x)) (Complex.exp_ne_zero _) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, Complex.exp_nat_mul]

/-- The value at `T = exp x` of the power `T ^ n` is `exp (n x)`. -/
theorem eval₂_mk0_exp_T (x : ℂ) (n : ℤ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)) (T n) =
      Complex.exp (n * x) := by
  rw [eval₂_T, mk0_exp_zpow, Units.val_mk0]

/-- The quantum integer `[N]` of a natural number in the unit `exp x` of `ℂ` is the sum of the
powers `exp x ^ (N - 1 - 2i)` for `0 ≤ i < N`. -/
theorem qInt_mk0_exp (x : ℂ) (N : ℕ) :
    QuantumGroup.qInt (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)) N =
      ∑ i ∈ Finset.range N, Complex.exp x ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [QuantumGroup.qInt_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The value at `T = exp x` of the quantum integer `[N]` in `v = T²` times a Laurent polynomial
is the sum of the powers `exp (2x) ^ (N - 1 - 2i)`, `0 ≤ i < N`, times the value of the
polynomial. -/
theorem eval₂_mk0_exp_qInt_v_mul (x : ℂ) (N : ℕ) (P : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))
        (QuantumGroup.qInt v N * P) =
      (∑ i ∈ Finset.range N, Complex.exp (2 * x) ^ ((N : ℤ) - 1 - 2 * (i : ℤ))) *
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)) P := by
  rw [map_mul, eval₂_qInt_v, mk0_exp_pow, qInt_mk0_exp, Nat.cast_ofNat]

/-- The value at `T = exp x` of `[2]` times a Laurent polynomial is `exp (2x) + exp (-2x)` times
the value of the polynomial. -/
theorem eval₂_mk0_exp_qInt_v_two_mul (x : ℂ) (P : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))
        (QuantumGroup.qInt v 2 * P) =
      (Complex.exp (2 * x) + Complex.exp (-(2 * x))) *
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)) P := by
  rw [map_mul, eval₂_qInt_v, QuantumGroup.qInt_two, mk0_exp_pow, Units.val_inv_eq_inv_val,
    Units.val_mk0, Complex.exp_neg, Nat.cast_ofNat]

/-- The integer powers of the variable of `ℤ[T;T⁻¹]`, as a unit. -/
theorem val_isUnit_T_unit_zpow (n : ℤ) :
    (((isUnit_T (R := ℤ) 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  have hinv : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred i ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- Reading an integral Laurent polynomial with coefficients in `ℤ[T;T⁻¹]` at the variable
gives the polynomial back. -/
theorem eval₂_castRingHom_isUnit_T_unit (P : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit P = P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, val_isUnit_T_unit_zpow, eq_intCast]
    simp

/-- The value at `T = exp x` of the coloured Jones polynomial `q⁻¹ + q⁻³ - q⁻⁴`, `q = T⁴`, of
the right-handed trefoil for the colour `2`. -/
theorem eval₂_mk0_exp_ofLink_rightTrefoil_two (x : ℂ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))
        (ofLink Knot.rightTrefoil.toSphere 2) =
      Complex.exp (-(4 * x)) + Complex.exp (-(12 * x)) - Complex.exp (-(16 * x)) := by
  rw [MelvinMorton.ofLink_rightTrefoil_two, eval₂_mapDomain_four_mul, mk0_exp_pow, map_sub,
    map_add, eval₂_mk0_exp_T, eval₂_mk0_exp_T, eval₂_mk0_exp_T]
  push_cast
  ring_nf

/-- The value at `T = exp x` of the coloured Jones polynomial `q + q³ - q⁴`, `q = T⁴`, of the
left-handed trefoil for the colour `2`. -/
theorem eval₂_mk0_exp_ofLink_leftTrefoil_two (x : ℂ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))
        (ofLink Knot.leftTrefoil.toSphere 2) =
      Complex.exp (4 * x) + Complex.exp (12 * x) - Complex.exp (16 * x) := by
  rw [MelvinMorton.ofLink_leftTrefoil_two, eval₂_mapDomain_four_mul, mk0_exp_pow, map_sub,
    map_add, eval₂_mk0_exp_T, eval₂_mk0_exp_T, eval₂_mk0_exp_T]
  push_cast
  ring_nf

/-! ### Values of the exponential -/

/-- `exp (iθ) + exp (-iθ) = 2 cos θ` for a real number `θ`. -/
theorem exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  push_cast
  ring

/-- `exp (-iθ) = cos θ - i sin θ` for a real number `θ`. -/
theorem exp_neg_mul_I (θ : ℝ) :
    Complex.exp (-(θ * Complex.I)) =
      ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

/-- The inverse of the unit `exp x` of `ℂ` with `x` purely imaginary is its complex
conjugate. -/
theorem inv_mk0_exp_of_re_eq_zero {x : ℂ} (hx : x.re = 0) :
    (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)) := by
  ext
  rw [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
  exact Complex.inv_eq_conj (by rw [Complex.norm_exp, hx, Real.exp_zero])

/-- For an integer `k` with `|k| ≥ 2` the number `s = exp (πi/k)` has `s - s⁻¹ ≠ 0`. -/
theorem exp_sub_inv_ne_zero {k : ℤ} (hk : 2 ≤ |k|) :
    Complex.exp (π * Complex.I / k) - (Complex.exp (π * Complex.I / k))⁻¹ ≠ 0 := by
  intro h
  have hk0 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by
      rintro rfl
      norm_num at hk
    exact_mod_cast this
  have h2 : Complex.exp (π * Complex.I / k) = (Complex.exp (π * Complex.I / k))⁻¹ :=
    sub_eq_zero.mp h
  have h1 : Complex.exp (π * Complex.I / k + π * Complex.I / k) = 1 := by
    rw [Complex.exp_add]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : ((n * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    have h4 : (π * Complex.I / k + π * Complex.I / k) * (k : ℂ) = n * (2 * π * Complex.I) * k :=
      congrArg (fun z => z * (k : ℂ)) hn
    rw [add_mul, div_mul_cancel₀ _ hk0] at h4
    have h5 : (π : ℂ) * Complex.I * (2 * (n * k)) = π * Complex.I * (2 * 1) := by
      linear_combination -h4
    exact mul_left_cancel₀ two_ne_zero
      (mul_left_cancel₀ (mul_ne_zero hπ Complex.I_ne_zero) h5)
  have h6 : n * k = 1 := by exact_mod_cast h3
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one n (by rw [mul_comm]; exact h6)) with rfl | rfl
  · norm_num at hk
  · norm_num at hk

/-- `exp (πi/6) + exp (-πi/6) = √3`. -/
theorem exp_pi_div_six_add_exp_neg :
    Complex.exp (2 * (π / 12 * Complex.I)) + Complex.exp (-(2 * (π / 12 * Complex.I))) =
      (Real.sqrt 3 : ℂ) := by
  have h1 : (2 : ℂ) * (π / 12 * Complex.I) = ((π / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, exp_add_exp_neg_mul_I, Real.cos_pi_div_six]
  push_cast
  ring

/-- `exp (-πi/3) = 1/2 - (√3/2) i`. -/
theorem exp_neg_pi_div_three :
    Complex.exp (-(4 * (π / 12 * Complex.I))) = 1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have h2 : (4 : ℂ) * (π / 12 * Complex.I) = ((π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, exp_neg_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- `exp (πi/3) = 1/2 + (√3/2) i`. -/
theorem exp_pi_div_three :
    Complex.exp (4 * (π / 12 * Complex.I)) = 1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have h2 : (4 : ℂ) * (π / 12 * Complex.I) = ((π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast
  ring

/-- At `T = exp (πi/12)`, where `q = exp (πi/3)`, the polynomial `[2] J_2` of the right-handed
trefoil has the value `-3i`. -/
theorem eval₂_qInt_two_mul_ofLink_rightTrefoil_two :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (π / 12 * Complex.I)) (Complex.exp_ne_zero _))
        (QuantumGroup.qInt v 2 * ofLink Knot.rightTrefoil.toSphere 2) = -3 * Complex.I := by
  have h3 : (12 : ℂ) * (π / 12 * Complex.I) = π * Complex.I := by ring
  have h4 : -((16 : ℂ) * (π / 12 * Complex.I)) =
      -(π * Complex.I) + -(4 * (π / 12 * Complex.I)) := by ring
  have hs : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [eval₂_mk0_exp_qInt_v_two_mul, eval₂_mk0_exp_ofLink_rightTrefoil_two, h4, Complex.exp_add,
    h3, exp_pi_div_six_add_exp_neg, exp_neg_pi_div_three, Complex.exp_neg (π * Complex.I),
    Complex.exp_pi_mul_I]
  linear_combination (-Complex.I) * hs

/-- At `T = exp (-πi/12)`, where `q = exp (-πi/3)`, the polynomial `[2] J_2` of the right-handed
trefoil has the value `3i`. -/
theorem eval₂_neg_qInt_two_mul_ofLink_rightTrefoil_two :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (-(π / 12 * Complex.I))) (Complex.exp_ne_zero _))
        (QuantumGroup.qInt v 2 * ofLink Knot.rightTrefoil.toSphere 2) = 3 * Complex.I := by
  have h3 : (12 : ℂ) * (π / 12 * Complex.I) = π * Complex.I := by ring
  have h4 : (16 : ℂ) * (π / 12 * Complex.I) = π * Complex.I + 4 * (π / 12 * Complex.I) := by ring
  have hs : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [eval₂_mk0_exp_qInt_v_two_mul, eval₂_mk0_exp_ofLink_rightTrefoil_two]
  simp only [mul_neg, neg_neg]
  rw [add_comm (Complex.exp (-(2 * (π / 12 * Complex.I)))), h4, Complex.exp_add, h3,
    exp_pi_div_six_add_exp_neg, exp_pi_div_three, Complex.exp_pi_mul_I]
  linear_combination Complex.I * hs

/-- At `T = exp (πi/12)`, where `q = exp (πi/3)`, the polynomial `[2] J_2` of the left-handed
trefoil has the value `3i`. -/
theorem eval₂_qInt_two_mul_ofLink_leftTrefoil_two :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (π / 12 * Complex.I)) (Complex.exp_ne_zero _))
        (QuantumGroup.qInt v 2 * ofLink Knot.leftTrefoil.toSphere 2) = 3 * Complex.I := by
  have h3 : (12 : ℂ) * (π / 12 * Complex.I) = π * Complex.I := by ring
  have h4 : (16 : ℂ) * (π / 12 * Complex.I) = π * Complex.I + 4 * (π / 12 * Complex.I) := by ring
  have hs : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [eval₂_mk0_exp_qInt_v_two_mul, eval₂_mk0_exp_ofLink_leftTrefoil_two, h4, Complex.exp_add,
    h3, exp_pi_div_six_add_exp_neg, exp_pi_div_three, Complex.exp_pi_mul_I]
  linear_combination Complex.I * hs

end ColoredJones
