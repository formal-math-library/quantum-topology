import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Operations
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# The Koszul factorization `Υ`

In their proof that the complex of a diagram is invariant under the third Reidemeister move,
Khovanov and Rozansky split off from the factorization of a graph with three wide edges a Koszul
factorization `Υ` over the polynomial ring in six variables `x₁, …, x₆`. Its potential is
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`, written as a telescoping sum
`v₁ α₁ + v₂ α₂ + v₃ α₃`: here `αᵢ` is the difference of the `i`-th elementary symmetric
polynomials of `x₁, x₂, x₃` and of `x₄, x₅, x₆`, and the `vᵢ` are difference quotients of the
polynomial `h` that writes a power sum of three variables through their elementary symmetric
polynomials.

## Main definitions

* `KhovanovRozansky.upsilon.powerSum`: the polynomial `h`, for every exponent.
* `KhovanovRozansky.upsilon.quot`: the three difference quotients of `h` between two points.
* `KhovanovRozansky.upsilon.alpha`, `KhovanovRozansky.upsilon.v`: the polynomials `αᵢ` and `vᵢ`.
* `KhovanovRozansky.upsilon.factor`: the factorization `R' → R'{2 i - 1 - n} → R'` of `vᵢ αᵢ`.
* `KhovanovRozansky.upsilon`: the factorization `Υ`.
-/

open MatrixFactorization

namespace KhovanovRozansky

section Polynomials

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The three elementary symmetric polynomials `x + y + z`, `x y + x z + y z`, `x y z` of three
elements of a commutative ring, indexed by `0`, `1`, `2`. -/
def upsilon.esymm (x y z : A) : Fin 3 → A :=
  ![x + y + z, x * y + x * z + y * z, x * y * z]

/-- The polynomial `h` in three variables that writes the power sum `xᵏ + yᵏ + zᵏ` through the
elementary symmetric polynomials of `x`, `y`, `z`: `h(x + y + z, x y + x z + y z, x y z)` is
`xᵏ + yᵏ + zᵏ`. It is given by Newton's recursion
`hₖ₊₃ = s₁ hₖ₊₂ - s₂ hₖ₊₁ + s₃ hₖ` from `h₀ = 3`, `h₁ = s₁`, `h₂ = s₁² - 2 s₂`, so it is a
polynomial expression with integer coefficients in its three arguments. -/
def upsilon.powerSum : ℕ → A → A → A → A
  | 0, _, _, _ => 3
  | 1, s₁, _, _ => s₁
  | 2, s₁, s₂, _ => s₁ ^ 2 - 2 * s₂
  | k + 3, s₁, s₂, s₃ =>
    s₁ * upsilon.powerSum (k + 2) s₁ s₂ s₃ - s₂ * upsilon.powerSum (k + 1) s₁ s₂ s₃
      + s₃ * upsilon.powerSum k s₁ s₂ s₃

/-- The three quotients `v₁, v₂, v₃` that write `h(a) - h(b)`, for two points `a = (a₁, a₂, a₃)`
and `b = (b₁, b₂, b₃)`, as the telescoping sum `v₁ (a₁ - b₁) + v₂ (a₂ - b₂) + v₃ (a₃ - b₃)`:
`v₁` is the quotient of `h(a₁, a₂, a₃) - h(b₁, a₂, a₃)` by `a₁ - b₁`, `v₂` that of
`h(b₁, a₂, a₃) - h(b₁, b₂, a₃)` by `a₂ - b₂`, and `v₃` that of
`h(b₁, b₂, a₃) - h(b₁, b₂, b₃)` by `a₃ - b₃`. Each quotient is formed for a polynomial in one
variable `T` standing in the place that changes, as the polynomial expression in the two values
of that place that Mathlib calls `Polynomial.evalSubFactor`. The indices `0`, `1`, `2` stand for
`1`, `2`, `3`. -/
noncomputable def upsilon.quot (k : ℕ) (a b : Fin 3 → A) : Fin 3 → A :=
  ![(Polynomial.evalSubFactor
      (upsilon.powerSum k Polynomial.X (Polynomial.C (a 1)) (Polynomial.C (a 2))) (a 0) (b 0)).val,
    (Polynomial.evalSubFactor
      (upsilon.powerSum k (Polynomial.C (b 0)) Polynomial.X (Polynomial.C (a 2))) (a 1) (b 1)).val,
    (Polynomial.evalSubFactor
      (upsilon.powerSum k (Polynomial.C (b 0)) (Polynomial.C (b 1)) Polynomial.X) (a 2) (b 2)).val]

/-- Newton's recursion for the polynomial `h`. -/
theorem upsilon.powerSum_add_three (k : ℕ) (s₁ s₂ s₃ : A) :
    upsilon.powerSum (k + 3) s₁ s₂ s₃
      = s₁ * upsilon.powerSum (k + 2) s₁ s₂ s₃ - s₂ * upsilon.powerSum (k + 1) s₁ s₂ s₃
        + s₃ * upsilon.powerSum k s₁ s₂ s₃ :=
  rfl

/-- The polynomial `h` commutes with ring homomorphisms. -/
theorem upsilon.map_powerSum (φ : A →+* B) (k : ℕ) (s₁ s₂ s₃ : A) :
    φ (upsilon.powerSum k s₁ s₂ s₃) = upsilon.powerSum k (φ s₁) (φ s₂) (φ s₃) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact map_ofNat φ 3
    | 1 => rfl
    | 2 =>
      show φ (s₁ ^ 2 - 2 * s₂) = φ s₁ ^ 2 - 2 * φ s₂
      rw [map_sub, map_pow, map_mul, map_ofNat]
    | k + 3 =>
      rw [upsilon.powerSum_add_three, upsilon.powerSum_add_three, map_add, map_sub, map_mul, map_mul,
        map_mul, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]

/-- The value at `c` of `h`, formed for three polynomials in one variable. -/
theorem upsilon.eval_powerSum (k : ℕ) (c : A) (p₁ p₂ p₃ : Polynomial A) :
    (upsilon.powerSum k p₁ p₂ p₃).eval c
      = upsilon.powerSum k (p₁.eval c) (p₂.eval c) (p₃.eval c) :=
  upsilon.map_powerSum (Polynomial.evalRingHom c) k p₁ p₂ p₃

/-- The defining property of `h`: at the elementary symmetric polynomials of `x`, `y`, `z` it is
the power sum `xᵏ + yᵏ + zᵏ`. -/
theorem upsilon.powerSum_esymm (k : ℕ) (x y z : A) :
    upsilon.powerSum k (upsilon.esymm x y z 0) (upsilon.esymm x y z 1) (upsilon.esymm x y z 2)
      = x ^ k + y ^ k + z ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [upsilon.powerSum]; norm_num
    | 1 => simp [upsilon.powerSum, upsilon.esymm]
    | 2 => simp [upsilon.powerSum, upsilon.esymm]; ring
    | k + 3 =>
      rw [upsilon.powerSum_add_three, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp only [upsilon.esymm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- The defining equation of `v₁`. -/
theorem upsilon.quot_zero_mul (k : ℕ) (a b : Fin 3 → A) :
    upsilon.quot k a b 0 * (a 0 - b 0)
      = upsilon.powerSum k (a 0) (a 1) (a 2) - upsilon.powerSum k (b 0) (a 1) (a 2) := by
  simp only [upsilon.quot, Matrix.cons_val_zero]
  rw [← (Polynomial.evalSubFactor _ _ _).2, upsilon.eval_powerSum, upsilon.eval_powerSum]
  simp

/-- The defining equation of `v₂`. -/
theorem upsilon.quot_one_mul (k : ℕ) (a b : Fin 3 → A) :
    upsilon.quot k a b 1 * (a 1 - b 1)
      = upsilon.powerSum k (b 0) (a 1) (a 2) - upsilon.powerSum k (b 0) (b 1) (a 2) := by
  simp only [upsilon.quot, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← (Polynomial.evalSubFactor _ _ _).2, upsilon.eval_powerSum, upsilon.eval_powerSum]
  simp

/-- The defining equation of `v₃`. -/
theorem upsilon.quot_two_mul (k : ℕ) (a b : Fin 3 → A) :
    upsilon.quot k a b 2 * (a 2 - b 2)
      = upsilon.powerSum k (b 0) (b 1) (a 2) - upsilon.powerSum k (b 0) (b 1) (b 2) := by
  simp only [upsilon.quot, Matrix.cons_val]
  rw [← (Polynomial.evalSubFactor _ _ _).2, upsilon.eval_powerSum, upsilon.eval_powerSum]
  simp

end Polynomials

section Degrees

variable {ι : Type}

/-- The `i`-th elementary symmetric polynomial of three polynomials homogeneous of degree `2` is
homogeneous of degree `2 i`. -/
theorem upsilon.hasDegree_esymm {x y z : MvPolynomial ι ℚ} (hx : HasDegree x 2) (hy : HasDegree y 2)
    (hz : HasDegree z 2) (i : Fin 3) : HasDegree (upsilon.esymm x y z i) (2 * (i : ℤ) + 2) := by
  fin_cases i
  · exact ((hx.add hy).add hz).congr (by simp)
  · exact ((((hx.mul hy).add (hx.mul hz)).add (hy.mul hz))).congr (by simp)
  · exact ((hx.mul hy).mul hz).congr (by simp)

/-- The polynomial `h` of exponent `k`, at polynomials homogeneous of degrees `2`, `4` and `6`,
is homogeneous of degree `2 k`. -/
theorem upsilon.hasDegree_powerSum {s₁ s₂ s₃ : MvPolynomial ι ℚ} (h1 : HasDegree s₁ 2)
    (h2 : HasDegree s₂ 4) (h3 : HasDegree s₃ 6) (k : ℕ) :
    HasDegree (upsilon.powerSum k s₁ s₂ s₃) (2 * k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have h : upsilon.powerSum 0 s₁ s₂ s₃ = ((3 : ℤ) : MvPolynomial ι ℚ) := by
        simp [upsilon.powerSum]
      rw [h]
      exact (HasDegree.intCast 3).congr (by simp)
    | 1 => exact h1.congr (by simp)
    | 2 =>
      have h : upsilon.powerSum 2 s₁ s₂ s₃ = s₁ ^ 2 - ((2 : ℤ) : MvPolynomial ι ℚ) * s₂ := by
        simp [upsilon.powerSum]
      rw [h]
      exact ((h1.pow 2).congr (by norm_num)).sub
        (((HasDegree.intCast 2).mul h2).congr (by norm_num))
    | k + 3 =>
      rw [upsilon.powerSum_add_three]
      refine ((h1.mul (ih (k + 2) (by omega))).congr ?_).sub
        ((h2.mul (ih (k + 1) (by omega))).congr ?_) |>.add
        ((h3.mul (ih k (by omega))).congr ?_)
      · push_cast
        ring
      · push_cast
        ring
      · push_cast
        ring

end Degrees

open MvPolynomial in
/-- The polynomial `αᵢ = sᵢ - sᵢ₊₃` in the six variables `x₁ = X 0`, …, `x₆ = X 5`, where
`s₁, s₂, s₃` are the elementary symmetric polynomials of `x₁, x₂, x₃` and `s₄, s₅, s₆` those of
`x₄, x₅, x₆`; the indices `0`, `1`, `2` stand for `1`, `2`, `3`. -/
noncomputable def upsilon.alpha (i : Fin 3) : MvPolynomial (Fin 6) ℚ :=
  upsilon.esymm (X 0) (X 1) (X 2) i - upsilon.esymm (X 3) (X 4) (X 5) i

open MvPolynomial in
/-- The polynomial `vᵢ` in the six variables `x₁ = X 0`, …, `x₆ = X 5`: the telescoping
quotients of the polynomial `h` of exponent `n + 1` between the points `(s₁, s₂, s₃)` and
`(s₄, s₅, s₆)`, so that `v₁` is the quotient of `h(s₁, s₂, s₃) - h(s₄, s₂, s₃)` by `s₁ - s₄`,
`v₂` that of `h(s₄, s₂, s₃) - h(s₄, s₅, s₃)` by `s₂ - s₅` and `v₃` that of
`h(s₄, s₅, s₃) - h(s₄, s₅, s₆)` by `s₃ - s₆`; the indices `0`, `1`, `2` stand for `1`, `2`, `3`. -/
noncomputable def upsilon.v (n : ℕ) (i : Fin 3) : MvPolynomial (Fin 6) ℚ :=
  upsilon.quot (n + 1) (upsilon.esymm (X 0) (X 1) (X 2)) (upsilon.esymm (X 3) (X 4) (X 5)) i

open MvPolynomial in
/-- The polynomial `αᵢ` is homogeneous of degree `2 i`, written as `2 (n + 1)` minus the degree
of `vᵢ`. -/
theorem upsilon.hasDegree_alpha (n : ℕ) (i : Fin 3) :
    HasDegree (upsilon.alpha i) (2 * ((n : ℤ) + 1) - (2 * (n : ℤ) - 2 * (i : ℤ))) :=
  ((upsilon.hasDegree_esymm (HasDegree.X 0) (HasDegree.X 1) (HasDegree.X 2) i).sub
    (upsilon.hasDegree_esymm (HasDegree.X 3) (HasDegree.X 4) (HasDegree.X 5) i)).congr (by ring)

open MvPolynomial in
/-- None of the polynomials `αᵢ` is zero. -/
theorem upsilon.alpha_ne_zero (i : Fin 3) : upsilon.alpha i ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.eval ![1, 1, 1, 0, 0, 0]) h
  fin_cases i <;> simp [upsilon.alpha, upsilon.esymm] at h' <;> norm_num at h'

open MvPolynomial in
/-- The polynomial `vᵢ` is homogeneous of degree `2 (n + 1 - i)`. -/
theorem upsilon.hasDegree_v (n : ℕ) (i : Fin 3) :
    HasDegree (upsilon.v n i) (2 * (n : ℤ) - 2 * (i : ℤ)) := by
  have ha := upsilon.hasDegree_esymm (HasDegree.X (0 : Fin 6)) (HasDegree.X 1) (HasDegree.X 2)
  have hb := upsilon.hasDegree_esymm (HasDegree.X (3 : Fin 6)) (HasDegree.X 4) (HasDegree.X 5)
  have a0 := (ha 0).congr (show 2 * (((0 : Fin 3) : ℕ) : ℤ) + 2 = 2 by norm_num)
  have a1 := (ha 1).congr (show 2 * (((1 : Fin 3) : ℕ) : ℤ) + 2 = 4 by norm_num)
  have a2 := (ha 2).congr (show 2 * (((2 : Fin 3) : ℕ) : ℤ) + 2 = 6 by norm_num)
  have b0 := (hb 0).congr (show 2 * (((0 : Fin 3) : ℕ) : ℤ) + 2 = 2 by norm_num)
  have b1 := (hb 1).congr (show 2 * (((1 : Fin 3) : ℕ) : ℤ) + 2 = 4 by norm_num)
  have b2 := (hb 2).congr (show 2 * (((2 : Fin 3) : ℕ) : ℤ) + 2 = 6 by norm_num)
  have key : ∀ {p d : MvPolynomial (Fin 6) ℚ}, HasDegree d (2 * ((n + 1 : ℕ) : ℤ)) →
      p * upsilon.alpha i = d → HasDegree p (2 * (n : ℤ) - 2 * (i : ℤ)) := fun hd e =>
    (HasDegree.of_mul_eq (upsilon.hasDegree_alpha n i) (upsilon.alpha_ne_zero i) hd e).congr
      (by push_cast; ring)
  fin_cases i
  · exact key ((upsilon.hasDegree_powerSum a0 a1 a2 (n + 1)).sub
      (upsilon.hasDegree_powerSum b0 a1 a2 (n + 1))) (upsilon.quot_zero_mul (n + 1) _ _)
  · exact key ((upsilon.hasDegree_powerSum b0 a1 a2 (n + 1)).sub
      (upsilon.hasDegree_powerSum b0 b1 a2 (n + 1))) (upsilon.quot_one_mul (n + 1) _ _)
  · exact key ((upsilon.hasDegree_powerSum b0 b1 a2 (n + 1)).sub
      (upsilon.hasDegree_powerSum b0 b1 b2 (n + 1))) (upsilon.quot_two_mul (n + 1) _ _)

open MvPolynomial in
/-- The telescoping decomposition of the potential: `v₁ α₁ + v₂ α₂ + v₃ α₃` is
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`. -/
theorem upsilon.v_mul_alpha_sum (n : ℕ) :
    upsilon.v n 0 * upsilon.alpha 0 + upsilon.v n 1 * upsilon.alpha 1
        + upsilon.v n 2 * upsilon.alpha 2
      = (X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
        - X 5 ^ (n + 1) : MvPolynomial (Fin 6) ℚ) := by
  have h0 : upsilon.v n 0 * upsilon.alpha 0 = _ := upsilon.quot_zero_mul (n + 1) _ _
  have h1 : upsilon.v n 1 * upsilon.alpha 1 = _ := upsilon.quot_one_mul (n + 1) _ _
  have h2 : upsilon.v n 2 * upsilon.alpha 2 = _ := upsilon.quot_two_mul (n + 1) _ _
  have e1 := upsilon.powerSum_esymm (n + 1) (X 0 : MvPolynomial (Fin 6) ℚ) (X 1) (X 2)
  have e2 := upsilon.powerSum_esymm (n + 1) (X 3 : MvPolynomial (Fin 6) ℚ) (X 4) (X 5)
  linear_combination h0 + h1 + h2 + e1 - e2

/-- The factorization `Kᵢ`, the rank one factorization `R' → R'{2 i - 1 - n} → R'` of `vᵢ αᵢ` over
the polynomial ring `R'` in `x₁, …, x₆`, whose first map is the multiplication by `vᵢ` and whose
second map is the multiplication by `αᵢ`; the indices `0`, `1`, `2` stand for `i = 1, 2, 3`. -/
noncomputable def upsilon.factor (n : ℕ) (i : Fin 3) :
    GradedFactorization (Fin 6) n (upsilon.v n i * upsilon.alpha i) :=
  koszul n (upsilon.v n i) (upsilon.alpha i) (2 * (n : ℤ) - 2 * (i : ℤ)) (upsilon.hasDegree_v n i)
    (upsilon.hasDegree_alpha n i)

open MvPolynomial in
/-- The Koszul factorization `Υ = {(v₁, v₂, v₃), (α₁, α₂, α₃)}{-3}` of Khovanov and Rozansky: the
graded factorization of the potential `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹` over the
polynomial ring `R'` in six variables of degree `2` that is the tensor product `K₁ ⊗ K₂ ⊗ K₃` of
the rank one factorizations `Kᵢ`, given by `R' → R'{2 i - 1 - n} → R'` with first map `vᵢ` and
second map `αᵢ`, with all degrees lowered by `3`. Here `αᵢ = sᵢ - sᵢ₊₃` for the elementary
symmetric polynomials `s₁, s₂, s₃` of `x₁, x₂, x₃` and `s₄, s₅, s₆` of `x₄, x₅, x₆`, and
`v₁, v₂, v₃` are the quotients of `h(s₁, s₂, s₃) - h(s₄, s₂, s₃)` by `α₁`, of
`h(s₄, s₂, s₃) - h(s₄, s₅, s₃)` by `α₂` and of `h(s₄, s₅, s₃) - h(s₄, s₅, s₆)` by `α₃`, for the
polynomial `h` with `h(s₁, s₂, s₃) = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹`.

See more: khovanov-rozansky-matrix-factorizations-i p.66
See more: khovanov-rozansky-matrix-factorizations-i p.67
See more: khovanov-rozansky-matrix-factorizations-i p.66
See more: khovanov-rozansky-matrix-factorizations-i p.67
Convention: the variables `x₁, …, x₆` are `X 0, …, X 5`; the tensor product is bracketed as `(K₁ ⊗ K₂) ⊗ K₃`, so a basis element is a triple of `0` (an outer copy of `R'`) or `1` (the middle copy) for `K₁`, `K₂`, `K₃`; for `n = 0`, outside the source, the same formulas are used. -/
noncomputable def upsilon (n : ℕ) :
    GradedFactorization (Fin 6) n
      (X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
        - X 5 ^ (n + 1)) :=
  ((((upsilon.factor n 0).tensor (upsilon.factor n 1)).tensor (upsilon.factor n 2)).gradingShift
    (-3)).ofEq (upsilon.v_mul_alpha_sum n)

end KhovanovRozansky
