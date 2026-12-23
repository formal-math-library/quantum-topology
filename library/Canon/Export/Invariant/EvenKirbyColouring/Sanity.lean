/-
Tests for the even Kirby colouring.
-/
import Canon.Export.Invariant.EvenKirbyColouring

/-!
# Tests for the even Kirby colouring

Its values at the levels three, five and seven; its bracket on the unknot; the odd terms are what
it lacks of the Kirby colouring; it has only even powers of `z`, and differs from the Kirby
colouring.
-/

noncomputable section

namespace Export

open Polynomial
open scoped LaurentPolynomial

open LaurentPolynomial (T T_add T_pow)

/-- Value. `ω'_3 = 1`. -/
theorem evenKirbyColouring_three : evenKirbyColouring 3 = 1 := by
  simp [evenKirbyColouring]

/-- Value. `ω'_5 = 1 + [3] (z² - 1)` with `[3] = A⁴ + 1 + A⁻⁴`. -/
theorem evenKirbyColouring_five :
    evenKirbyColouring 5 = 1 + C (T 4 + 1 + T (-4)) * (X ^ 2 - 1) := by
  have h : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ 2 - 1 = T 4 + 1 + T (-4) := by
    have h1 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    have h2 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T 4 := by rw [← T_add]; norm_num
    have h3 : (T (-2) * T (-2) : ℤ[T;T⁻¹]) = T (-4) := by rw [← T_add]; norm_num
    linear_combination 2 * h1 + h2 + h3
  rw [evenKirbyColouring, show (5 - 1) / 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    show ((2 * 1 : ℕ) : ℤ) = 2 from rfl, Chebyshev.S_two, eval_sub, eval_pow, eval_X, eval_one, h]
  simp

/-- Value. `ω'_7` adds `[5] (z⁴ - 3 z² + 1)` to `ω'_5`, with `[5] = A⁸ + A⁴ + 1 + A⁻⁴ + A⁻⁸`. -/
theorem evenKirbyColouring_seven :
    evenKirbyColouring 7 =
      evenKirbyColouring 5 +
        C (T 8 + T 4 + 1 + T (-4) + T (-8)) * (X ^ 4 - 3 * X ^ 2 + 1) := by
  have hS : ∀ R : Type, ∀ [CommRing R], Chebyshev.S R 4 = X ^ 4 - 3 * X ^ 2 + 1 := fun R _ => by
    have h3 := Chebyshev.S_add_two (R := R) 1
    have h4 := Chebyshev.S_add_two (R := R) 2
    norm_num at h3 h4
    rw [h4, h3, Chebyshev.S_two]
    ring
  have h : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ 4 - 3 * (-T 2 - T (-2)) ^ 2 + 1 =
      T 8 + T 4 + 1 + T (-4) + T (-8) := by
    have h1 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    have h2 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T 4 := by rw [← T_add]; norm_num
    have h3 : (T (-2) * T (-2) : ℤ[T;T⁻¹]) = T (-4) := by rw [← T_add]; norm_num
    have h4 : (T 4 * T 4 : ℤ[T;T⁻¹]) = T 8 := by rw [← T_add]; norm_num
    have h5 : (T (-4) * T (-4) : ℤ[T;T⁻¹]) = T (-8) := by rw [← T_add]; norm_num
    have e : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ 2 = T 4 + 2 + T (-4) := by
      linear_combination 2 * h1 + h2 + h3
    have h6 : (T 4 * T (-4) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e]
    linear_combination h4 + h5 + 2 * h6
  rw [evenKirbyColouring, evenKirbyColouring, show (7 - 1) / 2 = 2 + 1 from rfl,
    show (5 - 1) / 2 = 2 from rfl, Finset.sum_range_succ, show ((2 * 2 : ℕ) : ℤ) = 4 from rfl, hS,
    eval_add, eval_sub, eval_pow, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one, h]

/-- Value. At `z = -A² - A⁻²`, the bracket of the unknot so coloured, it is the sum of the
squares of the brackets of the even colours. -/
theorem eval_evenKirbyColouring (r : ℕ) :
    (evenKirbyColouring r).eval (-T 2 - T (-2)) = ∑ i ∈ Finset.range ((r - 1) / 2),
      (Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)).eval (-T 2 - T (-2)) ^ 2 := by
  simp [evenKirbyColouring, eval_finsetSum, sq]

/-- Property. At an odd level, the Kirby colouring is the even one plus the odd terms. -/
theorem kirbyColoring_eq_even_add_odd (m : ℕ) :
    WRT.kirbyColoring (2 * m + 1) = evenKirbyColouring (2 * m + 1) +
      ∑ i ∈ Finset.range m,
        C ((Chebyshev.S ℤ[T;T⁻¹] ((2 * i + 1 : ℕ) : ℤ)).eval (-T 2 - T (-2))) *
          Chebyshev.S ℤ[T;T⁻¹] ((2 * i + 1 : ℕ) : ℤ) := by
  have hA : -(((WRT.laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ)) : ℤ[T;T⁻¹]) -
      (((WRT.laurentVariable ^ 2)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    simp [WRT.laurentVariable, T_pow, ← inv_pow]
  rw [WRT.kirbyColoring, WRT.kirbyColor, hA, evenKirbyColouring,
    show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Property. It does not change under `z ↦ -z`: only even powers of `z` occur. -/
theorem evenKirbyColouring_comp_neg (r : ℕ) :
    (evenKirbyColouring r).comp (-X) = evenKirbyColouring r := by
  have h : ∀ i : ℕ, (Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)).comp (-X) =
      Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ) := by
    suffices key : ∀ i : ℕ, (Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ))).comp (-X) =
          Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ)) ∧
        (Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ) + 1)).comp (-X) =
          -Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ) + 1) from fun i => by simpa using (key i).1
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h2 : (Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ) + 2)).comp (-X) =
          Chebyshev.S ℤ[T;T⁻¹] (2 * (i : ℤ) + 2) := by
        rw [Chebyshev.S_add_two, sub_comp, mul_comp, X_comp, ih.1, ih.2]
        congr 1
        exact neg_mul_neg _ _
      have e : 2 * (i : ℤ) + 1 + 2 = 2 * ((i + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have e1 : 2 * (i : ℤ) + 1 + 1 = 2 * (i : ℤ) + 2 := by ring
      refine ⟨by rw [show 2 * ((i + 1 : ℕ) : ℤ) = 2 * (i : ℤ) + 2 by push_cast; ring]; exact h2, ?_⟩
      rw [← e, Chebyshev.S_add_two, e1, sub_comp, mul_comp, X_comp, h2, ih.2]
      rw [sub_neg_eq_add]
      ring_nf
  simp only [evenKirbyColouring, sum_comp, mul_comp, C_comp, h]

/-- Non-example. At level three it is not the Kirby colouring, which is `1 - (A² + A⁻²) z`. -/
theorem evenKirbyColouring_three_ne : evenKirbyColouring 3 ≠ WRT.kirbyColoring 3 := by
  intro h
  have h0 := congrArg (fun p => Polynomial.coeff p 1) h
  rw [evenKirbyColouring_three] at h0
  simp [WRT.kirbyColoring, WRT.kirbyColor, Finset.sum_range_succ, WRT.laurentVariable,
    T_pow, ← inv_pow, Polynomial.coeff_one] at h0
  have h1 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1) h0
  norm_num at h1

end Export

end
