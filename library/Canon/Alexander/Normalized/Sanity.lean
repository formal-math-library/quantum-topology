import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.ConwayNormalized

/-!
# Tests for the Conway normalisation of Alexander polynomials

* Examples: the normalised Alexander polynomials of the unknot, the trefoil, the figure-eight
  knot, the torus knot `T(2,5)` and the knot `5₂`.
* Non-examples: `0`; the unit `T`; the polynomial form `T² - T + 1` of the trefoil polynomial;
  the negative of the normalised trefoil polynomial; the symmetric `T + T⁻¹`, of value `2`.
* Properties: the condition on coefficients; products and powers; a normalised Laurent
  polynomial is the only normalised member of its class up to units, and a Laurent polynomial
  with value `± 1` at `T = 1` that is symmetric up to a unit has exactly one normalised
  associate; the value at `T = -1` is odd.
* Conway's change of variable: a normalised Laurent polynomial `Δ(x)` is
  `C(x^{1/2} - x^{-1/2})` for exactly one polynomial `C`, whose constant term is `1`.
* Alexander polynomials of spaces: a space has at most one normalised Alexander polynomial; the
  normalised Alexander polynomial of the unknot of the three-sphere is `1`; the other Alexander
  polynomials of the unknot, such as `-1` and `T`, are not normalised; the normalised Alexander
  polynomial of the torus bundle over the circle with monodromy of order six is `T - 1 + T⁻¹`.
* Knots: the trefoil knot `T(2, 3)` and its mirror image have the one normalised Alexander
  polynomial `T - 1 + T⁻¹`, while their Alexander polynomials `T² - T + 1` and `-(T - 1 + T⁻¹)`
  are not normalised and the normalised `1` is not an Alexander polynomial of the trefoil; the
  torus knot `T(2, 5)` has the one normalised Alexander polynomial `T² - T + 1 - T⁻¹ + T⁻²`; the
  second derivatives at `T = 1` of the normalised Alexander polynomials of the unknot, the
  trefoil and `T(2, 5)` are `0`, `2` and `6`.
-/

namespace Alexander.NormalizedSanity

open scoped LaurentPolynomial

open LaurentPolynomial

/-! ### Examples -/

/-- The Alexander polynomial `1` of the unknot is normalised. -/
theorem isConwayNormalized_unknot : IsConwayNormalized 1 :=
  isConwayNormalized_one

/-- The Alexander polynomial `T - 1 + T⁻¹` of the trefoil is normalised. -/
theorem isConwayNormalized_trefoil : IsConwayNormalized (T 1 - 1 + T (-1)) := by
  constructor
  · simp only [map_add, map_sub, map_one, invert_T, neg_neg]; ring
  · simp

/-- The Alexander polynomial `-T + 3 - T⁻¹` of the figure-eight knot is normalised. -/
theorem isConwayNormalized_figureEight : IsConwayNormalized (-T 1 + 3 - T (-1)) := by
  constructor
  · simp only [map_add, map_sub, map_neg, map_ofNat, invert_T, neg_neg]; ring
  · simp [map_ofNat]

/-- The Alexander polynomial `T² - T + 1 - T⁻¹ + T⁻²` of the torus knot `T(2,5)` is
normalised. -/
theorem isConwayNormalized_torusKnot_two_five :
    IsConwayNormalized (T 2 - T 1 + 1 - T (-1) + T (-2)) := by
  constructor
  · simp only [map_add, map_sub, map_one, invert_T, neg_neg]; ring
  · simp

/-- The Alexander polynomial `2T - 3 + 2T⁻¹` of the knot `5₂` is normalised. -/
theorem isConwayNormalized_five_two : IsConwayNormalized (2 * T 1 - 3 + 2 * T (-1)) := by
  constructor
  · simp only [map_add, map_sub, map_mul, map_ofNat, invert_T, neg_neg]; ring
  · simp [map_ofNat]

/-! ### Non-examples -/

/-- Zero is not normalised. -/
theorem not_isConwayNormalized_zero : ¬ IsConwayNormalized 0 :=
  fun h => h.ne_zero rfl

/-- The unit `T` has value `1` at `T = 1` but is not symmetric. -/
theorem not_isConwayNormalized_T : ¬ IsConwayNormalized (T 1) := by
  rw [isConwayNormalized_iff_coeff]
  rintro ⟨h, -⟩
  have h1 := h 1
  simp at h1

/-- The polynomial `T² - T + 1`, an Alexander polynomial of the trefoil, is not the normalised
one. -/
theorem not_isConwayNormalized_trefoil_polynomial : ¬ IsConwayNormalized (T 2 - T 1 + 1) := by
  rw [isConwayNormalized_iff_coeff]
  rintro ⟨h, -⟩
  have h1 := h 2
  have c1 : ∀ m : ℤ, m ≠ 0 → (1 : ℤ[T;T⁻¹]).coeff m = 0 := by
    intro m hm
    rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (Ne.symm hm)]
  simp [c1] at h1

/-- The negative of the normalised trefoil polynomial is symmetric, but its value at `T = 1` is
`-1`. -/
theorem not_isConwayNormalized_neg_trefoil : ¬ IsConwayNormalized (-(T 1 - 1 + T (-1))) := by
  rintro ⟨-, h⟩
  simp at h

/-- The symmetric Laurent polynomial `T + T⁻¹` has value `2` at `T = 1`. -/
theorem not_isConwayNormalized_T_add_T_neg : ¬ IsConwayNormalized (T 1 + T (-1)) := by
  rintro ⟨-, h⟩
  simp at h

/-! ### Properties -/

/-- The condition in terms of coefficients: those of `T ^ (-n)` and `T ^ n` agree, and all
coefficients add up to `1`. -/
theorem isConwayNormalized_iff_coeff_symm_and_sum {Δ : ℤ[T;T⁻¹]} :
    IsConwayNormalized Δ ↔
      (∀ n : ℤ, Δ.coeff (-n) = Δ.coeff n) ∧ (Δ.coeff.sum fun _ a => a) = 1 :=
  isConwayNormalized_iff_coeff

/-- A normalised Laurent polynomial is not zero. -/
theorem ne_zero_of_isConwayNormalized {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) : Δ ≠ 0 :=
  h.ne_zero

/-- Products of normalised Laurent polynomials are normalised (connected sums of knots). -/
theorem isConwayNormalized_mul {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁ : IsConwayNormalized Δ₁)
    (h₂ : IsConwayNormalized Δ₂) : IsConwayNormalized (Δ₁ * Δ₂) :=
  h₁.mul h₂

/-- Powers of normalised Laurent polynomials are normalised. -/
theorem isConwayNormalized_pow {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) (k : ℕ) :
    IsConwayNormalized (Δ ^ k) :=
  h.pow k

/-- Uniqueness: two normalised Laurent polynomials that differ by a unit are equal. -/
theorem eq_of_isConwayNormalized_of_associated {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁ : IsConwayNormalized Δ₁)
    (h₂ : IsConwayNormalized Δ₂) (h : Associated Δ₁ Δ₂) : Δ₁ = Δ₂ :=
  h₁.eq_of_associated h₂ h

/-- Existence and uniqueness: a Laurent polynomial with value `± 1` at `T = 1` that agrees with
its image under `T ↦ T⁻¹` up to a unit has exactly one normalised associate. -/
theorem existsUnique_isConwayNormalized_associated {Δ : ℤ[T;T⁻¹]}
    (h1 : IsUnit (eval₂ (RingHom.id ℤ) 1 Δ)) (hs : Associated (invert Δ) Δ) :
    ∃! Δ' : ℤ[T;T⁻¹], Associated Δ Δ' ∧ IsConwayNormalized Δ' :=
  existsUnique_isConwayNormalized_of_associated_invert h1 hs

/-- The negative of a normalised Laurent polynomial is never normalised. -/
theorem not_isConwayNormalized_neg {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    ¬ IsConwayNormalized (-Δ) := by
  rintro ⟨-, h'⟩
  have h2 := h.2
  rw [map_neg, h2] at h'
  omega

/-- A normalised Laurent polynomial times a power of the variable is normalised only for the
power `T ^ 0 = 1`. -/
theorem eq_zero_of_isConwayNormalized_T_mul {Δ : ℤ[T;T⁻¹]} {n : ℤ} (h : IsConwayNormalized Δ)
    (h' : IsConwayNormalized (T n * Δ)) : n = 0 := by
  have hassoc : Associated Δ (T n * Δ) := ⟨(isUnit_T n).unit, by rw [mul_comm]; rfl⟩
  have h2 : Δ = T n * Δ := h.eq_of_associated h' hassoc
  have h3 : (T 0 : ℤ[T;T⁻¹]) * Δ = T n * Δ := by rw [T_zero, one_mul]; exact h2
  exact (T_injective (mul_right_cancel₀ h.ne_zero h3)).symm

/-- The only normalised Laurent polynomial in the class of `T² - T + 1` up to units is
`T - 1 + T⁻¹`. -/
theorem eq_trefoil_of_associated_of_isConwayNormalized {Δ : ℤ[T;T⁻¹]}
    (h : Associated (T 2 - T 1 + 1) Δ) (hΔ : IsConwayNormalized Δ) : Δ = T 1 - 1 + T (-1) := by
  have hassoc : Associated (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) (T 1 - 1 + T (-1)) := by
    refine ⟨(isUnit_T (-1)).unit, ?_⟩
    simp only [IsUnit.unit_spec, add_mul, sub_mul, one_mul, ← T_add]
    norm_num
  exact hΔ.eq_of_associated isConwayNormalized_trefoil (h.symm.trans hassoc)

/-- The value at `T = -1` of a normalised Laurent polynomial is odd. -/
theorem odd_eval₂_neg_one_of_isConwayNormalized {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    Odd (eval₂ (RingHom.id ℤ) (-1) Δ) :=
  h.odd_eval₂_neg_one

/-- The normalised trefoil polynomial takes the value `-3` at `T = -1`: the determinant of the
trefoil is `3`. -/
theorem eval₂_neg_one_trefoil : eval₂ (RingHom.id ℤ) (-1) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = -3 := by
  simp

/-- The normalised figure-eight polynomial takes the value `5` at `T = -1`. -/
theorem eval₂_neg_one_figureEight :
    eval₂ (RingHom.id ℤ) (-1) (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]) = 5 := by
  simp [map_ofNat]

/-! ### Conway's change of variable -/

/-- Conway's change of variable `z = x^{1/2} - x^{-1/2}`: a normalised Laurent polynomial `Δ(x)`
is `C(x^{1/2} - x^{-1/2})` for exactly one polynomial `C`. With `T` for `x^{1/2}` the relation
reads `C(T - T⁻¹) = Δ(T²)`, where `Δ(T²)` is `Δ` with all exponents doubled. -/
theorem existsUnique_aeval_eq_of_isConwayNormalized {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    ∃! C : Polynomial ℤ, Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ :=
  h.existsUnique_aeval_eq

/-- The polynomial `C` with `C(T - T⁻¹) = Δ(T²)` of a normalised Laurent polynomial `Δ` has
constant term `1`. -/
theorem coeff_zero_eq_one_of_isConwayNormalized {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ)
    {C : Polynomial ℤ} (hC : Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ) : C.coeff 0 = 1 :=
  h.coeff_zero_eq_one hC

/-- For the normalised trefoil polynomial `T - 1 + T⁻¹` the polynomial `C` is `1 + z²`. -/
theorem aeval_trefoil :
    Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (1 + Polynomial.X ^ 2 : Polynomial ℤ) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) := by
  have hT : ∀ n : ℤ, AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (T n : ℤ[T;T⁻¹]) =
      T (2 * n) := fun n => AddMonoidAlgebra.mapDomain_single
  have e : (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + C (-1) * T 0 + T (-1) := by
    simp only [T_zero, mul_one, map_neg, map_one]; ring
  have h1 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; exact T_zero
  have h3 : (T 1 * T 1 : ℤ[T;T⁻¹]) = T 2 := by rw [← T_add]; rfl
  have h4 : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; rfl
  rw [e, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add, hT, hT,
    mapDomain_two_mul_C_mul_T]
  simp only [map_add, map_one, map_pow, Polynomial.aeval_X, mul_zero, T_zero, mul_one, map_neg]
  norm_num
  linear_combination h3 + h4 - 2 * h1

/-! ### Alexander polynomials of spaces -/

/-- A space has at most one normalised Alexander polynomial: two Alexander polynomials of one
space that are both normalised are equal. -/
theorem eq_of_isAlexanderPolynomial_of_isConwayNormalized {C : Type*} [TopologicalSpace C]
    {Δ Δ' : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) (h' : IsAlexanderPolynomial C Δ')
    (hΔ : IsConwayNormalized Δ) (hΔ' : IsConwayNormalized Δ') : Δ = Δ' :=
  hΔ.eq_of_isAlexanderPolynomial hΔ' h h'

/-- The unknot of the three-sphere has exactly one normalised Alexander polynomial, the constant
`1`. -/
theorem isAlexanderPolynomial_unknot_and_isConwayNormalized_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ∧ IsConwayNormalized Δ ↔ Δ = 1 :=
  isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff Δ

/-- The Laurent polynomial `-1` is an Alexander polynomial of the unknot that is not
normalised. -/
theorem isAlexanderPolynomial_unknot_neg_one_and_not_isConwayNormalized :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (-1) ∧
      ¬ IsConwayNormalized (-1 : ℤ[T;T⁻¹]) :=
  ⟨(isAlexanderPolynomial_unknot_complement_iff (-1)).mpr isUnit_one.neg,
    not_isConwayNormalized_neg isConwayNormalized_one⟩

/-- The Laurent polynomial `T` is an Alexander polynomial of the unknot that is not
normalised. -/
theorem isAlexanderPolynomial_unknot_T_and_not_isConwayNormalized :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (T 1) ∧
      ¬ IsConwayNormalized (T 1 : ℤ[T;T⁻¹]) :=
  ⟨(isAlexanderPolynomial_unknot_complement_iff (T 1)).mpr (isUnit_T 1),
    not_isConwayNormalized_T⟩

/-- The torus bundle over the circle with monodromy `!![0, -1; 1, 1]`, of order six, has exactly
one normalised Alexander polynomial, the Laurent polynomial `T - 1 + T⁻¹`. -/
theorem isAlexanderPolynomial_torusBundle_and_isConwayNormalized_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial TorusBundle.Space Δ ∧ IsConwayNormalized Δ ↔ Δ = T 1 - 1 + T (-1) :=
  Alexander.isAlexanderPolynomial_torusBundle_and_isConwayNormalized_iff Δ

/-- The Laurent polynomial `T² - T + 1` is an Alexander polynomial of that torus bundle and is
not normalised. -/
theorem isAlexanderPolynomial_torusBundle_and_not_isConwayNormalized :
    IsAlexanderPolynomial TorusBundle.Space (T 2 - T 1 + 1) ∧
      ¬ IsConwayNormalized (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) :=
  ⟨TorusBundle.isAlexanderPolynomial_space, not_isConwayNormalized_trefoil_polynomial⟩

/-! ### Knots -/

/-- The trefoil knot, the torus knot `T(2, 3)` of the three-sphere, has exactly one normalised
Alexander polynomial, the Laurent polynomial `T - 1 + T⁻¹`. -/
theorem isAlexanderPolynomial_trefoil_and_isConwayNormalized_iff (h : Int.gcd 2 3 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ

/-- The Laurent polynomial `T² - T + 1` is an Alexander polynomial of the trefoil knot that is
not normalised. -/
theorem isAlexanderPolynomial_trefoil_and_not_isConwayNormalized (h : Int.gcd 2 3 = 1) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement (T 2 - T 1 + 1) ∧
      ¬ IsConwayNormalized (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) :=
  ⟨(isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).2 (Associated.refl _),
    not_isConwayNormalized_trefoil_polynomial⟩

/-- The Laurent polynomial `-(T - 1 + T⁻¹)`, of value `-1` at `T = 1`, is an Alexander polynomial
of the trefoil knot that is not normalised. -/
theorem isAlexanderPolynomial_trefoil_neg_and_not_isConwayNormalized (h : Int.gcd 2 3 = 1) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement (-(T 1 - 1 + T (-1))) ∧
      ¬ IsConwayNormalized (-(T 1 - 1 + T (-1)) : ℤ[T;T⁻¹]) :=
  ⟨(isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).2
    ((Associated.refl _).neg_left.trans associated_T_sub_one_add_T_neg),
    not_isConwayNormalized_neg_trefoil⟩

/-- The constant `1`, the normalised Alexander polynomial of the unknot, is normalised and is not
an Alexander polynomial of the trefoil knot. -/
theorem isConwayNormalized_one_and_not_isAlexanderPolynomial_trefoil (h : Int.gcd 2 3 = 1) :
    IsConwayNormalized (1 : ℤ[T;T⁻¹]) ∧
      ¬ IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement 1 :=
  ⟨isConwayNormalized_one,
    not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit h isUnit_one⟩

/-- The mirror image `T(-3, 2)` of the trefoil knot has the same normalised Alexander polynomial
`T - 1 + T⁻¹`, and no other. -/
theorem isAlexanderPolynomial_mirror_trefoil_and_isConwayNormalized_iff
    (h : Int.gcd (-3) 2 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot (-3) 2 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff h Δ

/-- The torus knot `T(2, 5)` of the three-sphere has exactly one normalised Alexander
polynomial, the Laurent polynomial `T² - T + 1 - T⁻¹ + T⁻²`. -/
theorem isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff
    (h : Int.gcd 2 5 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 2 - T 1 + 1 - T (-1) + T (-2) :=
  Alexander.isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h Δ

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the unknot
is `0`. -/
theorem eval₂_one_derivative_derivative_of_unknot {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 0 :=
  eval₂_one_derivative_derivative_unknot hΔ hn

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the trefoil knot
is `2`. -/
theorem eval₂_one_derivative_derivative_of_trefoil (h : Int.gcd 2 3 = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 2 :=
  eval₂_one_derivative_derivative_torusKnot_two_three h hΔ hn

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the torus knot
`T(2, 5)` is `6`. -/
theorem eval₂_one_derivative_derivative_of_torusKnot_two_five (h : Int.gcd 2 5 = 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 6 :=
  eval₂_one_derivative_derivative_torusKnot_two_five h hΔ hn

end Alexander.NormalizedSanity
