import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.TorusBundle
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Canon.Lemmas.LaurentPolynomial.Derivative

/-!
# First properties of Conway-normalised Laurent polynomials

## Main results

* `Alexander.isConwayNormalized_iff_coeff`: the condition in terms of coefficients.
* `Alexander.isConwayNormalized_one`, `Alexander.IsConwayNormalized.mul`: the normalised
  Laurent polynomials form a submonoid.
* `Alexander.IsConwayNormalized.eq_of_associated`: two associated normalised Laurent polynomials
  are equal, so an Alexander polynomial has at most one normalised representative.
* `Alexander.IsConwayNormalized.odd_eval₂_neg_one`: the value at `T = -1` is odd.
* `Alexander.existsUnique_isConwayNormalized_of_associated_invert`: a Laurent polynomial with
  value `± 1` at `T = 1` that is symmetric up to a unit has exactly one normalised associate.

## The normalised Alexander polynomial is unique

Two Alexander polynomials of a space differ by a unit `± T ^ n` of `ℤ[T;T⁻¹]`, possibly after the
substitution `T ↦ T⁻¹`. A Conway-normalised Laurent polynomial is fixed by this substitution, and
two associated Conway-normalised Laurent polynomials are equal. So a space has at most one
Conway-normalised Alexander polynomial, and one may speak of *the* normalised Alexander polynomial
of a knot.

* `Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial`: uniqueness.
* `Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff`: the normalised
  Alexander polynomial of the unknot is `1`.
* `Alexander.eval₂_one_derivative_derivative_unknot`: its second derivative at `1` vanishes.
* `Alexander.isAlexanderPolynomial_torusBundle_and_isConwayNormalized_iff`: the normalised
  Alexander polynomial of the torus bundle over the circle with monodromy of order six is
  `T - 1 + T⁻¹`.
* `Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff`: the normalised
  Alexander polynomial of the trefoil knot `T(2, 3)` is `T - 1 + T⁻¹`.
* `Alexander.isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff`: the normalised
  Alexander polynomial of the torus knot `T(2, 5)` is `T² - T + 1 - T⁻¹ + T⁻²`.
* `Alexander.eval₂_one_derivative_derivative_torusKnot_two_three`,
  `Alexander.eval₂_one_derivative_derivative_torusKnot_two_five`: their second derivatives at `1`
  are `2` and `6`.

## Conway's change of variable

* `Alexander.IsConwayNormalized.existsUnique_aeval_eq`: a Conway-normalised Laurent polynomial
  `Δ(x)` is `C(x^{1/2} - x^{-1/2})` for exactly one polynomial `C`.
* `Alexander.IsConwayNormalized.coeff_zero_eq_one`: the constant term of `C` is `1`.
-/

open scoped LaurentPolynomial

open LaurentPolynomial

namespace Alexander

/-- A Laurent polynomial is Conway-normalised exactly when its coefficients at `T ^ (-n)` and
`T ^ n` agree for every `n` and the sum of all its coefficients is `1`. -/
theorem isConwayNormalized_iff_coeff {Δ : ℤ[T;T⁻¹]} :
    IsConwayNormalized Δ ↔
      (∀ n : ℤ, Δ.coeff (-n) = Δ.coeff n) ∧ (Δ.coeff.sum fun _ a => a) = 1 := by
  unfold IsConwayNormalized
  rw [eval₂_one_eq_sum]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h n
    have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff n) h
    simpa using h1
  · intro h
    ext n
    simpa using h n

/-- The constant `1`, the Alexander polynomial of the unknot, is Conway-normalised. -/
theorem isConwayNormalized_one : IsConwayNormalized 1 :=
  ⟨map_one _, map_one _⟩

/-- A product of Conway-normalised Laurent polynomials is Conway-normalised. -/
theorem IsConwayNormalized.mul {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁ : IsConwayNormalized Δ₁)
    (h₂ : IsConwayNormalized Δ₂) : IsConwayNormalized (Δ₁ * Δ₂) :=
  ⟨by rw [map_mul, h₁.1, h₂.1], by rw [map_mul, h₁.2, h₂.2, mul_one]⟩

/-- A Conway-normalised Laurent polynomial is not zero. -/
theorem IsConwayNormalized.ne_zero {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) : Δ ≠ 0 := by
  rintro rfl
  have h2 := h.2
  rw [map_zero] at h2
  exact zero_ne_one h2

/-- Two associated Laurent polynomials that are both Conway-normalised are equal: a class of
Laurent polynomials up to units `± T ^ k` has at most one normalised member. -/
theorem IsConwayNormalized.eq_of_associated {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁ : IsConwayNormalized Δ₁)
    (h₂ : IsConwayNormalized Δ₂) (h : Associated Δ₁ Δ₂) : Δ₁ = Δ₂ := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨n, hu | hu⟩ := int_isUnit_iff.mp u.isUnit
  · have h3 : invert (Δ₁ * (u : ℤ[T;T⁻¹])) = Δ₁ * u := h₂.1
    rw [map_mul, h₁.1, hu, invert_T] at h3
    have h4 : (T (-n) : ℤ[T;T⁻¹]) = T n := mul_left_cancel₀ h₁.ne_zero h3
    have h5 : -n = n := T_injective h4
    have h6 : n = 0 := by omega
    rw [hu, h6, T_zero, mul_one]
  · have h3 : invert (Δ₁ * (u : ℤ[T;T⁻¹])) = Δ₁ * u := h₂.1
    rw [map_mul, h₁.1, hu, map_neg, invert_T] at h3
    have h4 : (-T (-n) : ℤ[T;T⁻¹]) = -T n := mul_left_cancel₀ h₁.ne_zero h3
    have h5 : -n = n := T_injective (neg_injective h4)
    have h6 : n = 0 := by omega
    have h7 := h₂.2
    rw [hu, h6, T_zero, mul_neg, mul_one, map_neg, h₁.2] at h7
    omega

/-- The value at `T = -1` of a Conway-normalised Laurent polynomial is odd; for the Alexander
polynomial of a knot its absolute value is the determinant of the knot. -/
theorem IsConwayNormalized.odd_eval₂_neg_one {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    Odd (eval₂ (RingHom.id ℤ) (-1) Δ) := by
  have h1 := even_eval₂_neg_one_sub_eval₂_one Δ
  rw [h.2] at h1
  obtain ⟨k, hk⟩ := h1
  exact ⟨k, by omega⟩

/-- A power of a Conway-normalised Laurent polynomial is Conway-normalised. -/
theorem IsConwayNormalized.pow {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) (k : ℕ) :
    IsConwayNormalized (Δ ^ k) := by
  induction k with
  | zero => simpa using isConwayNormalized_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- An integral Laurent polynomial whose value at `T = 1` is `± 1` and which is symmetric up to
a unit, as the Alexander polynomials of knots are, is associated to exactly one Conway-normalised
Laurent polynomial. -/
theorem existsUnique_isConwayNormalized_of_associated_invert {Δ : ℤ[T;T⁻¹]}
    (h1 : IsUnit (eval₂ (RingHom.id ℤ) 1 Δ)) (hs : Associated (invert Δ) Δ) :
    ∃! Δ' : ℤ[T;T⁻¹], Associated Δ Δ' ∧ IsConwayNormalized Δ' := by
  have hev : eval₂ (RingHom.id ℤ) 1 (invert Δ) = eval₂ (RingHom.id ℤ) 1 Δ := by
    rw [eval₂_invert, inv_one]
  have hev' : eval₂ (RingHom.id ℤ) (-1) (invert Δ) = eval₂ (RingHom.id ℤ) (-1) Δ := by
    rw [eval₂_invert, inv_neg, inv_one]
  obtain ⟨u, hu⟩ := hs
  have he0 : eval₂ (RingHom.id ℤ) 1 Δ ≠ 0 := h1.ne_zero
  obtain ⟨n, hun | hun⟩ := int_isUnit_iff.mp u.isUnit
  · rw [hun] at hu
    -- the exponent is even, by evaluation at `-1`
    have hodd : Odd (eval₂ (RingHom.id ℤ) (-1) Δ) := by
      obtain ⟨k, hk⟩ := even_eval₂_neg_one_sub_eval₂_one Δ
      rcases Int.isUnit_iff.mp h1 with h | h
      · exact ⟨k, by omega⟩
      · exact ⟨k - 1, by omega⟩
    have hn : Even n := by
      by_contra hn
      have hn' : Odd n := Int.not_even_iff_odd.mp hn
      have h2 := congrArg (eval₂ (RingHom.id ℤ) (-1)) hu
      rw [map_mul, hev', eval₂_T, hn'.neg_one_zpow, Units.val_neg, Units.val_one] at h2
      have h3 : eval₂ (RingHom.id ℤ) (-1) Δ = 0 := by linarith
      rw [h3] at hodd
      exact absurd hodd (by decide)
    obtain ⟨k, hk⟩ := hn
    set e := eval₂ (RingHom.id ℤ) 1 Δ with he
    have hee : e * e = 1 := by
      rcases Int.isUnit_iff.mp h1 with h | h <;> rw [h] <;> norm_num
    have hnorm : IsConwayNormalized (C e * T (-k) * Δ) := by
      constructor
      · rw [map_mul, map_mul, invert_C, invert_T, neg_neg]
        have h4 : invert Δ = T (-n) * Δ := by
          calc invert Δ = invert Δ * T n * T (-n) := by rw [mul_assoc, ← T_add]; simp
            _ = T (-n) * Δ := by rw [hu, mul_comm]
        rw [h4, ← mul_assoc, mul_assoc (C e), ← T_add, hk]
        have h5 : k + -(k + k) = -k := by ring
        rw [h5]
      · rw [map_mul, map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one,
          RingHom.id_apply, ← he, hee]
    have hassoc : Associated Δ (C e * T (-k) * Δ) := by
      refine ⟨(h1.map C).unit * (isUnit_T (-k)).unit, ?_⟩
      rw [mul_comm]
      simp
    refine ⟨C e * T (-k) * Δ, ⟨hassoc, hnorm⟩, ?_⟩
    rintro Δ'' ⟨ha, hn''⟩
    exact hn''.eq_of_associated hnorm (ha.symm.trans hassoc)
  · exfalso
    rw [hun] at hu
    have h2 := congrArg (eval₂ (RingHom.id ℤ) 1) hu
    rw [map_mul, hev, map_neg, eval₂_T, one_zpow, Units.val_one] at h2
    apply he0
    linarith

/-! ### Uniqueness of the normalised Alexander polynomial -/

/-- A space has at most one Conway-normalised Alexander polynomial. -/
theorem IsConwayNormalized.eq_of_isAlexanderPolynomial {C : Type*} [TopologicalSpace C]
    {Δ Δ' : ℤ[T;T⁻¹]} (hΔ : IsConwayNormalized Δ) (hΔ' : IsConwayNormalized Δ')
    (h : IsAlexanderPolynomial C Δ) (h' : IsAlexanderPolynomial C Δ') : Δ = Δ' := by
  rcases h.associated_or h' with ha | ha
  · exact hΔ.eq_of_associated hΔ' ha
  · rw [hΔ'.1] at ha
    exact hΔ.eq_of_associated hΔ' ha

/-- The Conway-normalised Alexander polynomial of the unknot of the three-sphere is `1`, and no
other Laurent polynomial is one. -/
theorem isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ∧ IsConwayNormalized Δ ↔
      Δ = 1 := by
  have h1 : IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) 1 :=
    (isAlexanderPolynomial_unknot_complement_iff 1).mpr isUnit_one
  constructor
  · rintro ⟨h, hn⟩
    exact hn.eq_of_isAlexanderPolynomial isConwayNormalized_one h h1
  · rintro rfl
    exact ⟨h1, isConwayNormalized_one⟩

/-- The second derivative at `T = 1` of the Conway-normalised Alexander polynomial of the unknot
of the three-sphere is `0`. -/
theorem eval₂_one_derivative_derivative_unknot {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 0 := by
  rw [(isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff Δ).mp ⟨h, hn⟩,
    derivative_one, map_zero, map_zero]

/-- If the Alexander polynomials of a space are the associates of `P`, a Conway-normalised
associate `Δ₀` of `P` is the one Conway-normalised Alexander polynomial of the space. -/
theorem isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated {C : Type*}
    [TopologicalSpace C] {P Δ₀ : ℤ[T;T⁻¹]}
    (hP : ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial C Δ ↔ Associated Δ P)
    (hn : IsConwayNormalized Δ₀) (hassoc : Associated Δ₀ P) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ∧ IsConwayNormalized Δ ↔ Δ = Δ₀ := by
  constructor
  · rintro ⟨h, hΔ⟩
    exact hΔ.eq_of_associated hn (((hP Δ).1 h).trans hassoc.symm)
  · rintro rfl
    exact ⟨(hP _).2 hassoc, hn⟩

/-- The Laurent polynomial `T - 1 + T⁻¹` is Conway-normalised. -/
theorem isConwayNormalized_T_sub_one_add_T_neg :
    IsConwayNormalized (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) := by
  constructor
  · simp only [map_add, map_sub, map_one, invert_T, neg_neg]; ring
  · simp

/-- The Laurent polynomial `T - 1 + T⁻¹` is `T⁻¹ (T² - T + 1)`, an associate of `T² - T + 1`. -/
theorem associated_T_sub_one_add_T_neg :
    Associated (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) (T 2 - T 1 + 1) := by
  refine ⟨(isUnit_T 1).unit, ?_⟩
  simp only [IsUnit.unit_spec, add_mul, sub_mul, one_mul, ← T_add]
  norm_num

/-- The torus bundle over the circle with monodromy `!![0, -1; 1, 1]` has exactly one
Conway-normalised Alexander polynomial, the Laurent polynomial `T - 1 + T⁻¹`. -/
theorem isAlexanderPolynomial_torusBundle_and_isConwayNormalized_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial TorusBundle.Space Δ ∧ IsConwayNormalized Δ ↔ Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated
    TorusBundle.isAlexanderPolynomial_space_iff isConwayNormalized_T_sub_one_add_T_neg
    associated_T_sub_one_add_T_neg Δ

/-! ### The torus knots `T(2, 3)` and `T(2, 5)` -/

/-- **The normalised Alexander polynomial of the trefoil.**  The complement of the torus knot
`T(2, 3)` has exactly one Conway-normalised Alexander polynomial, `T - 1 + T⁻¹`. -/
theorem isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff
    (h : Int.gcd 2 3 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated
    (isAlexanderPolynomial_torusKnot_two_three_complement_iff h)
    isConwayNormalized_T_sub_one_add_T_neg associated_T_sub_one_add_T_neg Δ

/-- The mirror image `T(-3, 2)` of the trefoil has the same Conway-normalised Alexander
polynomial `T - 1 + T⁻¹`, and no other. -/
theorem isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff
    (h : Int.gcd (-3) 2 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot (-3) 2 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated
    (isAlexanderPolynomial_torusKnot_neg_three_two_complement_iff h)
    isConwayNormalized_T_sub_one_add_T_neg associated_T_sub_one_add_T_neg Δ

/-- The complement of the torus knot `T(2, 5)` has exactly one Conway-normalised Alexander
polynomial, `T² - T + 1 - T⁻¹ + T⁻²`. -/
theorem isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff
    (h : Int.gcd 2 5 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ ∧ IsConwayNormalized Δ ↔
      Δ = T 2 - T 1 + 1 - T (-1) + T (-2) := by
  refine isAlexanderPolynomial_and_isConwayNormalized_iff_of_associated
    (isAlexanderPolynomial_torusKnot_two_five_complement_iff h) ?_ ⟨(isUnit_T 2).unit, ?_⟩ Δ
  · constructor
    · simp only [map_add, map_sub, map_one, invert_T, neg_neg]; ring
    · simp
  · simp only [IsUnit.unit_spec, add_mul, sub_mul, one_mul, ← T_add]
    norm_num

/-- The second derivative at `T = 1` of the Conway-normalised Alexander polynomial of the trefoil
knot `T(2, 3)` is `2`. -/
theorem eval₂_one_derivative_derivative_torusKnot_two_three (h : Int.gcd 2 3 = 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 2 := by
  rw [(isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ).mp ⟨hΔ, hn⟩]
  simp only [map_add, map_sub, derivative_TB, derivative_one, map_zsmul, eval₂_T, one_zpow,
    Units.val_one, map_zero]
  norm_num

/-- The second derivative at `T = 1` of the Conway-normalised Alexander polynomial of the torus
knot `T(2, 5)` is `6`. -/
theorem eval₂_one_derivative_derivative_torusKnot_two_five (h : Int.gcd 2 5 = 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ)
    (hn : IsConwayNormalized Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 6 := by
  rw [(isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h Δ).mp ⟨hΔ, hn⟩]
  simp only [map_add, map_sub, derivative_TB, derivative_one, map_zsmul, eval₂_T, one_zpow,
    Units.val_one, map_zero]
  norm_num

/-! ### Conway's change of variable -/

/-- The value at `T = 1` is not changed by doubling all exponents. -/
theorem eval₂_one_mapDomain_two_mul (p : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) 1 (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      eval₂ (RingHom.id ℤ) 1 p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [mapDomain_two_mul_C_mul_T]; simp

/-- Conway's change of variable `z = x^{1/2} - x^{-1/2}`: a Conway-normalised Laurent polynomial
`Δ(x)` is `C(x^{1/2} - x^{-1/2})` for exactly one polynomial `C`. With `T` for `x^{1/2}` this
reads `C(T - T⁻¹) = Δ(T²)`, where `Δ(T²)` is `Δ` with all exponents doubled. -/
theorem IsConwayNormalized.existsUnique_aeval_eq {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ) :
    ∃! C : Polynomial ℤ, Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_mapDomain_of_invert_eq h.1
  exact ⟨C, hC, fun C' hC' => aeval_T_sub_T_neg_injective (hC'.trans hC.symm)⟩

/-- The polynomial `C` with `C(T - T⁻¹) = Δ(T²)` of a Conway-normalised Laurent polynomial `Δ`
has constant term `1`. -/
theorem IsConwayNormalized.coeff_zero_eq_one {Δ : ℤ[T;T⁻¹]} (h : IsConwayNormalized Δ)
    {C : Polynomial ℤ} (hC : Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ) : C.coeff 0 = 1 := by
  have h1 := congrArg (eval₂ (RingHom.id ℤ) 1) hC
  rw [eval₂_one_mapDomain_two_mul, h.2] at h1
  rw [← h1, Polynomial.aeval_def, Polynomial.hom_eval₂, map_sub, eval₂_T, eval₂_T]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_at_zero]

end Alexander
