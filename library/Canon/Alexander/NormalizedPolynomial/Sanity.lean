import Canon.Alexander.NormalizedPolynomial
import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.ComplementaryLemmas.AlexanderDiagram

/-!
# Tests for the normalised Alexander polynomial

* The normalised Alexander polynomials of a space are its Alexander polynomials that satisfy the
  two normalising conditions of `Alexander.IsConwayNormalized`.
* Uniqueness: a space has at most one normalised Alexander polynomial; with a normalised
  Alexander polynomial `Δ`, neither `-Δ` nor `T ^ n * Δ` for `n ≠ 0` is one; a knot of the
  three-sphere has exactly one.
* Values: the normalised Alexander polynomial of the unknot is `1`, that of the trefoil knot
  `T(2, 3)` and of its mirror image is `T - 1 + T⁻¹`, that of the torus knot `T(2, 5)` is
  `T² - T + 1 - T⁻¹ + T⁻²`; the normalised Alexander polynomial of the torus bundle over the
  circle with monodromy of order six is `T - 1 + T⁻¹`; the second derivatives at `T = 1` of the
  normalised Alexander polynomials of the unknot, the trefoil and `T(2, 5)` are `0`, `2`
  and `6`.
* Braids and diagrams: the normalised Alexander polynomial of a knot of the three-sphere is the
  polynomial of the Burau matrix of every braid that closes to the knot, and at `T = t ^ 2` the
  symmetrised Alexander polynomial that Conway's relations give to every diagram of the knot.
* Derivatives: the first derivative of a normalised Alexander polynomial
  `a₀ + ∑_{n > 0} aₙ (T ^ n + T ^ (-n))` vanishes at `T = 1`, and its second derivative at
  `T = 1` is `2 ∑_{n > 0} n² aₙ`.
* Non-examples: the Alexander polynomials `-1` and `T` of the unknot, `T² - T + 1` and
  `-(T - 1 + T⁻¹)` of the trefoil, and `T² - T + 1` of the torus bundle are not normalised; the
  constant `1` satisfies the two normalising conditions and is not a normalised Alexander
  polynomial of the trefoil.
-/

namespace Alexander.NormalizedPolynomialSanity

open scoped LaurentPolynomial Manifold

open LaurentPolynomial

/-! ### The two normalising conditions -/

/-- The normalised Alexander polynomials of a space are its Alexander polynomials that are
Conway-normalised Laurent polynomials. -/
theorem isNormalizedAlexanderPolynomial_iff_isConwayNormalized {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} :
    IsNormalizedAlexanderPolynomial C Δ ↔ IsAlexanderPolynomial C Δ ∧ IsConwayNormalized Δ :=
  Iff.rfl

/-- In terms of coefficients: a normalised Alexander polynomial of a space is an Alexander
polynomial of it in which the coefficients of `T ^ (-n)` and `T ^ n` agree for every `n`, and
whose coefficients add up to `1`. -/
theorem isNormalizedAlexanderPolynomial_iff_coeff {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} :
    IsNormalizedAlexanderPolynomial C Δ ↔ IsAlexanderPolynomial C Δ ∧
      (∀ n : ℤ, Δ.coeff (-n) = Δ.coeff n) ∧ (Δ.coeff.sum fun _ a => a) = 1 :=
  and_congr_right fun _ => isConwayNormalized_iff_coeff

/-! ### Uniqueness -/

/-- A space has at most one normalised Alexander polynomial. -/
theorem eq_of_isNormalizedAlexanderPolynomial {C : Type*} [TopologicalSpace C]
    {Δ Δ' : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial C Δ)
    (h' : IsNormalizedAlexanderPolynomial C Δ') : Δ = Δ' :=
  IsConwayNormalized.eq_of_isAlexanderPolynomial h.2 h'.2 h.1 h'.1

/-- A normalised Alexander polynomial of a space is not zero, and neither its negative nor its
product with a non-trivial power of the variable is a normalised Alexander polynomial of the
space. -/
theorem IsNormalizedAlexanderPolynomial.ne_zero_and_not_neg {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial C Δ) :
    Δ ≠ 0 ∧ ¬ IsNormalizedAlexanderPolynomial C (-Δ) ∧
      ∀ n : ℤ, IsNormalizedAlexanderPolynomial C (T n * Δ) → n = 0 := by
  have hΔ : IsConwayNormalized Δ := h.2
  refine ⟨hΔ.ne_zero, fun h' => ?_, fun n h' => ?_⟩
  · have h1 : eval₂ (RingHom.id ℤ) 1 (-Δ) = 1 := h'.2.2
    have h2 : eval₂ (RingHom.id ℤ) 1 Δ = 1 := h.2.2
    rw [map_neg, h2] at h1
    omega
  · have hn : IsConwayNormalized (T n * Δ) := h'.2
    have hassoc : Associated Δ (T n * Δ) := ⟨(isUnit_T n).unit, by rw [mul_comm]; rfl⟩
    have h3 : (T 0 : ℤ[T;T⁻¹]) * Δ = T n * Δ := by
      rw [T_zero, one_mul]
      exact hΔ.eq_of_associated hn hassoc
    exact (T_injective (mul_right_cancel₀ hΔ.ne_zero h3)).symm

/-- A knot of the three-sphere has exactly one normalised Alexander polynomial. -/
theorem existsUnique_isNormalizedAlexanderPolynomial_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ :=
  existsUnique_isAlexanderPolynomial_and_isConwayNormalized K

/-! ### Values -/

/-- The unknot of the three-sphere has exactly one normalised Alexander polynomial, the constant
`1`. -/
theorem isNormalizedAlexanderPolynomial_unknot_iff (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ ↔ Δ = 1 :=
  isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff Δ

/-- The trefoil knot, the torus knot `T(2, 3)` of the three-sphere, has exactly one normalised
Alexander polynomial, the Laurent polynomial `T - 1 + T⁻¹`. -/
theorem isNormalizedAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ

/-- The mirror image `T(-3, 2)` of the trefoil knot has the same normalised Alexander polynomial
`T - 1 + T⁻¹`, and no other. -/
theorem isNormalizedAlexanderPolynomial_mirror_trefoil_iff (h : Int.gcd (-3) 2 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot (-3) 2 h).complement Δ ↔
      Δ = T 1 - 1 + T (-1) :=
  isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff h Δ

/-- The torus knot `T(2, 5)` of the three-sphere has exactly one normalised Alexander
polynomial, the Laurent polynomial `T² - T + 1 - T⁻¹ + T⁻²`. -/
theorem isNormalizedAlexanderPolynomial_torusKnot_two_five_iff (h : Int.gcd 2 5 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ ↔
      Δ = T 2 - T 1 + 1 - T (-1) + T (-2) :=
  Alexander.isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h Δ

/-- The torus bundle over the circle with monodromy `!![0, -1; 1, 1]`, of order six, has exactly
one normalised Alexander polynomial, the Laurent polynomial `T - 1 + T⁻¹`. -/
theorem isNormalizedAlexanderPolynomial_torusBundle_iff (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial TorusBundle.Space Δ ↔ Δ = T 1 - 1 + T (-1) :=
  Alexander.isAlexanderPolynomial_torusBundle_and_isConwayNormalized_iff Δ

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the unknot
is `0`. -/
theorem eval₂_one_derivative_derivative_of_unknot {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 0 :=
  eval₂_one_derivative_derivative_unknot hΔ.1 hΔ.2

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the trefoil knot
is `2`. -/
theorem eval₂_one_derivative_derivative_of_trefoil (h : Int.gcd 2 3 = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 2 :=
  eval₂_one_derivative_derivative_torusKnot_two_three h hΔ.1 hΔ.2

/-- The second derivative at `T = 1` of the normalised Alexander polynomial of the torus knot
`T(2, 5)` is `6`. -/
theorem eval₂_one_derivative_derivative_of_torusKnot_two_five (h : Int.gcd 2 5 = 1)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) = 6 :=
  eval₂_one_derivative_derivative_torusKnot_two_five h hΔ.1 hΔ.2

/-! ### Braids and diagrams -/

/-- The normalised Alexander polynomial of a knot that is a closure of the braid `β` is the
polynomial of the Burau matrix of `β`. -/
theorem isNormalizedAlexanderPolynomial_iff_eq_burau
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    {β : Braid.BraidGroup n} (hK : K.IsotopicB k.toSphere) (hβ : Braid.IsClosure β k)
    (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥K.complement Δ ↔ Δ = Burau.alexander β := by
  refine ⟨fun h => IsConwayNormalized.eq_alexander_of_isClosure h.2 h.1 hK hβ, ?_⟩
  rintro rfl
  exact ⟨(isAlexanderPolynomial_iff_of_isClosure hK hβ _).2 ⟨0, Or.inl (by simp)⟩,
    invert_alexander_of_isClosure hβ, eval₂_one_alexander_of_isClosure hβ⟩

/-- Every diagram of a knot determines the normalised Alexander polynomial `Δ` of the knot: the
symmetrised Alexander polynomial of the diagram, in the variable `T = t ^ (1 / 2)`, is
`Δ (T ^ 2)`. -/
theorem isNormalizedAlexanderPolynomial_iff_symmetrizedAlexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : Diagram.PD}
    {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥K.complement Δ ↔
      LinkPoly.symmetrizedAlexander P o = AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ := by
  have key {Δ : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial ↥K.complement Δ) :=
    ComplementaryLemmas.AlexanderDiagram.symmetrizedAlexander_eq_mapDomain hP h.1 h.2
  refine ⟨key, fun h => ?_⟩
  obtain ⟨Δ', h', -⟩ := existsUnique_isNormalizedAlexanderPolynomial_knot K
  have hinj : Function.Injective fun j : ℤ => 2 * j := fun i j h => by simpa using h
  rwa [AddMonoidAlgebra.mapDomain_injective hinj (h.symm.trans (key h'))]

/-! ### Derivatives -/

/-- The first derivative of a normalised Alexander polynomial vanishes at `T = 1`. -/
theorem eval₂_one_derivative_of_isNormalizedAlexanderPolynomial {C : Type*}
    [TopologicalSpace C] {Δ : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial C Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative Δ) = 0 :=
  eval₂_one_derivative_of_invert_eq h.2.1

/-- The second derivative at `T = 1` of a normalised Alexander polynomial
`a₀ + ∑_{n > 0} aₙ (T ^ n + T ^ (-n))` is `2 ∑_{n > 0} n² aₙ`. -/
theorem eval₂_one_derivative_derivative_of_isNormalizedAlexanderPolynomial {C : Type*}
    [TopologicalSpace C] {Δ : ℤ[T;T⁻¹]} (h : IsNormalizedAlexanderPolynomial C Δ) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) =
      2 * Δ.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0 :=
  eval₂_one_derivative_derivative_of_invert_eq h.2.1

/-! ### Non-examples -/

/-- The Laurent polynomial `-1` is an Alexander polynomial of the unknot, and not its normalised
one. -/
theorem isAlexanderPolynomial_unknot_neg_one_and_not_isNormalizedAlexanderPolynomial :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (-1) ∧
      ¬ IsNormalizedAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (-1) :=
  ⟨(isAlexanderPolynomial_unknot_complement_iff (-1)).mpr isUnit_one.neg, fun h => by
    have h1 : eval₂ (RingHom.id ℤ) 1 (-1 : ℤ[T;T⁻¹]) = 1 := h.2.2
    simp at h1⟩

/-- The Laurent polynomial `T` is an Alexander polynomial of the unknot, and not its normalised
one: it is not symmetric. -/
theorem isAlexanderPolynomial_unknot_T_and_not_isNormalizedAlexanderPolynomial :
    IsAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (T 1) ∧
      ¬ IsNormalizedAlexanderPolynomial ↥(Knot.unknot.toSphere.complement) (T 1) :=
  ⟨(isAlexanderPolynomial_unknot_complement_iff (T 1)).mpr (isUnit_T 1), fun h => by
    have h1 : invert (T 1 : ℤ[T;T⁻¹]) = T 1 := h.2.1
    rw [invert_T] at h1
    have h2 := T_injective h1
    omega⟩

/-- The Laurent polynomial `T² - T + 1` is an Alexander polynomial of the trefoil knot, and not
its normalised one: it is symmetric only up to the unit `T²`. -/
theorem isAlexanderPolynomial_trefoil_and_not_isNormalizedAlexanderPolynomial
    (h : Int.gcd 2 3 = 1) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement (T 2 - T 1 + 1) ∧
      ¬ IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement (T 2 - T 1 + 1) := by
  refine ⟨(isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).2 (Associated.refl _),
    fun h' => ?_⟩
  have h1 := (isNormalizedAlexanderPolynomial_trefoil_iff h _).1 h'
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h1
  have c1 : ∀ m : ℤ, m ≠ 0 → (1 : ℤ[T;T⁻¹]).coeff m = 0 := by
    intro m hm
    rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (Ne.symm hm)]
  simp [c1] at h2

/-- The Laurent polynomial `-(T - 1 + T⁻¹)`, of value `-1` at `T = 1`, is an Alexander polynomial
of the trefoil knot, and not its normalised one. -/
theorem isAlexanderPolynomial_trefoil_neg_and_not_isNormalizedAlexanderPolynomial
    (h : Int.gcd 2 3 = 1) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement (-(T 1 - 1 + T (-1))) ∧
      ¬ IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement
        (-(T 1 - 1 + T (-1))) := by
  refine ⟨(isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).2
    ((Associated.refl _).neg_left.trans associated_T_sub_one_add_T_neg), fun h' => ?_⟩
  have h1 : eval₂ (RingHom.id ℤ) 1 (-(T 1 - 1 + T (-1)) : ℤ[T;T⁻¹]) = 1 := h'.2.2
  simp at h1

/-- The constant `1`, the normalised Alexander polynomial of the unknot, is symmetric and has
the value `1` at `T = 1`, and it is not a normalised Alexander polynomial of the trefoil knot:
it is not an Alexander polynomial of the trefoil knot at all. -/
theorem not_isNormalizedAlexanderPolynomial_trefoil_one (h : Int.gcd 2 3 = 1) :
    invert (1 : ℤ[T;T⁻¹]) = 1 ∧ eval₂ (RingHom.id ℤ) 1 (1 : ℤ[T;T⁻¹]) = 1 ∧
      ¬ IsNormalizedAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement 1 :=
  ⟨map_one _, map_one _, fun h' =>
    not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit h isUnit_one h'.1⟩

/-- The Laurent polynomial `T² - T + 1` is an Alexander polynomial of the torus bundle with
monodromy of order six, and not its normalised one. -/
theorem isAlexanderPolynomial_torusBundle_and_not_isNormalizedAlexanderPolynomial :
    IsAlexanderPolynomial TorusBundle.Space (T 2 - T 1 + 1) ∧
      ¬ IsNormalizedAlexanderPolynomial TorusBundle.Space (T 2 - T 1 + 1) := by
  refine ⟨TorusBundle.isAlexanderPolynomial_space, fun h' => ?_⟩
  have h1 := (isNormalizedAlexanderPolynomial_torusBundle_iff _).1 h'
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h1
  have c1 : ∀ m : ℤ, m ≠ 0 → (1 : ℤ[T;T⁻¹]).coeff m = 0 := by
    intro m hm
    rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (Ne.symm hm)]
  simp [c1] at h2

end Alexander.NormalizedPolynomialSanity
