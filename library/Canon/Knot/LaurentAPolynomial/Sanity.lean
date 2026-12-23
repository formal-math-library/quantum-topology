/-
Tests for the A-polynomial of a knot as a Laurent polynomial and for the A-polynomial of an
irreducible component of the character variety.
-/
import Canon.APolynomial.Sanity
import Canon.CharacterVariety.Abelian
import Canon.Knot.LaurentAPolynomial
import Canon.Lemmas.APolynomial.LaurentUnknot

/-!
# Tests for `Knot.IsLaurentAPolynomial` and `Knot.IsComponentAPolynomial`

* The helpers: values of `APolynomial.torusEval` on monomials; the units of the ring of Laurent
  polynomials are the monomials `c * μ ^ a * λ ^ b`, and having no repeated factor means that no
  irreducible factor occurs twice; the lift `APolynomial.peripheralLift` for the trivial pair, for
  the infinite cyclic group, its symmetry under inversion of both coordinates, its agreement with
  the set of pairs of eigenvalues `APolynomial.eigenvalueSet` and, for a knot, with the deformation
  variety `Knot.deformationVariety`.
* `Knot.IsLaurentAPolynomial`: the link to the integral A-polynomial `Knot.IsAPolynomial` in both
  directions; every knot has a Laurent A-polynomial, unique up to a factor `c * μ ^ a * λ ^ b`;
  independence of the base point and the peripheral pair; invariance under isotopy; the curve
  `λ = 1` always lies in the zero set; examples for the unknot, the two trefoils and the
  figure-eight knot, with the symmetric form of the latter; polynomials that fail.
* `Knot.IsComponentAPolynomial`: the unknot, whose character variety is one component, with
  A-polynomial `λ - 1`; the lift of the abelian characters of every knot is the line `λ = 1`, so
  `λ - 1` is the A-polynomial of the abelian component; uniqueness up to units; a set that is not
  an irreducible component, or whose restrictions are a single point, has no A-polynomial; the
  zero set contains the lift of the component.
-/

namespace Knot

namespace IsLaurentAPolynomial

namespace Sanity

open scoped Manifold LaurentPolynomial

open Metric MvPolynomial CharacterVariety

open APolynomial (torusEval peripheralLift toLaurent)

variable {G : Type*} [Group G] {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The helpers -/

/-- **Link.**  The evaluation `APolynomial.torusEval` of the tests is the evaluation that the
notions use: the outer variable is replaced by `λ`, the variable of the coefficients by `μ`. -/
theorem torusEval_apply (μ lam : ℂˣ) (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    torusEval μ lam A =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) μ) lam A :=
  rfl

/-- **Value.**  The monomial `c * μ ^ a * λ ^ b` takes the value `c * μ ^ a * λ ^ b` at the point
`(μ, λ)` of the torus: the outer variable is `λ`, the variable of the coefficients is `μ`. -/
theorem torusEval_monomial (μ lam : ℂˣ) (c : ℂ) (a b : ℤ) :
    torusEval μ lam (LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
      LaurentPolynomial.T b) = c * (μ : ℂ) ^ a * (lam : ℂ) ^ b := by
  rw [map_mul, APolynomial.torusEval_T, map_mul, map_mul, APolynomial.torusEval_C_C,
    APolynomial.torusEval_C_T]
  simp

/-- **Value.**  The Laurent polynomial `λ - 1` at `(μ, λ)`. -/
theorem torusEval_T_sub_one (μ lam : ℂˣ) :
    torusEval μ lam (LaurentPolynomial.T 1 - 1) = (lam : ℂ) - 1 := by
  rw [map_sub, APolynomial.torusEval_T, map_one]
  simp

/-- **Value.**  The Laurent polynomial `μ - 1` at `(μ, λ)`. -/
theorem torusEval_C_T_sub_one (μ lam : ℂˣ) :
    torusEval μ lam (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1) = (μ : ℂ) - 1 := by
  rw [map_sub, APolynomial.torusEval_C_T, map_one]
  simp

/-- **The units.**  The units of the ring of Laurent polynomials in `μ` and `λ` are the monomials
`c * μ ^ a * λ ^ b` with `c ≠ 0`. -/
theorem isUnit_iff_exists_monomial {u : ℂ[T;T⁻¹][T;T⁻¹]} :
    IsUnit u ↔ ∃ (c : ℂ) (a b : ℤ), c ≠ 0 ∧
      u = LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b :=
  APolynomial.isUnit_iff_exists_monomial

/-- **No repeated factor.**  A Laurent polynomial in two variables is squarefree exactly when it
is not zero and no irreducible Laurent polynomial divides it twice. -/
theorem squarefree_iff_forall_irreducible {A : ℂ[T;T⁻¹][T;T⁻¹]} :
    Squarefree A ↔ A ≠ 0 ∧ ∀ p : ℂ[T;T⁻¹][T;T⁻¹], Irreducible p → ¬ p * p ∣ A := by
  have := APolynomial.uniqueFactorizationMonoid_laurent_laurent
  constructor
  · intro h
    exact ⟨h.ne_zero, (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero h.ne_zero).1 h⟩
  · rintro ⟨h0, h⟩
    exact (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero h0).2 h

/-- **Value.**  For the trivial pair `(1, 1)` of any group, all characters restrict to one point,
and the lift is the single point `(1, 1)`. -/
theorem peripheralLift_one_one :
    peripheralLift (1 : G) 1 (Set.univ : Set (characterSet G)) = {v | v 0 = 1 ∧ v 1 = 1} := by
  ext v
  rw [APolynomial.mem_peripheralLift_univ_iff]
  have key : ∀ z : ℂ, z ≠ 0 → 2 = z + z⁻¹ → z = 1 := by
    intro z hz h
    have h3 : (z - 1) ^ 2 = 0 := by
      field_simp at h
      linear_combination -h
    simpa [sub_eq_zero] using h3
  constructor
  · rintro ⟨h0, h1, ρ, h⟩
    have e0 := h 0 1
    have e1 := h 1 0
    simp only [mul_one, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin, zpow_zero, one_mul, zpow_one] at e0 e1
    exact ⟨key _ h0 (by exact_mod_cast e0), key _ h1 (by exact_mod_cast e1)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨by simp [h0], by simp [h1], 1, fun p q => ?_⟩
    simp [h0, h1]
    norm_num

/-- **Value.**  For the infinite cyclic group with a generator and the unit, as for the unknot
with its meridian and longitude, the lift is the line `λ = 1` without its point with `μ = 0`. -/
theorem peripheralLift_int :
    peripheralLift (Multiplicative.ofAdd (1 : ℤ)) 1
      (Set.univ : Set (characterSet (Multiplicative ℤ))) = {v | v 0 = 1 ∧ v 1 ≠ 0} :=
  APolynomial.peripheralLift_of_mulEquiv_int (MulEquiv.refl _) rfl

/-- **Symmetry.**  The lift is invariant under the involution `(μ, λ) ↦ (μ⁻¹, λ⁻¹)` of the torus:
it is the preimage of a subset of the quotient of the torus by this involution. -/
theorem inv_mem_peripheralLift {m ℓ : G} {C : Set (characterSet G)} {v : Fin 2 → ℂ}
    (hv : v ∈ peripheralLift m ℓ C) : (fun i => (v i)⁻¹) ∈ peripheralLift m ℓ C := by
  obtain ⟨h0, h1, χ, hχ, h⟩ := hv
  refine ⟨inv_ne_zero h0, inv_ne_zero h1, χ, hχ, fun p q => ?_⟩
  rw [h p q, inv_zpow, inv_zpow, ← mul_inv, inv_inv, add_comm]

/-- **Link.**  For commuting elements the lift of the restrictions of all characters is the set
`APolynomial.eigenvalueSet` of the pairs of eigenvalues of `ℓ` and `m` on a common eigenvector. -/
theorem peripheralLift_univ_eq_eigenvalueSet {m ℓ : G} (hc : Commute m ℓ) :
    peripheralLift m ℓ (Set.univ : Set (characterSet G)) = APolynomial.eigenvalueSet G ℓ m := by
  ext v
  rw [APolynomial.mem_peripheralLift_univ_iff, APolynomial.mem_eigenvalueSet_iff_trace hc.symm]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun ρ => ?_
  constructor
  · intro h a b
    rw [← (hc.zpow_zpow b a).eq, h b a, mul_comm]
  · intro h p q
    rw [(hc.zpow_zpow p q).eq, h q p, mul_comm]

/-- **Link.**  For a peripheral pair of a knot the lift of the restrictions of all characters is
the deformation variety `Knot.deformationVariety` of the knot. -/
theorem peripheralLift_eq_deformationVariety {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ) :
    peripheralLift m ℓ (Set.univ : Set (characterSet (FundamentalGroup K.complement x))) =
      deformationVariety K := by
  rw [peripheralLift_univ_eq_eigenvalueSet hp.commute, deformationVariety_eq hp]

/-! ### The Laurent A-polynomial of a group with two elements -/

/-- **Isolated points are discarded.**  For the trivial pair of any group the lift is one point,
which has no component of dimension one: the constant `1`, which has no zero, is a Laurent
A-polynomial of the group with the trivial pair. -/
theorem isLaurentAPolynomial_one_one : APolynomial.IsLaurentAPolynomial (1 : G) 1 1 := by
  refine ⟨isUnit_one.squarefree, fun μ lam => ?_⟩
  rw [map_one, peripheralLift_one_one, ← purePart_zeroLocus_vanishingIdeal,
    PlaneLocus.purePart_one_point]
  simp

/-- **Example.**  For the infinite cyclic group with a generator and the unit, the Laurent
polynomial `λ - 1` is a Laurent A-polynomial. -/
theorem isLaurentAPolynomial_int :
    APolynomial.IsLaurentAPolynomial (Multiplicative.ofAdd (1 : ℤ)) 1 (LaurentPolynomial.T 1 - 1) :=
  APolynomial.isLaurentAPolynomial_of_mulEquiv_int (MulEquiv.refl _) rfl

/-- **Example.**  For the infinite cyclic group with a generator and the unit, the set of all
characters is the only irreducible component, and `λ - 1` is its A-polynomial. -/
theorem isComponentAPolynomial_int :
    APolynomial.IsComponentAPolynomial (Multiplicative.ofAdd (1 : ℤ)) 1 Set.univ
      (LaurentPolynomial.T 1 - 1) :=
  APolynomial.isComponentAPolynomial_of_mulEquiv_int (MulEquiv.refl _) rfl

/-! ### The Laurent A-polynomial of a knot -/

/-- **The choices do not matter.**  The Laurent A-polynomials of a knot are those of its group
with any peripheral pair, at any base point. -/
theorem isLaurentAPolynomial_iff_of_isPeripheralPair {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ)
    (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    IsLaurentAPolynomial K A ↔ APolynomial.IsLaurentAPolynomial m ℓ A :=
  isLaurentAPolynomial_iff hp

/-- **The zero set.**  The zeros in the torus of a Laurent A-polynomial of a knot are the points
of the torus on the one-dimensional components of the Zariski closure of the deformation variety
of the knot. -/
theorem torusEval_eq_zero_iff {A : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsLaurentAPolynomial K A) (μ lam : ℂˣ) :
    torusEval μ lam A = 0 ↔ ![(lam : ℂ), (μ : ℂ)] ∈ purePart ℂ 1 (deformationVariety K) := by
  obtain ⟨x, m, ℓ, hp, hA'⟩ := hA
  rw [← peripheralLift_eq_deformationVariety hp]
  exact hA'.2 μ lam

/-- **Link with the integral A-polynomial.**  An A-polynomial of a knot with integer
coefficients, read as a Laurent polynomial with `X 0` the outer variable `λ` and `X 1` the
variable `μ`, is a Laurent A-polynomial of the knot. -/
theorem isLaurentAPolynomial_toLaurent_of_isAPolynomial {A₀ : MvPolynomial (Fin 2) ℤ}
    (h : IsAPolynomial K A₀) : IsLaurentAPolynomial K (toLaurent (map (Int.castRingHom ℂ) A₀)) := by
  obtain ⟨x, μ, ℓ, hp, -, hsq, hz⟩ := h
  refine ⟨x, μ, ℓ, hp, APolynomial.isLaurentAPolynomial_toLaurent hsq ?_⟩
  rw [hz, APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal,
    peripheralLift_univ_eq_eigenvalueSet hp.commute]

/-- **Existence.**  Every knot of the 3-sphere has a Laurent A-polynomial. -/
theorem exists_isLaurentAPolynomial (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A : ℂ[T;T⁻¹][T;T⁻¹], IsLaurentAPolynomial K A := by
  obtain ⟨A₀, h⟩ := exists_isAPolynomial K
  exact ⟨_, isLaurentAPolynomial_toLaurent_of_isAPolynomial h⟩

/-- **Uniqueness up to units.**  The Laurent A-polynomials of a knot are the products of one of
them with the monomials `c * μ ^ a * λ ^ b`, `c ≠ 0`. -/
theorem isLaurentAPolynomial_iff_exists_monomial_mul {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsLaurentAPolynomial K A) :
    IsLaurentAPolynomial K B ↔ ∃ (c : ℂ) (a b : ℤ), c ≠ 0 ∧
      B = LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b * A := by
  constructor
  · intro hB
    obtain ⟨u, hu⟩ := hA.associated hB
    obtain ⟨c, a, b, hc, e⟩ := APolynomial.isUnit_iff_exists_monomial.1 u.isUnit
    exact ⟨c, a, b, hc, by rw [← hu, e, mul_comm]⟩
  · rintro ⟨c, a, b, hc, rfl⟩
    have hu : IsUnit (LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b : ℂ[T;T⁻¹][T;T⁻¹]) :=
      APolynomial.isUnit_iff_exists_monomial.2 ⟨c, a, b, hc, rfl⟩
    exact hA.of_associated ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

/-- **Link with the integral A-polynomial, converse.**  Every Laurent A-polynomial of a knot is a
unit multiple of an A-polynomial of the knot with integer coefficients. -/
theorem exists_isAPolynomial_associated {A : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsLaurentAPolynomial K A) :
    ∃ A₀ : MvPolynomial (Fin 2) ℤ, IsAPolynomial K A₀ ∧
      Associated A (toLaurent (map (Int.castRingHom ℂ) A₀)) := by
  obtain ⟨A₀, h⟩ := exists_isAPolynomial K
  exact ⟨A₀, h, hA.associated (isLaurentAPolynomial_toLaurent_of_isAPolynomial h)⟩

/-- **Invariance.**  Isotopic knots have the same Laurent A-polynomials. -/
theorem isLaurentAPolynomial_iff_of_isotopic (h : K.IsotopicB K') (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    IsLaurentAPolynomial K A ↔ IsLaurentAPolynomial K' A :=
  h.isLaurentAPolynomial_iff

/-- **No zero polynomial.**  The zero polynomial is not a Laurent A-polynomial of any knot. -/
theorem not_isLaurentAPolynomial_zero : ¬ IsLaurentAPolynomial K 0 := by
  rintro ⟨x, m, ℓ, -, h, -⟩
  exact not_squarefree_zero h

/-- **The abelian curve.**  A Laurent A-polynomial of a knot that is not a unit vanishes on the
curve `λ = 1`, which lifts the restrictions of the abelian characters. -/
theorem torusEval_one_eq_zero {A : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsLaurentAPolynomial K A)
    (hu : ¬ IsUnit A) (μ : ℂˣ) : torusEval μ 1 A = 0 := by
  rw [torusEval_eq_zero_iff hA]
  by_cases hV : vanishingIdeal ℂ (deformationVariety K) = ⊥
  · exfalso
    apply hu
    have h1 : IsLaurentAPolynomial K 1 := by
      obtain ⟨x, m, ℓ, hp, -⟩ := hA
      refine ⟨x, m, ℓ, hp, isUnit_one.squarefree, fun μ lam => ?_⟩
      rw [map_one, peripheralLift_eq_deformationVariety hp]
      simp only [one_ne_zero, false_iff]
      intro hmem
      obtain ⟨P, hP, hdim, -⟩ := mem_purePart.1 hmem
      rw [hV, Ideal.minimalPrimes_eq_subsingleton_self] at hP
      rw [Set.mem_singleton_iff.1 hP, ringKrullDim_fin_two_quotient_bot] at hdim
      norm_num at hdim
    obtain ⟨u, hu'⟩ := h1.associated hA
    rw [one_mul] at hu'
    exact hu' ▸ u.isUnit
  · have hp : Prime (X 0 - 1 : MvPolynomial (Fin 2) ℂ) := PlaneLocus.irreducible_X_sub_one.prime
    refine zeroLocus_span_singleton_subset_purePart_one hV hp ?_ ?_
    · rw [PlaneLocus.zeroLocus_span_X_sub_one]
      exact line_subset_zeroLocus_vanishingIdeal_deformationVariety K
    · rw [PlaneLocus.zeroLocus_span_X_sub_one]
      simp

/-- **Example.**  The unknot, the great circle of the 3-sphere, has Laurent A-polynomial
`λ - 1`. -/
theorem isLaurentAPolynomial_greatCircle :
    IsLaurentAPolynomial SphereTube.greatCircle (LaurentPolynomial.T 1 - 1) :=
  Knot.isLaurentAPolynomial_greatCircle

/-- The image in the Laurent polynomials of a polynomial with integer coefficients, computed on
sums, products, constants and variables. -/
theorem toLaurent_map_trefoil :
    toLaurent (map (Int.castRingHom ℂ) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1))) =
      (LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T 6) + 1) := by
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, APolynomial.toLaurent_X_zero,
    APolynomial.toLaurent_X_one]
  rw [← map_pow, LaurentPolynomial.T_pow]
  norm_num

/-- **Example.**  The torus knot of type `(2, 3)`, a trefoil, has Laurent A-polynomial
`(λ - 1) * (λ * μ ^ 6 + 1)`. -/
theorem isLaurentAPolynomial_torusKnot_two_three :
    IsLaurentAPolynomial (torusKnot 2 3 (by decide))
      ((LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T 6) + 1)) := by
  have h := isLaurentAPolynomial_toLaurent_of_isAPolynomial isAPolynomial_torusKnot_two_three
  rw [toLaurent_map_trefoil] at h
  exact h

/-- The image in the Laurent polynomials of the integral A-polynomial of the mirror trefoil. -/
theorem toLaurent_map_trefoil_mirror :
    toLaurent (map (Int.castRingHom ℂ) ((X 0 - 1) * (X 0 + X 1 ^ 6))) =
      (LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.C (LaurentPolynomial.T 6)) := by
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, APolynomial.toLaurent_X_zero,
    APolynomial.toLaurent_X_one]
  rw [← map_pow, LaurentPolynomial.T_pow]
  norm_num

/-- **Example.**  The torus knot of type `(2, -3)`, the mirror trefoil, has Laurent A-polynomial
`(λ - 1) * (λ + μ ^ 6)`. -/
theorem isLaurentAPolynomial_torusKnot_two_neg_three :
    IsLaurentAPolynomial (torusKnot 2 (-3) (by decide))
      ((LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.C (LaurentPolynomial.T 6))) := by
  have h := isLaurentAPolynomial_toLaurent_of_isAPolynomial isAPolynomial_torusKnot_two_neg_three
  rw [toLaurent_map_trefoil_mirror] at h
  exact h

/-- The image in the Laurent polynomials of the integral A-polynomial of the figure-eight knot. -/
theorem toLaurent_map_figureEight :
    toLaurent (map (Int.castRingHom ℂ) ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4))) =
      (LaurentPolynomial.T 1 - 1) * (LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4 *
        LaurentPolynomial.T 1 ^ 2 - (LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 8 -
          LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 6 -
          2 * LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4 -
          LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 2 + 1) * LaurentPolynomial.T 1 +
        LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4) := by
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, map_ofNat,
    APolynomial.toLaurent_X_zero, APolynomial.toLaurent_X_one]

/-- **Example.**  The figure-eight knot has Laurent A-polynomial
`(λ - 1) * (μ ^ 4 * λ ^ 2 - (μ ^ 8 - μ ^ 6 - 2 * μ ^ 4 - μ ^ 2 + 1) * λ + μ ^ 4)`. -/
theorem isLaurentAPolynomial_figureEight :
    IsLaurentAPolynomial figureEight.toSphere
      ((LaurentPolynomial.T 1 - 1) * (LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4 *
        LaurentPolynomial.T 1 ^ 2 - (LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 8 -
          LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 6 -
          2 * LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4 -
          LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 2 + 1) * LaurentPolynomial.T 1 +
        LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4)) := by
  have h := isLaurentAPolynomial_toLaurent_of_isAPolynomial isAPolynomial_figureEight
  rw [toLaurent_map_figureEight] at h
  exact h

/-- **Example, a Laurent polynomial with negative exponents.**  The figure-eight knot has Laurent
A-polynomial `(λ - 1) * (μ ^ 4 + μ ^ (-4) - μ ^ 2 - μ ^ (-2) - 2 - λ - λ⁻¹)`, the symmetric form
of the literature: it is the polynomial form divided by `- μ ^ 4 * λ`. -/
theorem isLaurentAPolynomial_figureEight_symmetric :
    IsLaurentAPolynomial figureEight.toSphere
      ((LaurentPolynomial.T 1 - 1) * (LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 4 +
        LaurentPolynomial.C (LaurentPolynomial.T (-1)) ^ 4 -
        LaurentPolynomial.C (LaurentPolynomial.T 1) ^ 2 -
        LaurentPolynomial.C (LaurentPolynomial.T (-1)) ^ 2 - 2 - LaurentPolynomial.T 1 -
        LaurentPolynomial.T (-1))) := by
  have ht : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have hs : (LaurentPolynomial.C (LaurentPolynomial.T 1) *
      LaurentPolynomial.C (LaurentPolynomial.T (-1)) : ℂ[T;T⁻¹][T;T⁻¹]) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hu : IsUnit (-(LaurentPolynomial.C (LaurentPolynomial.T (-1)) ^ 4 *
      LaurentPolynomial.T (-1)) : ℂ[T;T⁻¹][T;T⁻¹]) :=
    ((((LaurentPolynomial.isUnit_T (-1)).map _).pow 4).mul (LaurentPolynomial.isUnit_T (-1))).neg
  refine isLaurentAPolynomial_figureEight.of_associated ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  generalize (LaurentPolynomial.T 1 : ℂ[T;T⁻¹][T;T⁻¹]) = t at ht ⊢
  generalize (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹][T;T⁻¹]) = t' at ht ⊢
  generalize (LaurentPolynomial.C (LaurentPolynomial.T 1) : ℂ[T;T⁻¹][T;T⁻¹]) = s at hs ⊢
  generalize (LaurentPolynomial.C (LaurentPolynomial.T (-1)) : ℂ[T;T⁻¹][T;T⁻¹]) = s' at hs ⊢
  linear_combination (-(t - 1) * (t * (s * s') ^ 4 - ((s * s') ^ 4 * s ^ 4 - (s * s') ^ 4 * s ^ 2 -
      2 * (s * s') ^ 4 - (s * s') ^ 2 * s' ^ 2 + s' ^ 4))) * ht +
    (-(t - 1) * ((t + t') * ((s * s') ^ 3 + (s * s') ^ 2 + s * s' + 1) -
      ((s * s') ^ 3 + (s * s') ^ 2 + s * s' + 1) * (s ^ 4 - s ^ 2 - 2) +
      (s * s' + 1) * s' ^ 2)) * hs

/-- Two Laurent A-polynomials of a knot have the same zeros in the torus. -/
theorem torusEval_eq_zero_iff_of_isLaurentAPolynomial {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsLaurentAPolynomial K A) (hB : IsLaurentAPolynomial K B) (μ lam : ℂˣ) :
    torusEval μ lam A = 0 ↔ torusEval μ lam B = 0 := by
  rw [torusEval_eq_zero_iff hA, torusEval_eq_zero_iff hB]

/-- **Non-example.**  The constant `1` is not a Laurent A-polynomial of the unknot: the curve
`λ = 1` is missing. -/
theorem not_isLaurentAPolynomial_greatCircle_one :
    ¬ IsLaurentAPolynomial SphereTube.greatCircle 1 := by
  intro h
  have h1 := (torusEval_eq_zero_iff_of_isLaurentAPolynomial isLaurentAPolynomial_greatCircle h
    1 1).1 (by rw [torusEval_T_sub_one]; simp)
  rw [map_one] at h1
  exact one_ne_zero h1

/-- **Non-example.**  The square `(λ - 1) ^ 2` is not a Laurent A-polynomial of the unknot: it
has a repeated factor. -/
theorem not_isLaurentAPolynomial_greatCircle_sq :
    ¬ IsLaurentAPolynomial SphereTube.greatCircle ((LaurentPolynomial.T 1 - 1) ^ 2) := by
  rintro ⟨x, m, ℓ, -, hsq, -⟩
  have hu : IsUnit (LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹][T;T⁻¹]) := hsq _ (by rw [sq])
  have h1 := (hu.map (torusEval 1 1)).ne_zero
  rw [torusEval_T_sub_one] at h1
  simp at h1

/-- **Non-example.**  The Laurent polynomial `μ - 1`, with the two variables exchanged, is not a
Laurent A-polynomial of the unknot. -/
theorem not_isLaurentAPolynomial_greatCircle_C_T_sub_one :
    ¬ IsLaurentAPolynomial SphereTube.greatCircle
      (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1) := by
  intro h
  have h1 := (torusEval_eq_zero_iff_of_isLaurentAPolynomial isLaurentAPolynomial_greatCircle h
    1 (Units.mk0 2 two_ne_zero)).2 (by rw [torusEval_C_T_sub_one]; simp)
  rw [torusEval_T_sub_one] at h1
  norm_num at h1

/-- **Non-example.**  The Laurent polynomial `λ - 1` of the unknot is not a Laurent A-polynomial
of the trefoil: it misses the curve `λ * μ ^ 6 = -1` of the irreducible characters, on which the
point `(μ, λ) = (1, -1)` lies. -/
theorem not_isLaurentAPolynomial_torusKnot_two_three_T_sub_one :
    ¬ IsLaurentAPolynomial (torusKnot 2 3 (by decide)) (LaurentPolynomial.T 1 - 1) := by
  intro h
  have h1 := (torusEval_eq_zero_iff_of_isLaurentAPolynomial isLaurentAPolynomial_torusKnot_two_three
    h 1 (-1)).1 (by
      rw [map_mul, map_add, map_mul, APolynomial.torusEval_T, APolynomial.torusEval_C_T, map_one]
      simp)
  rw [torusEval_T_sub_one] at h1
  norm_num at h1

/-- **Non-example.**  The Laurent A-polynomial `(λ - 1) * (λ * μ ^ 6 + 1)` of the trefoil is not
one of the mirror trefoil: at `(μ, λ) = (1, -1)` the former vanishes, and
`(λ - 1) * (λ + μ ^ 6)` is zero there as well, but at `(μ, λ) = (2, -1 / 64)` only the former. -/
theorem not_isLaurentAPolynomial_torusKnot_two_neg_three :
    ¬ IsLaurentAPolynomial (torusKnot 2 (-3) (by decide))
      ((LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T 6) + 1)) := by
  intro h
  have h1 := (torusEval_eq_zero_iff_of_isLaurentAPolynomial h
    isLaurentAPolynomial_torusKnot_two_neg_three (Units.mk0 2 two_ne_zero)
    (Units.mk0 (-1 / 64) (by norm_num))).1 (by
      rw [map_mul, map_add, map_mul, APolynomial.torusEval_T, APolynomial.torusEval_C_T, map_one]
      simp
      norm_num)
  rw [map_mul, map_add, map_sub, APolynomial.torusEval_T, APolynomial.torusEval_C_T, map_one] at h1
  simp at h1
  norm_num at h1

/-! ### The A-polynomial of a component -/

/-- **The choices do not matter.**  The A-polynomials of a set of characters of the group of a
knot are those of the group with any peripheral pair at the base point. -/
theorem isComponentAPolynomial_iff_of_isPeripheralPair {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ)
    (C : Set (characterSet (FundamentalGroup K.complement x))) (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    IsComponentAPolynomial K C A ↔ APolynomial.IsComponentAPolynomial m ℓ C A :=
  isComponentAPolynomial_iff hp

/-- **Uniqueness up to units.**  The A-polynomials of a set of characters of the group of a knot
are the products of one of them with the monomials `c * μ ^ a * λ ^ b`, `c ≠ 0`. -/
theorem isComponentAPolynomial_iff_exists_monomial_mul {x : K.complement}
    {C : Set (characterSet (FundamentalGroup K.complement x))} {A B : ℂ[T;T⁻¹][T;T⁻¹]}
    (hA : IsComponentAPolynomial K C A) :
    IsComponentAPolynomial K C B ↔ ∃ (c : ℂ) (a b : ℤ), c ≠ 0 ∧
      B = LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b * A := by
  constructor
  · intro hB
    obtain ⟨u, hu⟩ := hA.associated hB
    obtain ⟨c, a, b, hc, e⟩ := APolynomial.isUnit_iff_exists_monomial.1 u.isUnit
    exact ⟨c, a, b, hc, by rw [← hu, e, mul_comm]⟩
  · rintro ⟨c, a, b, hc, rfl⟩
    have hu : IsUnit (LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
        LaurentPolynomial.T b : ℂ[T;T⁻¹][T;T⁻¹]) :=
      APolynomial.isUnit_iff_exists_monomial.2 ⟨c, a, b, hc, rfl⟩
    exact hA.of_associated ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

/-- **Only components.**  A set of characters that is not an irreducible component of the
character variety has no A-polynomial. -/
theorem not_isComponentAPolynomial_of_notMem {x : K.complement}
    {C : Set (characterSet (FundamentalGroup K.complement x))}
    (hC : C ∉ AlgebraicSet.irreducibleComponents
      (characterCoordinateRing (FundamentalGroup K.complement x))) (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    ¬ IsComponentAPolynomial K C A := by
  rintro ⟨m, ℓ, -, h, -⟩
  exact hC h

/-- **The image is not a point.**  A set with a single character has no A-polynomial: its
restriction to the boundary torus is one point. -/
theorem not_isComponentAPolynomial_singleton {x : K.complement}
    (χ : characterSet (FundamentalGroup K.complement x)) (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    ¬ IsComponentAPolynomial K {χ} A := by
  rintro ⟨m, ℓ, -, -, ⟨χ₁, h₁, χ₂, h₂, p, q, hne⟩, -⟩
  rw [Set.mem_singleton_iff] at h₁ h₂
  rw [h₁, h₂] at hne
  exact hne rfl

/-- **The image is not a point, for a group.**  For the trivial pair `(1, 1)` of any group all
characters have the same restriction, so no set of characters has an A-polynomial. -/
theorem not_isComponentAPolynomial_one_one (C : Set (characterSet G)) (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    ¬ APolynomial.IsComponentAPolynomial (1 : G) 1 C A := by
  rintro ⟨-, ⟨χ₁, -, χ₂, -, p, q, hne⟩, -⟩
  apply hne
  obtain ⟨_, ρ₁, rfl⟩ := χ₁
  obtain ⟨_, ρ₂, rfl⟩ := χ₂
  simp [traceFunction, character]

/-- **The zero set is the closure in the torus.**  The zeros in the torus of an A-polynomial of
a set `C` of characters are the points `(μ, λ)` at which every Laurent polynomial vanishes that
vanishes at all pairs lying over the restrictions of the characters in `C`: the closure of the
lift for the topology of the torus whose closed sets are the zero sets of Laurent polynomials. -/
theorem torusEval_eq_zero_iff_forall {x : K.complement} {m ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K m ℓ) {C : Set (characterSet (FundamentalGroup K.complement x))}
    {A : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsComponentAPolynomial K C A) (μ lam : ℂˣ) :
    torusEval μ lam A = 0 ↔ ∀ B : ℂ[T;T⁻¹][T;T⁻¹],
      (∀ μ' lam' : ℂˣ, ![(lam' : ℂ), (μ' : ℂ)] ∈ peripheralLift m ℓ C → torusEval μ' lam' B = 0) →
        torusEval μ lam B = 0 := by
  exact (((isComponentAPolynomial_iff hp).1 hA).2.2.2 μ lam).trans
    (APolynomial.mem_zeroLocus_vanishingIdeal_iff_forall_torusEval (fun v hv => ⟨hv.1, hv.2.1⟩)
      μ lam)

/-- **The zero set contains the lift.**  An A-polynomial of a set `C` of characters vanishes at
every pair `(μ, λ)` that lies over the restriction of a character in `C`. -/
theorem torusEval_eq_zero_of_mem {x : K.complement} {m ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K m ℓ) {C : Set (characterSet (FundamentalGroup K.complement x))}
    {A : ℂ[T;T⁻¹][T;T⁻¹]} (hA : IsComponentAPolynomial K C A) {χ : characterSet
      (FundamentalGroup K.complement x)} (hχ : χ ∈ C) {μ lam : ℂˣ}
    (h : ∀ p q : ℤ, χ.1 (m ^ p * ℓ ^ q) =
      (μ : ℂ) ^ p * (lam : ℂ) ^ q + ((μ : ℂ) ^ p * (lam : ℂ) ^ q)⁻¹) :
    torusEval μ lam A = 0 := by
  rw [torusEval_eq_zero_iff_forall hp hA]
  intro B hB
  exact hB μ lam ⟨lam.ne_zero, μ.ne_zero, χ, hχ, h⟩

/-- **Example.**  The unknot: at every base point the set of all characters of the group of the
great circle is an irreducible component, and `λ - 1` is its A-polynomial. -/
theorem isComponentAPolynomial_greatCircle (x : SphereTube.greatCircle.complement) :
    IsComponentAPolynomial SphereTube.greatCircle
      (Set.univ : Set (characterSet (FundamentalGroup SphereTube.greatCircle.complement x)))
      (LaurentPolynomial.T 1 - 1) := by
  have hp := (SphereTube.isPeripheralPair_greatCircle_iff
    ((SphereTube.groupEquiv x).symm (Multiplicative.ofAdd 1)) 1).2
    ⟨MulEquiv.apply_symm_apply _ _, rfl⟩
  exact ⟨_, _, hp, APolynomial.isComponentAPolynomial_of_mulEquiv_int (SphereTube.groupEquiv x)
    (MulEquiv.apply_symm_apply _ _)⟩

/-- **The unknot, completely.**  For the unknot a set of characters has an A-polynomial exactly
when it is the set of all characters, and the A-polynomials are then the products of `λ - 1`
with the monomials `c * μ ^ a * λ ^ b`, `c ≠ 0`. -/
theorem isComponentAPolynomial_greatCircle_iff (x : SphereTube.greatCircle.complement)
    (C : Set (characterSet (FundamentalGroup SphereTube.greatCircle.complement x)))
    (A : ℂ[T;T⁻¹][T;T⁻¹]) :
    IsComponentAPolynomial SphereTube.greatCircle C A ↔ C = Set.univ ∧
      ∃ (c : ℂ) (a b : ℤ), c ≠ 0 ∧
        A = LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T a) *
          LaurentPolynomial.T b * (LaurentPolynomial.T 1 - 1) := by
  constructor
  · intro h
    have hC : C = Set.univ := by
      obtain ⟨m, ℓ, -, hC, -⟩ := h
      rw [irreducibleComponents_of_mulEquiv_int (SphereTube.groupEquiv x)] at hC
      exact hC
    subst hC
    exact ⟨rfl, (isComponentAPolynomial_iff_exists_monomial_mul
      (isComponentAPolynomial_greatCircle x)).1 h⟩
  · rintro ⟨rfl, h⟩
    exact (isComponentAPolynomial_iff_exists_monomial_mul
      (isComponentAPolynomial_greatCircle x)).2 h

/-- **Non-example.**  For the unknot, `μ - 1` is not an A-polynomial of the component of all
characters. -/
theorem not_isComponentAPolynomial_greatCircle_C_T_sub_one
    (x : SphereTube.greatCircle.complement) :
    ¬ IsComponentAPolynomial SphereTube.greatCircle
      (Set.univ : Set (characterSet (FundamentalGroup SphereTube.greatCircle.complement x)))
      (LaurentPolynomial.C (LaurentPolynomial.T 1) - 1) := by
  intro h
  obtain ⟨-, c, a, b, hc, e⟩ := (isComponentAPolynomial_greatCircle_iff x _ _).1 h
  have h1 := congrArg (torusEval 1 (Units.mk0 2 two_ne_zero)) e
  rw [torusEval_C_T_sub_one, map_mul, torusEval_monomial, torusEval_T_sub_one] at h1
  norm_num at h1
  rcases h1 with h1 | h1
  · exact hc h1
  · exact zpow_ne_zero b two_ne_zero h1

/-- **Non-example.**  For the unknot, the constant `1` is not an A-polynomial of the component
of all characters: its zero set is empty, and the closure of the lift is the curve `λ = 1`. -/
theorem not_isComponentAPolynomial_greatCircle_one (x : SphereTube.greatCircle.complement) :
    ¬ IsComponentAPolynomial SphereTube.greatCircle
      (Set.univ : Set (characterSet (FundamentalGroup SphereTube.greatCircle.complement x))) 1 := by
  intro h
  obtain ⟨-, c, a, b, hc, e⟩ := (isComponentAPolynomial_greatCircle_iff x _ _).1 h
  have h1 := congrArg (torusEval 1 1) e
  rw [map_one, map_mul, torusEval_T_sub_one] at h1
  simp at h1

/-- **Non-example.**  For the unknot, the square `(λ - 1) ^ 2` is not an A-polynomial of the
component of all characters: it has a repeated factor. -/
theorem not_isComponentAPolynomial_greatCircle_sq (x : SphereTube.greatCircle.complement) :
    ¬ IsComponentAPolynomial SphereTube.greatCircle
      (Set.univ : Set (characterSet (FundamentalGroup SphereTube.greatCircle.complement x)))
      ((LaurentPolynomial.T 1 - 1) ^ 2) := by
  rintro ⟨m, ℓ, -, -, -, hsq, -⟩
  have hu : IsUnit (LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹][T;T⁻¹]) := hsq _ (by rw [sq])
  have h1 := (hu.map (torusEval 1 1)).ne_zero
  rw [torusEval_T_sub_one] at h1
  simp at h1

/-- The diagonal representations through a homomorphism to the infinite cyclic group have
commutative image. -/
theorem diagRep_mul_comm (φ : G →* Multiplicative ℤ) (u : ℂˣ) (g h : G) :
    APolynomial.diagRep φ u g * APolynomial.diagRep φ u h =
      APolynomial.diagRep φ u h * APolynomial.diagRep φ u g := by
  show SL2Triangular.diag (zpowersHom ℂˣ u (φ g)) * SL2Triangular.diag (zpowersHom ℂˣ u (φ h)) =
    SL2Triangular.diag (zpowersHom ℂˣ u (φ h)) * SL2Triangular.diag (zpowersHom ℂˣ u (φ g))
  rw [← map_mul SL2Triangular.diag, ← map_mul SL2Triangular.diag, mul_comm]

/-- **Value, the abelian characters.**  Let a homomorphism from `G` to the infinite cyclic group
send `m` to the generator, and let `ℓ` be trivial in the abelianised group, as the meridian and
the longitude of a knot are.  The lift of the restrictions of the abelian characters of `G` is the
line `λ = 1` without its point with `μ = 0`. -/
theorem peripheralLift_abelianCharacters_of_hom_int (φ : G →* Multiplicative ℤ) {m ℓ : G}
    (hm : φ m = Multiplicative.ofAdd 1) (hℓ : Abelianization.of ℓ = 1) :
    peripheralLift m ℓ (abelianCharacters G) = {v | v 0 = 1 ∧ v 1 ≠ 0} := by
  have hφℓ : φ ℓ = 1 := MonoidHom.apply_eq_one_of_abelianization_of_eq_one φ hℓ
  ext v
  constructor
  · rintro ⟨h0, h1, χ, ⟨ρ, hρ, hχ⟩, h⟩
    refine ⟨?_, h1⟩
    have hker : ρ ℓ = 1 := by
      have hle : commutator G ≤ ρ.ker := by
        rw [commutator_def, Subgroup.commutator_le]
        intro g _ h _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, hρ g h]
        group
      exact hle ((QuotientGroup.eq_one_iff ℓ).1 hℓ)
    have h2 := h 0 1
    rw [traceFunction, ← hχ] at h2
    simp only [character, zpow_zero, zpow_one, one_mul, hker, Matrix.SpecialLinearGroup.coe_one,
      Matrix.trace_one, Fintype.card_fin] at h2
    have h3 : (v 0 - 1) ^ 2 = 0 := by
      field_simp at h2
      push_cast at h2
      linear_combination -h2
    simpa [sub_eq_zero] using h3
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [h0]; exact one_ne_zero, h1,
      characterMapB (APolynomial.diagRep φ (Units.mk0 (v 1) h1)),
      ⟨_, diagRep_mul_comm φ _, rfl⟩, fun p q => ?_⟩
    show Matrix.trace ((APolynomial.diagRep φ (Units.mk0 (v 1) h1)) (m ^ p * ℓ ^ q)).1 = _
    rw [APolynomial.trace_diagRep φ _ (n := p) (by simp [hm, hφℓ, ← ofAdd_zsmul]), h0]
    simp

/-- **Value, the abelian characters of a knot.**  For every knot of the 3-sphere and every
peripheral pair, the lift of the restrictions of the abelian characters is the line `λ = 1`
without its point with `μ = 0`. -/
theorem peripheralLift_abelianCharacters {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ) :
    peripheralLift m ℓ (abelianCharacters (FundamentalGroup K.complement x)) =
      {v | v 0 = 1 ∧ v 1 ≠ 0} := by
  obtain ⟨φ, hm, -⟩ := hp.exists_hom_int
  exact peripheralLift_abelianCharacters_of_hom_int φ hm hp.abelianization_of_eq_one

/-- **The abelian component.**  For every knot whose abelian characters form an irreducible
component of the character variety, the A-polynomial of that component is `λ - 1`. -/
theorem isComponentAPolynomial_abelianCharacters {x : K.complement}
    {m ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K m ℓ)
    (hC : abelianCharacters (FundamentalGroup K.complement x) ∈
      AlgebraicSet.irreducibleComponents
        (characterCoordinateRing (FundamentalGroup K.complement x))) :
    IsComponentAPolynomial K (abelianCharacters (FundamentalGroup K.complement x))
      (LaurentPolynomial.T 1 - 1) := by
  obtain ⟨φ, hm, hℓ⟩ := hp.exists_hom_int
  have hne : ∃ χ ∈ abelianCharacters (FundamentalGroup K.complement x),
      ∃ χ' ∈ abelianCharacters (FundamentalGroup K.complement x), ∃ p q : ℤ,
        traceFunction (m ^ p * ℓ ^ q) χ ≠ traceFunction (m ^ p * ℓ ^ q) χ' := by
    refine ⟨characterMapB (APolynomial.diagRep φ 1), ⟨_, diagRep_mul_comm φ _, rfl⟩,
      characterMapB (APolynomial.diagRep φ (Units.mk0 2 two_ne_zero)),
      ⟨_, diagRep_mul_comm φ _, rfl⟩, 1, 0, ?_⟩
    have h1 := APolynomial.trace_diagRep φ 1 (g := m) (n := 1) hm
    have h2 := APolynomial.trace_diagRep φ (Units.mk0 2 two_ne_zero) (g := m) (n := 1) hm
    simp only [traceFunction, characterMapB, character, zpow_one, zpow_zero, mul_one]
    rw [h1, h2]
    norm_num
  have h := APolynomial.isComponentAPolynomial_toLaurent (m := m) (ℓ := ℓ) hC hne
    PlaneLocus.squarefree_X_sub_one
    (by rw [peripheralLift_abelianCharacters hp, PlaneLocus.zeroLocus_vanishingIdeal_puncturedLine,
      PlaneLocus.zeroLocus_span_X_sub_one])
  rw [map_sub, APolynomial.toLaurent_X_zero, map_one] at h
  exact ⟨m, ℓ, hp, h⟩

/-- For the unknot all characters are abelian, so the abelian component is the whole character
variety. -/
theorem abelianCharacters_greatCircle (x : SphereTube.greatCircle.complement) :
    abelianCharacters (FundamentalGroup SphereTube.greatCircle.complement x) = Set.univ := by
  refine Set.eq_univ_of_forall fun χ => ?_
  obtain ⟨_, ρ, rfl⟩ := χ
  refine ⟨ρ, fun g h => ?_, rfl⟩
  have hgh : g * h = h * g := by
    apply (SphereTube.groupEquiv x).injective
    rw [map_mul, map_mul, mul_comm]
  rw [← map_mul, ← map_mul, hgh]

end Sanity

end IsLaurentAPolynomial

end Knot
