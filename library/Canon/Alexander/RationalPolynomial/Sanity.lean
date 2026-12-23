import Canon.Alexander.RationalPolynomial
import Canon.Lemmas.Alexander.RationalPolynomial
import Canon.Lemmas.Alexander.RationalProjectiveLine
import Canon.Lemmas.Alexander.ConwayNormalized

/-!
# Tests for the Alexander polynomial of a knot in a rational homology sphere

* The variable: `Alexander.squareVariable` sends `T ^ n` to `T ^ (2 n)`, fixes the constants, is
  injective, and `T` itself is not in its image.
* The Alexander module with rational coefficients: a presentation matrix of the integral
  Alexander module presents it; passing from `φ` to its inverse applies `T ↦ T⁻¹` to the
  presentation matrices; it is trivial when the kernel of `φ` is a torsion group, for instance
  for an injective `φ`, and not trivial for the trefoil knot.
* The predicate is a condition on the fundamental group of the complement and on the number of
  elements of the first homology group of the manifold.
* Symmetry and normalisation: the coefficients of `T ^ (-n)` and `T ^ n` agree, and the value at
  `1` is the number of elements of the first homology group of the manifold (`0` if that group
  is infinite).
* Uniqueness: a knot in a manifold with finite first homology group has at most one Alexander
  polynomial `Δ`; it is not `0`, and neither `-Δ` nor `T ^ n * Δ` for `n ≠ 0` is one.  A knot of
  the 3-sphere has exactly one.
* Integral homology spheres: the value at `1` is `1`; for a knot of the 3-sphere the polynomial
  is the normalised Alexander polynomial `Alexander.IsNormalizedAlexanderPolynomial` with `T ^ 2`
  put for `T`, so it has even exponents only.
* Values: `1` for the unknot, `T² - 1 + T⁻²` (that is `t - 1 + t⁻¹`) for the trefoil knot,
  `T⁴ - T² + 1 - T⁻² + T⁻⁴` for the torus knot `T(2, 5)`, and the constant `2` for the projective
  line of real projective three-space, whose first homology group has two elements.
* Non-examples: `T - 1 + T⁻¹`, `1`, `-(T² - 1 + T⁻²)` and the generator `T⁴ - T² + 1` of the
  same ideal are not the Alexander polynomial of the trefoil knot; the constant `2` and `T²` are
  not the Alexander polynomial of the unknot; `1` is not the Alexander polynomial of the
  projective line.
-/

namespace Alexander.RationalPolynomialSanity

open LaurentPolynomial

open scoped Manifold

/-! ### The variable `t^{1/2}` -/

/-- The inclusion of the Laurent polynomials in `t` into those in `t^{1/2}` sends `t ^ n` to
the `2 n`-th power of the variable `t^{1/2}`. -/
theorem squareVariable_T (n : ℤ) : squareVariable (T n) = T (2 * n) :=
  Alexander.squareVariable_T n

/-- The inclusion fixes the constants. -/
theorem squareVariable_C (a : ℚ) : squareVariable (C a) = C a :=
  Alexander.squareVariable_C a

/-- The inclusion is injective. -/
theorem squareVariable_injective : Function.Injective squareVariable :=
  Alexander.squareVariable_injective

/-- The variable `t^{1/2}` is not a Laurent polynomial in `t`. -/
theorem T_one_notMem_range_squareVariable : (T 1 : ℚ[T;T⁻¹]) ∉ Set.range squareVariable := by
  rintro ⟨p, hp⟩
  have h := congrArg (eval₂ (RingHom.id ℚ) (-1)) hp
  have h2 := congrArg (eval₂ (RingHom.id ℚ) 1) hp
  rw [eval₂_neg_one_squareVariable] at h
  rw [eval₂_one_squareVariable] at h2
  rw [h2] at h
  simp at h
  norm_num at h

/-! ### The Alexander module with rational coefficients -/

/-- A presentation matrix of the Alexander module over the integral Laurent polynomials, read
with rational coefficients, is a presentation matrix of the Alexander module with rational
coefficients. -/
theorem isPresentationMatrix_rationalModule_of_isPresentationMatrix {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ) P) :
    _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ)
      (P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))) :=
  isPresentationMatrix_rationalModule_map φ hφ hP

/-- The generator of the deck group is only determined up to its inverse: passing from `φ` to
its inverse applies `T ↦ T⁻¹` to the presentation matrices. -/
theorem isPresentationMatrix_rationalModule_inv_map_invert {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (hφ' : Function.Surjective ⇑φ⁻¹)
    {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℚ[T;T⁻¹]}
    (hP : _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ⁻¹ hφ') P) :
    _root_.Module.IsPresentationMatrix ℚ[T;T⁻¹] (rationalModule φ hφ) (P.map invert) :=
  isPresentationMatrix_rationalModule_inv φ hφ hφ' hP

/-- Rational coefficients kill torsion: the Alexander module with rational coefficients has one
element when the kernel of `φ` consists of elements of finite order. -/
theorem subsingleton_rationalModule_of_forall_isOfFinOrder_ker {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (h : ∀ k : G, φ k = 1 → IsOfFinOrder k) : Subsingleton (rationalModule φ hφ) :=
  subsingleton_rationalModule_of_forall_isOfFinOrder φ hφ h

/-- The Alexander module with rational coefficients of an isomorphism onto the infinite cyclic
group has one element. -/
theorem subsingleton_rationalModule_of_mulEquiv {G : Type*} [Group G]
    (e : G ≃* Multiplicative ℤ) : Subsingleton (rationalModule e.toMonoidHom e.surjective) :=
  subsingleton_rationalModule_of_ker_eq_bot _ _ ((MonoidHom.ker_eq_bot_iff _).2 e.injective)

/-! ### The group of the knot -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y]
  {K : Knot.Link I Y 1} {Δ Δ' : ℚ[T;T⁻¹]}

/-- The Alexander polynomial of a knot is the rational Alexander polynomial of the fundamental
group of its complement, at some base point, normalised to the number of elements of the first
homology group of the manifold. -/
theorem isRationalAlexanderPolynomial_iff_exists_isRationalAlexanderPolynomialOfGroup :
    K.IsRationalAlexanderPolynomial Δ ↔ PathConnectedSpace K.complement ∧
      ∃ x : K.complement, IsRationalAlexanderPolynomialOfGroup (FundamentalGroup K.complement x)
        (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y)) Δ :=
  Iff.rfl

/-- The base point does not matter. -/
theorem isRationalAlexanderPolynomialOfGroup_of_isRationalAlexanderPolynomial
    (h : K.IsRationalAlexanderPolynomial Δ) (x : K.complement) :
    IsRationalAlexanderPolynomialOfGroup (FundamentalGroup K.complement x)
      (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y)) Δ :=
  h.forall_basepoint x

/-! ### Symmetry, the value at `1` and uniqueness -/

/-- The Alexander polynomial of a knot is unchanged by the substitution `T ↦ T⁻¹`. -/
theorem invert_eq_of_isRationalAlexanderPolynomial (h : K.IsRationalAlexanderPolynomial Δ) :
    invert Δ = Δ := by
  obtain ⟨-, x, φ, hφ, -, -, hs, -⟩ := h
  exact hs

/-- The value at `1` of the Alexander polynomial of a knot is the number of elements of the
first homology group of the manifold. -/
theorem eval₂_one_of_isRationalAlexanderPolynomial (h : K.IsRationalAlexanderPolynomial Δ) :
    eval₂ (RingHom.id ℚ) 1 Δ = Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) := by
  obtain ⟨-, x, φ, hφ, -, -, -, h1⟩ := h
  exact h1

/-- The Alexander polynomial of a knot has the form `a₀ + ∑ aₙ (T ^ n + T ^ (-n))`: its
coefficients at `T ^ (-n)` and `T ^ n` agree, and all its coefficients add up to the number of
elements of the first homology group of the manifold. -/
theorem coeff_neg_and_sum_coeff_of_isRationalAlexanderPolynomial
    (h : K.IsRationalAlexanderPolynomial Δ) :
    (∀ n : ℤ, Δ.coeff (-n) = Δ.coeff n) ∧
      (Δ.coeff.sum fun _ a => a) = Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h1 := congrArg (fun p : ℚ[T;T⁻¹] => p.coeff n)
      (invert_eq_of_isRationalAlexanderPolynomial h)
    simpa using h1
  · rw [← eval₂_one_eq_sum]
    exact eval₂_one_of_isRationalAlexanderPolynomial h

/-- In an integral homology sphere the value at `1` of the Alexander polynomial is `1`. -/
theorem eval₂_one_of_hasHomologyOfSphere (hY : AlgebraicTopology.HasHomologyOfSphere ℤ 3 Y)
    (h : K.IsRationalAlexanderPolynomial Δ) : eval₂ (RingHom.id ℚ) 1 Δ = 1 := by
  rw [eval₂_one_of_isRationalAlexanderPolynomial h]
  obtain ⟨e⟩ := hY 1
  rw [Nat.card_congr e.toEquiv, card_singularHomology_one_sphere, Nat.cast_one]

/-- Outside the rational homology spheres: where the first homology group of the manifold is
infinite, the value at `1` is `0`. -/
theorem eval₂_one_of_infinite [Infinite (AlgebraicTopology.singularHomology ℤ 1 Y)]
    (h : K.IsRationalAlexanderPolynomial Δ) : eval₂ (RingHom.id ℚ) 1 Δ = 0 := by
  rw [eval₂_one_of_isRationalAlexanderPolynomial h, Nat.card_eq_zero_of_infinite, Nat.cast_zero]

/-- A knot in a manifold with finite first homology group has at most one Alexander
polynomial. -/
theorem eq_of_isRationalAlexanderPolynomial [Finite (AlgebraicTopology.singularHomology ℤ 1 Y)]
    (h : K.IsRationalAlexanderPolynomial Δ) (h' : K.IsRationalAlexanderPolynomial Δ') :
    Δ = Δ' :=
  h.eq h' Nat.card_pos.ne'

/-- The Alexander polynomial `Δ` of a knot in a manifold with finite first homology group is not
zero, and neither its negative nor its product with a non-trivial power of the variable is an
Alexander polynomial of the knot. -/
theorem ne_zero_and_not_neg_of_isRationalAlexanderPolynomial
    [Finite (AlgebraicTopology.singularHomology ℤ 1 Y)]
    (h : K.IsRationalAlexanderPolynomial Δ) :
    Δ ≠ 0 ∧ ¬ K.IsRationalAlexanderPolynomial (-Δ) ∧
      ∀ n : ℤ, K.IsRationalAlexanderPolynomial (T n * Δ) → n = 0 := by
  have h1 := eval₂_one_of_isRationalAlexanderPolynomial h
  have hcard : (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h0 : Δ ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact hcard h1.symm
  refine ⟨h0, fun h' => ?_, fun n h' => ?_⟩
  · have h2 := eval₂_one_of_isRationalAlexanderPolynomial h'
    rw [map_neg, h1] at h2
    exact hcard (by linarith)
  · have h2 := eq_of_isRationalAlexanderPolynomial h h'
    have h3 : (T 0 : ℚ[T;T⁻¹]) * Δ = T n * Δ := by
      rw [T_zero, one_mul]
      exact h2
    exact (T_injective (mul_right_cancel₀ h0 h3)).symm

end General

/-! ### Knots of the 3-sphere -/

section Sphere

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **Knots of the 3-sphere.** The Alexander polynomial of a knot of the 3-sphere is its
normalised Alexander polynomial, an integral Laurent polynomial in `t`, read as a rational
Laurent polynomial in `t^{1/2}`. -/
theorem isRationalAlexanderPolynomial_sphere_iff_isNormalizedAlexanderPolynomial (Δ : ℚ[T;T⁻¹]) :
    K.IsRationalAlexanderPolynomial Δ ↔ ∃ Δ₀ : ℤ[T;T⁻¹],
      IsNormalizedAlexanderPolynomial ↥K.complement Δ₀ ∧
        Δ = squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀) :=
  K.isRationalAlexanderPolynomial_sphere_iff Δ

/-- A knot of the 3-sphere has exactly one Alexander polynomial. -/
theorem existsUnique_isRationalAlexanderPolynomial_sphere :
    ∃! Δ : ℚ[T;T⁻¹], K.IsRationalAlexanderPolynomial Δ := by
  obtain ⟨Δ₀, hΔ₀, -⟩ := existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  have h := (K.isRationalAlexanderPolynomial_sphere_iff _).mpr ⟨Δ₀, hΔ₀, rfl⟩
  exact ⟨_, h, fun Δ hΔ => hΔ.eq h (by rw [card_singularHomology_one_sphere]; exact one_ne_zero)⟩

/-- The Alexander polynomial of a knot of the 3-sphere is a Laurent polynomial in `t`: it has
even powers of `t^{1/2}` only. -/
theorem mem_range_squareVariable_of_isRationalAlexanderPolynomial_sphere {Δ : ℚ[T;T⁻¹]}
    (h : K.IsRationalAlexanderPolynomial Δ) : Δ ∈ Set.range squareVariable := by
  obtain ⟨Δ₀, -, rfl⟩ := (K.isRationalAlexanderPolynomial_sphere_iff Δ).mp h
  exact ⟨_, rfl⟩

/-- The value at `1` of the Alexander polynomial of a knot of the 3-sphere is `1`. -/
theorem eval₂_one_of_isRationalAlexanderPolynomial_sphere {Δ : ℚ[T;T⁻¹]}
    (h : K.IsRationalAlexanderPolynomial Δ) : eval₂ (RingHom.id ℚ) 1 Δ = 1 := by
  rw [eval₂_one_of_isRationalAlexanderPolynomial h, card_singularHomology_one_sphere,
    Nat.cast_one]

end Sphere

/-- If the normalised Alexander polynomial of a knot of the 3-sphere is `Δ₁`, then the Alexander
polynomial of the knot is `Δ₁` with `T ^ 2` put for `T`, and nothing else. -/
theorem isRationalAlexanderPolynomial_sphere_iff_of_forall
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {Δ₁ : ℤ[T;T⁻¹]}
    (hK : ∀ Δ₀ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ₀ ↔ Δ₀ = Δ₁)
    (Δ : ℚ[T;T⁻¹]) :
    K.IsRationalAlexanderPolynomial Δ ↔
      Δ = squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₁) := by
  rw [K.isRationalAlexanderPolynomial_sphere_iff]
  constructor
  · rintro ⟨Δ₀, hΔ₀, rfl⟩
    rw [(hK Δ₀).mp hΔ₀]
  · rintro rfl
    exact ⟨Δ₁, (hK Δ₁).mpr rfl, rfl⟩

/-! ### Values -/

/-- The unknot of the 3-sphere has exactly one Alexander polynomial, the constant `1`. -/
theorem isRationalAlexanderPolynomial_unknot_iff (Δ : ℚ[T;T⁻¹]) :
    Knot.unknot.toSphere.IsRationalAlexanderPolynomial Δ ↔ Δ = 1 := by
  rw [isRationalAlexanderPolynomial_sphere_iff_of_forall _
    isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff, map_one, map_one]

/-- The trefoil knot, the torus knot `T(2, 3)` of the 3-sphere, has exactly one Alexander
polynomial, `t - 1 + t⁻¹`; in the variable `T = t^{1/2}` it is `T² - 1 + T⁻²`. -/
theorem isRationalAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1) (Δ : ℚ[T;T⁻¹]) :
    (Knot.torusKnot 2 3 h).IsRationalAlexanderPolynomial Δ ↔ Δ = T 2 - 1 + T (-2) := by
  rw [isRationalAlexanderPolynomial_sphere_iff_of_forall _
    (isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h)]
  simp only [map_add, map_sub, map_one, mapRingHom_T, Alexander.squareVariable_T]
  norm_num

/-- The torus knot `T(2, 5)` of the 3-sphere has exactly one Alexander polynomial,
`t² - t + 1 - t⁻¹ + t⁻²`; in the variable `T = t^{1/2}` it is `T⁴ - T² + 1 - T⁻² + T⁻⁴`. -/
theorem isRationalAlexanderPolynomial_torusKnot_two_five_iff (h : Int.gcd 2 5 = 1)
    (Δ : ℚ[T;T⁻¹]) :
    (Knot.torusKnot 2 5 h).IsRationalAlexanderPolynomial Δ ↔
      Δ = T 4 - T 2 + 1 - T (-2) + T (-4) := by
  rw [isRationalAlexanderPolynomial_sphere_iff_of_forall _
    (isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h)]
  simp only [map_add, map_sub, map_one, mapRingHom_T, Alexander.squareVariable_T]
  norm_num

/-- Real projective three-space is not an integral homology sphere: its first homology group has
two elements. -/
theorem card_singularHomology_one_projectiveSpace :
    Nat.card (AlgebraicTopology.singularHomology ℤ 1
      (Manifold3.SphereQuotient Quaternion.signSubgroup)) = 2 :=
  card_singularHomology_one_projective

/-- **A knot in a rational homology sphere that is not an integral one.** The projective line of
real projective three-space has exactly one Alexander polynomial, the constant `2`: its
complement is a circle up to homotopy, so the Alexander module is trivial and the ideal is the
whole ring, and the first homology group of real projective three-space has two elements. -/
theorem isRationalAlexanderPolynomial_projectiveLine_iff (Δ : ℚ[T;T⁻¹]) :
    Knot.projectiveLine.IsRationalAlexanderPolynomial Δ ↔ Δ = C 2 := by
  have hC := pathConnectedSpace_complement_projectiveLine
  obtain ⟨x⟩ := hC.nonempty
  obtain ⟨e⟩ := nonempty_mulEquiv_fundamentalGroup_complement_projectiveLine x
  rw [Knot.projectiveLine.isRationalAlexanderPolynomial_iff_of_mulEquiv x e
    (by rw [card_singularHomology_one_projective]; norm_num), card_singularHomology_one_projective]
  norm_num

/-! ### Non-examples -/

/-- The Laurent polynomial `T - 1 + T⁻¹` in the variable `T = t^{1/2}` is not the Alexander
polynomial of the trefoil knot: the variable of the normalised Alexander polynomial is `t`. -/
theorem not_isRationalAlexanderPolynomial_trefoil_undoubled (h : Int.gcd 2 3 = 1) :
    ¬ (Knot.torusKnot 2 3 h).IsRationalAlexanderPolynomial (T 1 - 1 + T (-1)) := by
  intro h'
  have h2 := (isRationalAlexanderPolynomial_trefoil_iff h _).mp h'
  have h3 := congrArg (eval₂ (RingHom.id ℚ) (-1)) h2
  simp at h3
  norm_num at h3

/-- The constant `1`, the Alexander polynomial of the unknot, is not the Alexander polynomial of
the trefoil knot, whose Alexander module is not trivial. -/
theorem not_isRationalAlexanderPolynomial_trefoil_one (h : Int.gcd 2 3 = 1) :
    ¬ (Knot.torusKnot 2 3 h).IsRationalAlexanderPolynomial 1 := by
  intro h'
  have h2 := (isRationalAlexanderPolynomial_trefoil_iff h _).mp h'
  have h3 := congrArg (eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) h2
  simp at h3
  norm_num at h3

/-- The generators `-(T² - 1 + T⁻²)`, with the value `-1` at `1`, and `T⁴ - T² + 1`, which is
not symmetric, of the ideal of the trefoil knot are not its Alexander polynomial. -/
theorem not_isRationalAlexanderPolynomial_trefoil_neg_or_shift (h : Int.gcd 2 3 = 1) :
    ¬ (Knot.torusKnot 2 3 h).IsRationalAlexanderPolynomial (-(T 2 - 1 + T (-2))) ∧
      ¬ (Knot.torusKnot 2 3 h).IsRationalAlexanderPolynomial (T 2 * (T 2 - 1 + T (-2))) := by
  have h0 := (isRationalAlexanderPolynomial_trefoil_iff h _).mpr rfl
  have hfin : Finite (AlgebraicTopology.singularHomology ℤ 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Nat.finite_of_card_ne_zero (by rw [card_singularHomology_one_sphere]; exact one_ne_zero)
  have h1 := ne_zero_and_not_neg_of_isRationalAlexanderPolynomial h0
  exact ⟨h1.2.1, fun h' => absurd (h1.2.2 2 h') (by norm_num)⟩

/-- The Alexander module with rational coefficients of the trefoil knot is not trivial. -/
theorem not_subsingleton_rationalModule_trefoil (h : Int.gcd 2 3 = 1)
    (x : ↥(Knot.torusKnot 2 3 h).complement)
    (φ : FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hker : ∀ g, φ g = 1 ↔ IsOfFinOrder (Abelianization.of g)) :
    ¬ Subsingleton (rationalModule φ hφ) := by
  intro hsub
  refine not_isRationalAlexanderPolynomial_trefoil_one h ?_
  have hC : PathConnectedSpace ↥(Knot.torusKnot 2 3 h).complement :=
    ((isRationalAlexanderPolynomial_trefoil_iff h _).mpr rfl).1
  have hP := _root_.Module.isPresentationMatrix_zero_of_subsingleton ℚ[T;T⁻¹]
    (rationalModule φ hφ)
  refine ⟨hC, x, φ, hφ, hker, ⟨0, 0, 0, hP, ?_⟩, map_one _, ?_⟩
  · rw [hP.span_minors_eq_top_of_subsingleton, Ideal.map_top, Ideal.span_singleton_one]
  · rw [map_one, card_singularHomology_one_sphere, Nat.cast_one]

/-- The constant `2` and the monomial `T²` are not the Alexander polynomial of the unknot. -/
theorem not_isRationalAlexanderPolynomial_unknot :
    ¬ Knot.unknot.toSphere.IsRationalAlexanderPolynomial (C 2) ∧
      ¬ Knot.unknot.toSphere.IsRationalAlexanderPolynomial (T 2) := by
  constructor
  · intro h
    have h2 := congrArg (eval₂ (RingHom.id ℚ) 1) ((isRationalAlexanderPolynomial_unknot_iff _).mp h)
    simp at h2
  · intro h
    have h2 := (isRationalAlexanderPolynomial_unknot_iff _).mp h
    rw [← T_zero] at h2
    exact absurd (T_injective h2) (by norm_num)

/-- The constant `1` is not the Alexander polynomial of the projective line: the value at `1`
is the number of elements of the first homology group of the manifold. -/
theorem not_isRationalAlexanderPolynomial_projectiveLine_one :
    ¬ Knot.projectiveLine.IsRationalAlexanderPolynomial 1 := by
  intro h
  have h2 := congrArg (eval₂ (RingHom.id ℚ) 1)
    ((isRationalAlexanderPolynomial_projectiveLine_iff _).mp h)
  simp at h2

end Alexander.RationalPolynomialSanity
