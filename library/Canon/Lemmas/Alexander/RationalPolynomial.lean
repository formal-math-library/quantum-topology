import Canon.Alexander.RationalPolynomial
import Canon.Lemmas.Alexander.RationalGroupPolynomial

/-!
# The Alexander polynomial of a knot in a rational homology sphere

Properties of the predicate `Knot.Link.IsRationalAlexanderPolynomial K Δ`, deduced from those of
the condition `Alexander.IsRationalAlexanderPolynomialOfGroup` on the fundamental group of the
complement of the knot.

* `Knot.Link.IsRationalAlexanderPolynomial.eq`: a knot of a manifold with finite first homology
  group has at most one Alexander polynomial.
* `Knot.Link.isRationalAlexanderPolynomial_iff_of_mulEquiv`: a knot whose complement has
  infinite cyclic fundamental group has the constant polynomial.
* `Knot.Link.isRationalAlexanderPolynomial_sphere_iff`: for a knot of the 3-sphere the polynomial
  is the normalised Alexander polynomial `Alexander.IsNormalizedAlexanderPolynomial` of the
  complement, with `T ^ 2` put for `T`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open LaurentPolynomial

open scoped Manifold

namespace Knot.Link

open Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y]

/-- A knot has the rational Alexander polynomial of the fundamental group of its complement, at
some base point, normalised to the number of elements of the first homology group of the
manifold. -/
theorem isRationalAlexanderPolynomial_iff_exists (K : Knot.Link I Y 1) (Δ : ℚ[T;T⁻¹]) :
    K.IsRationalAlexanderPolynomial Δ ↔ PathConnectedSpace K.complement ∧
      ∃ x : K.complement, IsRationalAlexanderPolynomialOfGroup (FundamentalGroup K.complement x)
        (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y)) Δ :=
  Iff.rfl

/-- The rational Alexander polynomial of a knot is that of the fundamental group of its
complement at every base point. -/
theorem IsRationalAlexanderPolynomial.forall_basepoint {K : Knot.Link I Y 1} {Δ : ℚ[T;T⁻¹]}
    (h : K.IsRationalAlexanderPolynomial Δ) (x : K.complement) :
    IsRationalAlexanderPolynomialOfGroup (FundamentalGroup K.complement x)
      (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y)) Δ := by
  obtain ⟨hC, y, hy⟩ := (isRationalAlexanderPolynomial_iff_exists K Δ).mp h
  exact hy.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath (hC.somePath y x))

/-- **The Alexander polynomial of a knot is unique**: a knot of a manifold with finite first
homology group has at most one Alexander polynomial. -/
theorem IsRationalAlexanderPolynomial.eq {K : Knot.Link I Y 1} {Δ Δ' : ℚ[T;T⁻¹]}
    (h : K.IsRationalAlexanderPolynomial Δ) (h' : K.IsRationalAlexanderPolynomial Δ')
    (hY : Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) ≠ 0) : Δ = Δ' := by
  obtain ⟨x⟩ := h.1.nonempty
  exact (h.forall_basepoint x).eq (h'.forall_basepoint x) hY

/-- **A knot whose complement has infinite cyclic fundamental group**, in a manifold with finite
first homology group, has the constant Alexander polynomial whose value is the number of elements
of that group. -/
theorem isRationalAlexanderPolynomial_iff_of_mulEquiv (K : Knot.Link I Y 1)
    [PathConnectedSpace K.complement] (x : K.complement)
    (e : FundamentalGroup K.complement x ≃* Multiplicative ℤ)
    (hY : Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) ≠ 0) (Δ : ℚ[T;T⁻¹]) :
    K.IsRationalAlexanderPolynomial Δ ↔
      Δ = C (Nat.card (AlgebraicTopology.singularHomology ℤ 1 Y) : ℚ) := by
  rw [← isRationalAlexanderPolynomialOfGroup_iff_of_mulEquiv e hY Δ]
  exact ⟨fun h => h.forall_basepoint x, fun h => ⟨inferInstance, x, h⟩⟩

/-- **Knots of the 3-sphere.** The Alexander polynomial of a knot of the 3-sphere, as a rational
Laurent polynomial in `t^{1/2}`, is the normalised Alexander polynomial of its complement, which
has integral coefficients, with `T ^ 2` put for `T`. -/
theorem isRationalAlexanderPolynomial_sphere_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ : ℚ[T;T⁻¹]) :
    K.IsRationalAlexanderPolynomial Δ ↔ ∃ Δ₀ : ℤ[T;T⁻¹],
      IsNormalizedAlexanderPolynomial ↥K.complement Δ₀ ∧
        Δ = squareVariable (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ₀) := by
  rw [isRationalAlexanderPolynomial_iff_exists, card_singularHomology_one_sphere]
  constructor
  · rintro ⟨-, x, hx⟩
    exact (isRationalAlexanderPolynomialOfGroup_knot_iff K x Δ).mp hx
  · rintro ⟨Δ₀, hΔ₀, rfl⟩
    have hC : PathConnectedSpace ↥K.complement := hΔ₀.1.1
    obtain ⟨x⟩ := hC.nonempty
    exact ⟨hC, x, (isRationalAlexanderPolynomialOfGroup_knot_iff K x _).mpr ⟨Δ₀, hΔ₀, rfl⟩⟩

end Knot.Link
