import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Alexander polynomials of spaces

First properties of the predicate `Alexander.IsAlexanderPolynomial C Δ`: it can be tested at any
base point, it is invariant under homeomorphisms and under `T ↦ T⁻¹`, two Alexander polynomials
of one space agree up to units and `T ↦ T⁻¹`, a space with infinite cyclic fundamental group (the
circle) has exactly the units as Alexander polynomials, and a simply connected space has none.
-/

open LaurentPolynomial

namespace Alexander

variable {C : Type*} [TopologicalSpace C]

/-- An Alexander polynomial of a space is an Alexander polynomial of its fundamental group at
every base point. -/
theorem IsAlexanderPolynomial.forall_basepoint {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ)
    (x : C) : IsAlexanderPolynomialOfGroup (FundamentalGroup C x) Δ := by
  obtain ⟨hC, y, hy⟩ := h
  exact IsAlexanderPolynomialOfGroup.congr
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (hC.somePath y x)) hy

/-- A path connected space has the Alexander polynomials of its fundamental group, at any base
point. -/
theorem isAlexanderPolynomial_iff_of_pathConnectedSpace [PathConnectedSpace C] (x : C)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔ IsAlexanderPolynomialOfGroup (FundamentalGroup C x) Δ :=
  ⟨fun h => h.forall_basepoint x, fun h => ⟨inferInstance, x, h⟩⟩

/-- Homeomorphic spaces have the same Alexander polynomials. -/
theorem IsAlexanderPolynomial.of_homeomorph {C' : Type*} [TopologicalSpace C'] (e : C ≃ₜ C')
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) : IsAlexanderPolynomial C' Δ := by
  obtain ⟨hC, x, hx⟩ := h
  refine ⟨e.surjective.pathConnectedSpace e.continuous, e x, ?_⟩
  exact IsAlexanderPolynomialOfGroup.congr (MulEquiv.ofBijective
    (FundamentalGroup.map (e : C(C, C')) x) (FundamentalGroup.map_homeomorph_bijective e x)) hx

/-- The Alexander polynomials of a space are stable under the involution `T ↦ T⁻¹`. -/
theorem IsAlexanderPolynomial.invert {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ) :
    IsAlexanderPolynomial C (LaurentPolynomial.invert Δ) := by
  obtain ⟨hC, x, hx⟩ := h
  exact ⟨hC, x, IsAlexanderPolynomialOfGroup.invert hx⟩

/-- Two Alexander polynomials of a space agree up to a unit of `ℤ[T;T⁻¹]`, possibly after the
substitution `T ↦ T⁻¹` in one of them. -/
theorem IsAlexanderPolynomial.associated_or {Δ Δ' : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ)
    (h' : IsAlexanderPolynomial C Δ') :
    Associated Δ Δ' ∨ Associated Δ (LaurentPolynomial.invert Δ') := by
  obtain ⟨x⟩ := h.1.nonempty
  exact (h.forall_basepoint x).associated_or (h'.forall_basepoint x)

/-- A Laurent polynomial that differs by a unit from an Alexander polynomial of a space is an
Alexander polynomial of that space. -/
theorem IsAlexanderPolynomial.of_associated {Δ Δ' : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C Δ)
    (hΔ : Associated Δ Δ') : IsAlexanderPolynomial C Δ' := by
  obtain ⟨hC, x, φ, hφ, hker, hord⟩ := h
  exact ⟨hC, x, φ, hφ, hker, hord.of_associated hΔ⟩

/-- If `Δ₀` is an Alexander polynomial of a space, then the Alexander polynomials of the space
are the Laurent polynomials that differ by a unit from `Δ₀` or from its image under
`T ↦ T⁻¹`. -/
theorem IsAlexanderPolynomial.iff_associated_or {Δ₀ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomial C Δ₀) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔
      Associated Δ Δ₀ ∨ Associated Δ (LaurentPolynomial.invert Δ₀) :=
  ⟨fun hΔ => hΔ.associated_or h, fun hΔ =>
    hΔ.elim (fun h1 => h.of_associated h1.symm) fun h1 => h.invert.of_associated h1.symm⟩

/-- The Alexander polynomials of a path connected space with infinite cyclic fundamental group
are the units of `ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_iff_isUnit_of_mulEquiv [PathConnectedSpace C] (x : C)
    (e : FundamentalGroup C x ≃* Multiplicative ℤ) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔ IsUnit Δ :=
  (isAlexanderPolynomial_iff_of_pathConnectedSpace x Δ).trans
    (isAlexanderPolynomialOfGroup_iff_isUnit_of_mulEquiv e Δ)

/-- A simply connected space has no Alexander polynomial. -/
theorem not_isAlexanderPolynomial_of_simplyConnectedSpace [SimplyConnectedSpace C]
    (Δ : ℤ[T;T⁻¹]) : ¬ IsAlexanderPolynomial C Δ := by
  rintro ⟨-, x, hx⟩
  exact not_isAlexanderPolynomialOfGroup_of_subsingleton Δ hx

/-- The Alexander polynomials of the circle `ℝ / ℤ p` are the units of `ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_addCircle_iff (p : ℝ) [Fact (0 < p)] (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial (AddCircle p) Δ ↔ IsUnit Δ :=
  isAlexanderPolynomial_iff_isUnit_of_mulEquiv (0 : AddCircle p)
    (AddCircle.fundamentalGroupEquiv p 0) Δ

/-- The Alexander polynomials of the unit circle of the complex plane are the units of
`ℤ[T;T⁻¹]`. -/
theorem isAlexanderPolynomial_circle_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial Circle Δ ↔ IsUnit Δ :=
  isAlexanderPolynomial_iff_isUnit_of_mulEquiv (1 : Circle) (Circle.fundamentalGroupEquiv 1) Δ

end Alexander
