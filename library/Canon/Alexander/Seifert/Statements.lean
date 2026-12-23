/-
The Alexander polynomial of a knot as the determinant of a Seifert matrix: statement.
-/
import Canon.Knot.Complement
import Canon.Knot.SeifertMatrix
import Canon.Knot.Sphere
import Canon.Alexander.NormalizedPolynomial
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Alexander polynomial from a Seifert matrix

For a Seifert matrix `S` of a knot `K` in the 3-sphere, the determinant of
`t^{1/2} S - t^{-1/2} Sᵀ` is the Alexander polynomial of `K` in its symmetric normalisation,
exactly and not only up to a unit.

The ring `ℤ[t^{1/2}, t^{-1/2}]` is the ring `ℤ[T;T⁻¹]` of Laurent polynomials in the variable
`T = t^{1/2}`; a Laurent polynomial in `t` is read in it by doubling all its exponents.  Seifert
matrices are computed in `ℝ³`, the complement of a point of the 3-sphere, after an isotopy that
moves the knot off that point.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- Let `K` be a smooth oriented knot in the 3-sphere and `S` a Seifert matrix of `K`, computed
for a knot `L` of `ℝ³` whose image in the 3-sphere is isotopic to `K`.  Then `K` has a
Conway-normalised Alexander polynomial, and every Alexander polynomial `Δ` of `K` that is
Conway-normalised (`Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`) satisfies
`Δ(t) = det (t^{1/2} S - t^{-1/2} Sᵀ)`, an equality in `ℤ[t^{1/2}, t^{-1/2}]`.  In particular the
determinant lies in `ℤ[t, t⁻¹]` and is the same for all Seifert matrices of `K`.

Catalogue: qt-prop-alexander-polynomial-via-a-seifert-matrix

First proved or stated (we believe): Seifert (1935), Über das Geschlecht von Knoten [up to units]; Kauffman (1981), The Conway polynomial [normalised form].
See more: ohtsuki-problems-invariants p.68

Convention: `t^{1/2}` is the variable `T` of the ring of integral Laurent polynomials, so `Δ(t)` enters with all its exponents doubled; the 3-sphere is the unit sphere of `ℝ⁴` and contains `ℝ³` through the inverse stereographic projection. -/
theorem conwayNormalized_eq_det_seifertMatrix
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toSphere.IsotopicB K)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (hS : Knot.IsSeifertMatrix L S) :
    (∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
          ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • S.map LaurentPolynomial.C -
            (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • S.transpose.map LaurentPolynomial.C).det :=
  sorry

end Alexander
