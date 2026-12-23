/-
The HOMFLYPT skein module of the 3-sphere is free of rank one: statement.
-/
import Canon.Homfly.SkeinModule
import Canon.Homfly.Invariant
import Canon.Manifold.Orientation.Sphere
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The HOMFLYPT skein module of the 3-sphere

The ring `ℤ[v, v⁻¹, z, z⁻¹]` is the ring of Laurent polynomials in `z` whose coefficients are
Laurent polynomials in `v` over the integers; the variable `z` is `LaurentPolynomial.T 1`, its
inverse is `LaurentPolynomial.T (-1)`, the variable `v` is the constant
`LaurentPolynomial.C (LaurentPolynomial.T 1)` and its inverse `v⁻¹` is the constant
`LaurentPolynomial.C (LaurentPolynomial.T (-1))`, a unit of the ring whose inverse is `v`.
-/

open scoped Manifold

namespace Homfly

/-- The HOMFLYPT skein module of the 3-sphere, with its standard orientation, is a module over
`ℤ[v, v⁻¹, z, z⁻¹]` which is free of rank one, with a basis whose only element is the class of the
empty link `K₀`, the link with no components.  Moreover there is a HOMFLY polynomial `P` for the
relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, it is the only one, and every oriented link `K` with at
least one component satisfies `K = P(K) T₁ = P(K) ((v⁻¹ - v) / z) ∅` in the skein module, where
`T₁` is the trivial knot and `∅` is `K₀`.

Catalogue: qt-thm-existence-of-the-homflypt-jones-conway-polynomial
First proved or stated (we believe): Freyd, Yetter, Hoste, Lickorish, Millett, Ocneanu (1985), A new polynomial invariant of knots and links; Przytycki, Traczyk (1987), Invariants of links of Conway type. -/
theorem skeinModule_free_of_rank_one
    (K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    (∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.sphereOrientation 3)),
        b 0 = SkeinModule.mk (Manifold.sphereOrientation 3) K₀) ∧
      ∃ P, IsHomflyPolynomial
          (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
            (LaurentPolynomial.C (LaurentPolynomial.T 1))
            (by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, map_one]) :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (LaurentPolynomial.T 1) P ∧
        (∀ P', IsHomflyPolynomial
          (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
            (LaurentPolynomial.C (LaurentPolynomial.T 1))
            (by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, map_one]) :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (LaurentPolynomial.T 1) P' → P' = P) ∧
        ∀ (n : ℕ)
          (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
          SkeinModule.mk (Manifold.sphereOrientation 3) K =
              P n K • SkeinModule.mk (Manifold.sphereOrientation 3) Knot.unknot.toSphere ∧
            SkeinModule.mk (Manifold.sphereOrientation 3) K =
              (P n K * ((LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
                LaurentPolynomial.C (LaurentPolynomial.T 1)) * LaurentPolynomial.T (-1))) •
                SkeinModule.mk (Manifold.sphereOrientation 3) K₀ := sorry

end Homfly
