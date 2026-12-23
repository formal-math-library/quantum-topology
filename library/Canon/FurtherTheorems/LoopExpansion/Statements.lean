/-
The two-loop part of the Kontsevich integral of a knot: statement.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Jacobi.LoopPart
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.Kontsevich.LoopExpansion
import Canon.FurtherTheorems.LoopExpansion
import Canon.RingTheory.PowerSeries.ExpExpansion

/-!
# The two-loop part of the Kontsevich integral

* `FurtherTheorems.LoopExpansion.exists_thetaGraph_loopPart_two`: the part with two loops of the
  logarithm of the Kontsevich integral of a knot is a finite sum of theta graphs, with marks that
  have the Alexander polynomial as denominator.
-/

open scoped Manifold
open Jacobi

noncomputable section

namespace FurtherTheorems.LoopExpansion

/-- **The two-loop part is carried by theta graphs.** For a knot `K` with framing zero,
`χ⁻¹ I^fr(K)` has constant term `1` and its logarithm is a series of connected diagrams, the sum of
its loop parts.  The complement of the knot in the sphere `S³ = ℝ³ ∪ {∞}` has a unique Alexander
polynomial `A` with `A(t⁻¹) = A(t)` and `A(1) = 1`, and the part with two loops of the logarithm is
the sum of finitely many theta graphs, the three edges of the `i`-th of which are marked by
`p i 0 (e ^ x) / A (e ^ x)`, `p i 1 (e ^ x) / A (e ^ x)` and `p i 2 (e ^ x) / A (e ^ x)` for
rational polynomials `p i j`.

Catalogue: qt-thm-w-part-kontsevich-integral-loop-rationality-1
Convention: the sphere `S³` is the unit sphere of `ℝ⁴`, and a knot of it is represented by a knot `K` of `ℝ³`, its image being `K.toSphere`; the coefficients of the integral are complex, those of the polynomials rational; `A (e ^ x)` has constant term `A(1) = 1`, so it has an inverse series. -/
theorem exists_thetaGraph_loopPart_two
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (Kontsevich.openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (Kontsevich.openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (Kontsevich.openIntegral K)))) ∧
      (∃! A : LaurentPolynomial ℤ, Alexander.IsNormalizedAlexanderPolynomial
        (K.toSphere : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).complement
        A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        PowerSeries.constantCoeff (LaurentPolynomial.expSubstB A) = 1 ∧
          ∃ (r : ℕ) (p : Fin r → Fin 3 → Polynomial ℚ), ∀ d,
            GradedCompletion.component _ d
                (loopPart ℂ 2 (GradedCompletion.log (Kontsevich.openIntegral K))) =
              ∑ i, ((thetaGraph fun j => PowerSeries.map (algebraMap ℚ ℂ)
                (Polynomial.aeval (PowerSeries.exp ℚ) (p i j) *
                  (LaurentPolynomial.expSubstB A)⁻¹)).expand.1 d : OpenSpace ℂ) :=
  sorry

end FurtherTheorems.LoopExpansion

end
