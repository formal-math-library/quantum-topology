/-
The graded Euler characteristic of instanton knot homology: the proof.
-/
import Canon.InstantonFloer.Admissible.KnotHomology.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.Alexander
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.AllCanonicalLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.KnotData

/-!
# The graded Euler characteristic of instanton knot homology: the proof

## Main results

* `InstantonFloer.Admissible.KnotData.khiEuler_eq_alexander_proved`
-/

open scoped Manifold LaurentPolynomial
open Module FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible.KnotData

-- the instance that the file of the statement finds
attribute [local instance 10] GaugeAnalysis.isManifold_sphere_three in
/-- **The graded Euler characteristic of instanton knot homology** is the Alexander polynomial.

Route: as in the paper, the skein relation comes from Floer's surgery triangle
(`FurtherProofs.InstantonKnot.triangleLaw`); the paper's two lemmas on its sequence, on degrees
modulo two and on eigenspaces, are clauses of `FurtherProofs.InstantonKnot.ExactTriangle`.  The
canonical grading modulo two and the values for a surface times a circle are
`FurtherProofs.InstantonKnot.canonicalLaws`; their sign comes from the flat connections for genus
two (`FurtherProofs.InstantonKnot.Marked.exists_isTwistedProduct_finrank_le`).  Conway's relation
leads to the Alexander polynomial
(`FurtherProofs.InstantonKnot.Marked.IsSkeinFunction.eq_neg_alexander`). Excision and the theorem
on the eigenvalues, by which the homology is the sum of its summands, are laws of
`FurtherProofs.InstantonKnot.allLaws`. Other closures give the same summands by
`FurtherProofs.InstantonKnot.hasSameSummands_ofKnotData`. Departure: links have no homology of
their own. The Euler characteristic is a function of closed manifolds
(`FurtherProofs.InstantonKnot.exists_isSkeinFunction`), and the relation is used for closures of
links by free actions of the circle, so decompositions along annuli and the factor `V ⊗ V` are not
needed. -/
theorem khiEuler_eq_alexander_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ D : KnotData K, GaugeAnalysis.IsPreferredClosure D.geometry ∧
        IsStandardCurve D.geometry.closure D.curve) ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        ∀ D : KnotData K,
          FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧
            iSupIndep D.khi ∧
            (∃! ε, GaugeAnalysis.IsCanonicalParity D.orientations ε) ∧
            (∀ ε, GaugeAnalysis.IsCanonicalParity D.orientations ε → ∀ p c,
              c ∈ D.orientations.parityPart p ↔
                ∃ z : LinearMap.ker D.orientations.differential,
                  (∀ x ∈ z.1.support, ε x = p) ∧ Submodule.Quotient.mk z = c) ∧
            (∀ i, Disjoint (D.khi i ⊓ D.orientations.parityPart 0)
                (D.khi i ⊓ D.orientations.parityPart 1) ∧
              D.khi i ⊓ D.orientations.parityPart 0 ⊔ D.khi i ⊓ D.orientations.parityPart 1 =
                D.khi i) ∧
            (∃ s : ℤ, IsUnit s ∧ ∀ i, D.orientations.euler (D.khi i) = s * Δ.coeff i) ∧
            (GaugeAnalysis.IsPreferredClosure D.geometry →
              IsStandardCurve D.geometry.closure D.curve →
                ∀ i, D.orientations.euler (D.khi i) = -Δ.coeff i) :=
  khiEuler_eq_alexander_of_laws canonicalLaws triangleLaw K (hasSameSummands_ofKnotData allLaws)

end InstantonFloer.Admissible.KnotData
