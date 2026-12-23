/-
Instanton knot homology detects fibred knots: the proof.
-/
import Canon.InstantonFloer.Admissible.KnotHomology.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Row
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Proofs.KnotData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws

/-!
# Instanton knot homology detects fibred knots: the proof

## Main results

* `InstantonFloer.Admissible.KnotData.isFibred_iff_proved`
-/

open scoped Manifold
open Module FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible.KnotData

-- the instance that the file of the statement finds
attribute [local instance 10] GaugeAnalysis.isManifold_sphere_three in
/-- **Instanton knot homology detects fibred knots.**

Route: the source quotes Kronheimer and Mrowka, who argue with Ni's two decomposing surfaces and
with the Alexander polynomial.  Departure: neither is used.  That a line in the top degree detects
fibrations passes from doubles to the manifold
(`FurtherProofs.InstantonKnot.IsLineTheory.isInductive`) along the hierarchy of a closure which
also gives the genus (`FurtherProofs.PropertyP.IsInductive.closedAngle`).  So a closure of the
knot is fibred, and by Stallings' theorem the knot is
(`FurtherProofs.InstantonKnot.isFibred_of_closedAngle`).  For a fibred knot the summand is a line
(`FurtherProofs.InstantonKnot.finrank_khi_genus_eq_one`) by excision
(`FurtherProofs.InstantonKnot.Excision.multiplies`), as it is one for a surface times a circle:
they take this from Muñoz, and here it comes from surgery triangles and from the surfaces of genus
one and two (`FurtherProofs.InstantonKnot.ValueLaws.finrank_topEigenspace`).  The summands do not
depend on the closure by `FurtherProofs.InstantonKnot.hasSameSummands_ofKnotData`. -/
theorem isFibred_iff_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          (Knot.IsFibred K ↔
            ∃ d : ℤ, finrank ℂ ↥(D.khi d) = 1 ∧ ∀ i : ℤ, d < i → D.khi i = ⊥) :=
  isFibred_iff_of_hasSameSummands allLaws dualityLaw (hasSameSummands_ofKnotData allLaws)

end InstantonFloer.Admissible.KnotData
