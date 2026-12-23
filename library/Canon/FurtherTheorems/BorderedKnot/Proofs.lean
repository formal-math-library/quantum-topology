/-
Invariance of the hat version of the Kauffman-state knot homology: proof.
-/
import Canon.BorderedKnot.Proofs.Invariance
import Canon.Lemmas.FurtherTheorems.BorderedKnot.RestrictScalars
import Canon.FurtherTheorems.BorderedKnot.Statements
import Canon.Models.FurtherNotions.HatHomotopy

/-!
# The hat version of the Kauffman-state knot homology: proof

The homology of the Kauffman-state complex at `U = V = 0` is an invariant of the oriented knot.
-/

open scoped Manifold

namespace FurtherTheorems

open _root_.BorderedKnot BigradedVComplex Polynomial FurtherNotions

/-- The homology of the Kauffman-state complex with its variables set to zero is an invariant of the
oriented knot.

Route: the complexes over `F[v]` of two diagrams of one knot are bigraded homotopy equivalent, by
the invariance of the Kauffman-state complex (`nonempty_homologyIso_of_isDiagramOf_proved`), which
the source cites.  As the Alexander gradings are integral, the equivalence restricts to `F[v ^ 2]`
(`BorderedKnot.homotopyEquivalent_restrictToSquare`).  A bigraded homotopy equivalence gives
isomorphisms of the homologies at `v = 0` (`HatHomotopy.nonempty_hatHomology_equiv`), the source's
invariance of the associated graded object under filtered homotopy equivalences.  Departure: the
bigraded complex over the polynomials in `v` takes the place of the filtered complex. -/
theorem nonempty_hatHomology_equiv_of_isDiagramOf_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hD' : D'.IsDiagramOf K) :
    (D.complex.extendScalars.IsComplex ∧
      ∀ g h, D.complex.extendScalars.hatDifferential (Finsupp.single g 1) h =
        (D.vComplex.coefficient g h).eval 0) ∧
      ∀ (d : ℤ) (s : ℚ), Nonempty (D.complex.extendScalars.hatHomology d s ≃ₗ[ZMod 2]
        D'.complex.extendScalars.hatHomology d s) := by
  obtain ⟨⟨-, hint, he, hc, -⟩, hv, -⟩ := nonempty_homologyIso_of_isDiagramOf_proved K D D' hD hD'
  obtain ⟨⟨-, hint', he', hc', -⟩, -⟩ := nonempty_homologyIso_of_isDiagramOf_proved K D' D hD' hD
  refine ⟨⟨extendScalars_isComplex hc, fun g h => ?_⟩, HatHomotopy.nonempty_hatHomology_equiv
    (bigradedHomotopyEquivalent_iff.2 ⟨hc, hc',
      BorderedKnot.homotopyEquivalent_restrictToSquare hint hint' he he'
        (bigradedHomotopyEquivalent_iff.1 hv).2.2⟩)⟩
  rw [HatHomotopy.hatDifferential_eq, BigradedBaseChange.baseMap_single, constantCoeff_apply,
    ← coeff_zero_eq_eval_zero]
  exact coeff_contract two_ne_zero _ 0

end FurtherTheorems
