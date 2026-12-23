/-
The bound for negative definite fillings: the proof.
-/
import Canon.FloerAnalysis.NegativeDefiniteFilling.Statements
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FurtherTheory.DefiniteForm.RelativeClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.NegativeDefiniteFilling.Proofs.OfKnots

/-!
# Negative definite fillings: proof

`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.correctionTerm_bound_of_knots` at the
absolute grading that exists by
`FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading`, for a form that
is negative on all relative classes, as it is when the boundary is a rational homology sphere. -/

open FurtherProofs.DInvariant

open scoped Manifold ContDiff

open AlgebraicTopology

namespace FloerAnalysis

/-- **Negative definite fillings bound the correction term** (Ozsváth–Szabó, Theorem 9.6).

Route: Ozsváth–Szabó's proof of Theorems 9.1 and 9.6, with departures. The filling less a ball is a
cobordism from the three-sphere, made free of rational first cohomology by surgery on loops
(`FurtherProofs.DInvariant.FloerAnalysis.exists_filling_subsingleton_cohomology_one`) and split
into one of one- and two-handles and one of two- and three-handles
(`FurtherProofs.DInvariant.FloerAnalysis.exists_split_handles`), which give the bound
(`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.chernSquare_add_le`); the second is one of
the first kind upside down, where the source maps `HF^∞` through the three-handles, and the number
changes its sign with the orientation
(`FurtherProofs.DInvariant.FloerTheory.MirrorDegree.isCorrectionTermModTwo_neg`,
`FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isCorrectionTerm_neg_of_towers`). In place of the
standard ordering of the knots the two-handles are attached one at a time between rational homology
spheres (`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_twoHandles`) and the
one-handles are cancelled by very negatively framed knots whose traces attain
(`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_oneTwo_of_attains`,
`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_attainingTraces`), which stands for
the source's Proposition on zero surgery; the standard form of `HF^∞` of connected sums of `S² × S¹`
is not used. In place of the isomorphism of `HF^∞` under a cobordism map and the dimension shift
formula, a knot that enlarges the order of the first homology gives signed windows of turns of
triangle maps between the surgery chains
(`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_knotWindows`), which with the
rational towers (`FurtherProofs.DInvariant.FloerTheory.RationalTower.hasRationalTowers_of_two`, from
`FurtherProofs.DInvariant.FloerTheory.MirrorDegree.haveInfinityTowers`) give the inequality over
both coefficients (`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_of_signedWindows`);
a knot that lowers the order is one that raises it upside down, and one that keeps it is two knots
that change it after a blow-up
(`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_keep_of_hasTwoHandles`), which stands
for the source's Proposition on negative surgery. The absolute grading is
`FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading`, and the
homology is independent of the diagram through
`FurtherProofs.DInvariant.FloerTheory.haveMatchedHomologies_of_step`. The value `2` of the Poincaré
sphere is not read from the surgery sequence of the trefoil: it is at least `2` by its negative
definite filling with `c₁² + b₂ ≥ 8`
(`FurtherProofs.DInvariant.FloerTheory.Poincare.isRationalHomologySphere_and_hasFillingAtLeast_eight`)
and at most `2` by a knot in a lens space of order seven whose surgeries of consecutive framings are
the sphere and a lens space of order eight
(`FurtherProofs.DInvariant.FloerTheory.Poincare.exists_eight_comparison`,
`FurtherProofs.DInvariant.FloerTheory.PoincareFilling.exists_negativeUnknot_classes`). -/
theorem correctionTerm_bound_of_isNegativeDefinite_proved :
    (∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
        (oX : Manifold.Orientation (𝓡∂ 4) X) (j : Y → X),
        ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j → o.IsBoundary j oX →
        FurtherTheory.HasNegativeDefiniteForm oX →
        ∀ s : SpinCStructure oX, RestrictsTo o j s t →
          Function.Bijective
            (FurtherTheory.relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2) ∧
          (∃! d, IsCorrectionTerm o t d) ∧ (∃! d, IsCorrectionTermModTwo o t d) ∧
          (∃! q, IsChernSquare oX s q) ∧
            ∀ d q, IsCorrectionTerm o t d ∨ IsCorrectionTermModTwo o t d →
              IsChernSquare oX s q →
                q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d) ∧
    ∀ (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P),
      Manifold3.IsBrieskornManifold ![2, 3, 5] P o →
        ∀ d, (IsCorrectionTerm o t d ↔ d = 2) ∧ (IsCorrectionTermModTwo o t d ↔ d = 2) := by
  obtain ⟨hbound, hP⟩ := FloerTheory.NegativeDefinite.correctionTerm_bound_of_knots
    FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading
  refine ⟨fun Y _ _ _ _ _ _ o t hY X _ _ _ _ _ _ oX j hj hb hX s hs => ?_, hP⟩
  have hlift := (FurtherTheory.bijective_relativeToAbsolute_iff ℚ ℚ _ 2).2
    (FloerAnalysis.isRelativeRestrictionBijective_boundary hY hb)
  exact ⟨hlift, (hbound Y o t hY X oX j hj hb
    (FurtherTheory.isNegativeDefinite_iff.2 ⟨hX, hlift.1⟩) s hs).2⟩

end FloerAnalysis
