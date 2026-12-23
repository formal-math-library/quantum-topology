/-
Invariance of the type A module: the proof.
-/
import Canon.BorderedFloer.Invariants.Proofs.Reduction
import Canon.BorderedFloer.Invariants.Proofs.TypeAInvariance
import Canon.BorderedFloer.Invariants.Statements

/-!
# Invariance of the type A module

The type A modules of two provincially admissible diagrams of one bordered manifold are homotopy
equivalent, since each Heegaard move keeps the module.

## Main results

* `BorderedFloer.typeAModule_invariant_proved`
-/

open scoped Manifold ContDiff

universe u v

namespace BorderedFloer

/-- **Invariance of the type A module.**

Route: as in the source, each Heegaard move keeps the module.
* Provincially admissible diagrams exist by
  `FloerTheory.Bordered.exists_represents_provinciallyAdmissible`, and their counts form an
  A-infinity module by `FloerTheory.Bordered.holdsForGenericStructure_typeA`.
* Heegaard moves through provincially admissible diagrams are `FurtherProofs.exists_moves`.
* Other complex structures give the same module by
  `FurtherProofs.BorderedInvariance.haveNearModule_self`.
* Isotopies are `FurtherProofs.BorderedInvariance.HaveNearModule.of_isBetaIsotopy`.
* Slides of β-circles are `FurtherProofs.BorderedSlides.haveNearModule_of_isBetaSlide`, those of
  α-circles and α-arcs `FurtherProofs.BorderedInvariance.HaveNearModule.of_alphaSlide`.
* Stabilisations are `FurtherProofs.BorderedInvariance.haveNearModule_of_baseStabilisations`.

Departures: there are no continuation maps and no triangle maps.  Fingers lead to nice diagrams,
where all generic structures count the same polygons
(`FurtherProofs.BorderedInvariance.curveCount_eq_ncard_of_isNiceBordered`).  A finger cancels
generators in pairs, and a slide is made in one square of a nice diagram.  A manifold whose boundary
is a sphere is treated apart (`FurtherProofs.BorderedSphere.typeAInvariant`). -/
theorem typeAModule_invariant_proved {k : ℕ} (Z : PointedMatchedCircle k) :
    (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
        (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y), IsBorderedManifold Z o φ →
        ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible) ∧
      ∃ generic : ∀ H : AnalyticBorderedDiagram Z,
          Set (ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a),
        (∀ H : AnalyticBorderedDiagram Z, H.HoldsForGenericStructure
          fun (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
            J ∈ generic H) ∧
        (∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
            (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
            (H : AnalyticBorderedDiagram Z), H.Represents o φ → H.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M) ∧
        ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
          [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
          (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) {Y' : Type v}
          [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
          [IsManifold (𝓡∂ 3) ∞ Y'] (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y'),
          IsBorderedEquivalent o φ o' φ' →
          ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
            H'.Represents o' φ' → H'.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∀ J' ∈ generic H',
            ∀ M M' : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M →
              H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' :=
  FloerTheory.Bordered.exists_genericSets_typeA fun _ _ h => FurtherProofs.typeAInvariant h

end BorderedFloer
