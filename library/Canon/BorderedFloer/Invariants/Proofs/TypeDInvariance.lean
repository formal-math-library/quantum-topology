/-
Invariance of the type D structure: the proof.
-/
import Canon.BorderedFloer.Invariants.Proofs.TypeAInvariance
import Canon.BorderedFloer.Invariants.Proofs.TypeDOfTypeA
import Canon.BorderedFloer.Invariants.Statements

/-!
# Invariance of the type D structure

The type D structure is a twist of the type A module, which is an invariant of the bordered
manifold, so it is an invariant as well.

## Main results

* `BorderedFloer.typeDStructure_invariant_proved`
-/

open scoped Manifold ContDiff

universe u v

namespace BorderedFloer

/-- **Invariance of the type D structure.**

Route: as in the source, each Heegaard move keeps the invariant, here by way of the type A module.
* The type D structure of a generic complex structure is a twist of the type A module
  (`FloerTheory.BorderedTwist.isTypeDStructure_module`), and homotopy equivalent modules have homotopy
  equivalent twists (`FloerTheory.BorderedTwist.isHomotopyEquivalent_typeD`).
* Provincially admissible diagrams exist by
  `FloerTheory.Bordered.exists_represents_provinciallyAdmissible`.
* Heegaard moves through provincially admissible diagrams are `FurtherProofs.exists_moves`.
* Other complex structures give the same module by
  `FurtherProofs.BorderedInvariance.haveNearModule_self`.
* Isotopies are `FurtherProofs.BorderedInvariance.HaveNearModule.of_isBetaIsotopy`.
* Slides of β-circles are `FurtherProofs.BorderedSlides.haveNearModule_of_isBetaSlide`, those of
  α-circles and α-arcs `FurtherProofs.BorderedInvariance.HaveNearModule.of_alphaSlide`.
* Stabilisations are `FurtherProofs.BorderedInvariance.haveNearModule_of_baseStabilisations`.

Departures: the algebra of the twist replaces a second count of curves.  There are no continuation
maps and no triangle maps: fingers lead to nice diagrams, where all generic structures count the
same polygons (`FurtherProofs.BorderedInvariance.curveCount_eq_ncard_of_isNiceBordered`).  A
manifold whose boundary is a sphere is treated apart
(`FurtherProofs.BorderedSphere.typeAInvariant`). -/
theorem typeDStructure_invariant_proved {k : ℕ} (Z : PointedMatchedCircle k) :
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
            ∀ J ∈ generic H, ∃ N : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N) ∧
        ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
          [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
          (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) {Y' : Type v}
          [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
          [IsManifold (𝓡∂ 3) ∞ Y'] (o' : Manifold.Orientation (𝓡∂ 3) Y') (φ' : Z.Surface → Y'),
          IsBorderedEquivalent o φ o' φ' →
          ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
            H'.Represents o' φ' → H'.IsProvinciallyAdmissible →
            ∀ J ∈ generic H, ∀ J' ∈ generic H',
            ∀ N N' : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N →
              H'.IsTypeDStructure J' N' → N.IsHomotopyEquivalent N' :=
  FloerTheory.BorderedInvariance.typeD_invariant_of_typeA
    (FloerTheory.Bordered.exists_genericSets_typeA fun _ _ h => FurtherProofs.typeAInvariant h)

end BorderedFloer
