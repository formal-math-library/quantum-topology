/-
The pairing theorem.
-/
import Canon.BorderedFloer.Invariants.Proofs.PairingOfTypeA
import Canon.BorderedFloer.Invariants.Proofs.TypeAInvariance

/-!
# The pairing theorem

The hat complex of a glued manifold is the box tensor product of the bordered invariants of its two
halves.

## Main results

* `BorderedFloer.boxDifferential_homotopyEquivalent_hatBoundaryMap_proved`
-/

open scoped Manifold ContDiff

-- Without this the norm of `ℂ` would be that of its star algebra, which is equal to the norm of the
-- statement but another term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2001] Real.normedCommRing

namespace BorderedFloer

/-- **The pairing theorem**: `BorderedFloer.boxDifferential_homotopyEquivalent_hatBoundaryMap`.

Route: the proof of Lipshitz, Ozsváth and Thurston by nice diagrams.
* Every bordered manifold has an admissible nice diagram (`FurtherProofs.exists_isNiceBordered`).
* Two such diagrams glue to a nice diagram (`BorderedFloer.Gluing.isNiceDiagram_gluedDiagram`) of
  the closed manifold (`BorderedFloer.Gluing.isDiagramOf_gluedDiagram`).
* In a nice bordered diagram a generic structure counts the rigid polygons and half-strips, so the
  higher operations vanish (`FloerTheory.BorderedPairing.exists_countsRigid_of_generic`).
* In the glued diagram it counts the empty bigons and rectangles, by the theorem of Sarkar and Wang
  (`FloerAnalysis.counts_in_nice_diagrams_polygonDomain`), and these match
  (`FloerTheory.BorderedPairing.exists_nice_pairing`).
* Admissible diagrams have bounded modules
  (`FloerTheory.BorderedPairing.exists_isTypeAModule_isBounded`,
  `FloerTheory.BorderedPairing.exists_isTypeDStructure_isBounded`).
* Other diagrams follow from the invariance of the bordered invariants
  (`FurtherProofs.typeAInvariant`, `FloerTheory.Bordered.typeDInvariant`) and of the closed complex
  (`FloerTheory.HatInvariance.holdsForGenericPath_isChainHomotopyEquivalent`).

Departures: the box tensor product of representatives, one of them bounded, replaces the derived
tensor product (`BorderedFloer.isChainHomotopyEquivalent_of_representatives`), and nice diagrams
come from finger moves alone. -/
theorem boxDifferential_homotopyEquivalent_hatBoundaryMap_proved {k : ℕ}
    (W : PointedMatchedCircle k) {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
    [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
    (o₁ : Manifold.Orientation (𝓡∂ 3) Y₁) (φ₁ : W.reverse.Surface → Y₁)
    (h₁ : IsBorderedManifold W.reverse o₁ φ₁) {Y₂ : Type*} [TopologicalSpace Y₂] [T2Space Y₂]
    [ChartedSpace (EuclideanHalfSpace 3) Y₂] [IsManifold (𝓡∂ 3) ∞ Y₂]
    (o₂ : Manifold.Orientation (𝓡∂ 3) Y₂) (φ₂ : W.Surface → Y₂) (h₂ : IsBorderedManifold W o₂ φ₂)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (j₁ : Y₁ → Y) (j₂ : Y₂ → Y)
    (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂) :
    (∃ H : AnalyticBorderedDiagram W.reverse, H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun
            (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
          ∃ M : AInfinityModule (borderedDGA W.reverse), H.IsTypeAModule J M ∧ M.IsBounded) ∧
      (∃ H : AnalyticBorderedDiagram W, H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun
            (J : ℝ → ∀ a : H.Surface, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a) =>
          ∃ N : TypeDStructure (borderedDGA W.reverse), H.IsTypeDStructure J N ∧ N.IsBounded) ∧
      ∀ (M : AInfinityModule (borderedDGA W.reverse))
        (N : TypeDStructure (borderedDGA W.reverse)),
        IsTypeARepresentative o₁ φ₁ M → IsTypeDRepresentative o₂ φ₂ N →
        M.IsBounded ∨ N.IsBounded →
        ∀ D : HeegaardFloer.AnalyticDiagram oY,
          Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
            (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
            {D.inclusion D.basepoint} →
          D.HoldsForGenericPath fun
              (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
                TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
            IsChainHomotopyEquivalent (D.hatBoundaryMap J) (boxDifferential M N) :=
  FurtherProofs.pairing_of_typeA hj (FurtherProofs.typeAInvariant h₁)
    (FurtherProofs.typeAInvariant h₂)

end BorderedFloer
