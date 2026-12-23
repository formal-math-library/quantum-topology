/-
Third families of circles that make a triple-diagram with the circles of a diagram.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram
import Canon.Lemmas.FloerAnalysis.TripleDiagram.AttachingFamily
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Triple-diagrams that extend a diagram

The lower and the upper circles of a diagram with analytic data are attaching circles off the
basepoint.  So a third family of disjoint smooth circles makes a triple-diagram with them when its
complement is connected and holds the basepoint.

## Main results

* `FloerAnalysis.isTripleDiagram_of_third`: triple-diagrams from a third family.
* `FloerAnalysis.TripleData.isPointedTriple`, `FloerAnalysis.TripleData.isCurveFamily`: the
  three families of triangle data.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerTheory.AbsoluteGrading

namespace FloerAnalysis

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **A third family of a diagram**: disjoint smooth circles whose complement is connected and holds
the basepoint make a triple-diagram with the circles of the diagram. -/
theorem isTripleDiagram_of_third {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγ : ∀ p ∉ ⋃ i, range (γ i), D.basepoint ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) :
    IsTripleDiagram D.lower D.upper γ D.basepoint :=
  ⟨isOfType_surface D, (isAttachingFamily_diagram D).1, (isAttachingFamily_diagram D).2,
    isAttachingFamily_of_component he hdis hγ⟩

namespace TripleData

variable (T : TripleData D)

/-- The families of triangle data are families of embedded circles, and each two cross. -/
theorem isCurveFamily :
    (IsCurveFamily D.lower ∧ IsCurveFamily D.upper ∧ IsCurveFamily T.third) ∧
      Crosses D.lower D.upper ∧ Crosses D.lower T.third ∧ Crosses D.upper T.third := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact ⟨⟨ha, hb, Diag.isCurveFamily_of_isSmoothEmbedding T.third_isSmoothEmbedding
    T.third_disjoint⟩, hab, T.transverse_lower, T.transverse_upper⟩

/-- **The three families of triangle data** are attaching circles in general position. -/
theorem isPointedTriple : IsPointedTriple D.lower D.upper T.third D.basepoint := by
  obtain ⟨-, hab, hac, hbc⟩ := T.isCurveFamily
  refine ⟨T.isTripleDiagram.isOfType, T.isTripleDiagram.first, T.isTripleDiagram.second,
    T.isTripleDiagram.third, isTransversePair_iff.2 hab, isTransversePair_iff.2 hac,
    isTransversePair_iff.2 hbc, eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h₁
  obtain ⟨j, hj⟩ := mem_iUnion.1 h₂
  obtain ⟨l, hl⟩ := mem_iUnion.1 h₃
  exact (T.no_triple_point i j l).subset ⟨⟨hi, hj⟩, hl⟩

end TripleData

end FloerAnalysis
