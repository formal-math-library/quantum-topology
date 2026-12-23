/-
Data for holomorphic triangles on triple-diagrams of positive genus.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists

/-!
# Data for triangles on triple-diagrams

## Main definitions

* `FloerAnalysis.IsTripleDiagram.triangleData`: data of a triple-diagram of positive genus.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **Data for holomorphic triangles**, chosen for a third family in general position that makes a
triple-diagram of positive genus with the circles of a diagram. -/
def IsTripleDiagram.triangleData {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hT : IsTripleDiagram D.lower D.upper γ D.basepoint) (hl : CurveFamily.Crosses D.lower γ)
    (hu : CurveFamily.Crosses D.upper γ)
    (h3 : ∀ i j l, range (D.lower i) ∩ range (D.upper j) ∩ range (γ l) = ∅)
    (hd : 0 < D.genus + 1 - 1) : TripleData D :=
  let Δ := (AnalyticBridge.tripleOf hd hT.third.1 hT.third.2.1 hl hu h3 hT.third.2.2.2 fun _ hp =>
    hT.third.2.2.1.subset_connectedComponentIn hp subset_rfl
      hT.third.2.2.2).nonempty_multiAnalyticData.some
  { third := γ
    isTripleDiagram := hT
    transverse_lower := hl
    transverse_upper := hu
    no_triple_point := h3
    marked := Δ.marked
    basepoint_mem := Δ.w_mem 0
    nearDiagonal := Δ.nearDiagonal
    metric := Δ.metric
    exists_isNearlySymmetric :=
      Δ.exists_isNearlySymmetric.imp fun J h => ⟨h 0 1, h 1 2, h 2 0⟩
    meetsEveryRegion := by
      have h := Δ.meetsEveryRegion
      simp only [AnalyticBridge.tripleOf] at h
      rwa [AnalyticBridge.iUnion_three D.lower D.upper γ] at h
    disjoint_closure := disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨Δ.disjoint_closure 0, Δ.disjoint_closure 1⟩, Δ.disjoint_closure 2⟩ }

end FloerAnalysis

end
