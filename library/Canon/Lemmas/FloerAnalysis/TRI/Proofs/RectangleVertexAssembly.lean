/-
The ends at the four vertices of the rectangles of a moved family.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedChart
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVertexCore
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedSplice
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexTurned

/-!
# The gluing at the four vertices

A rectangle of index `-1` that is regular in each turn of height at least a fifth is glued to a
regular disc of index `1` at each of its vertices: in one turn the vertex is at an infinite end
and the height is large enough, and the gluing there gives the end (Ozsváth and Szabó, proof of
Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.isGluedEnd_first`,
  `FloerAnalysis.MultiAnalyticData.isGluedEnd_second`,
  `FloerAnalysis.MultiAnalyticData.isGluedEnd_third`,
  `FloerAnalysis.MultiAnalyticData.isGluedEnd_last`: the four ends.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

open Duality (halfTurn classMap classEquiv reversePath)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : Topology.IsEmbedding e)

omit [Fact (1 ≤ p)] in
/-- A turned class of discs has the same index. -/
theorem isMaslovIndex_classMap {a b : Fin N} (hab : a ≠ b)
    {x x' : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x x'}
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1) :
    IsMaslovIndex (range ∘ D.curve b) (range ∘ D.curve a) (classMap φ) 1 :=
  (Duality.hasClassMaslovIndex_classEquiv_iff (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) (D.pair a b hab).crosses φ 1).2 hφ

variable {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → D.PathOn} {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v x' y' z' v' : SymmetricProductSpace D.Surface D.d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hil : i ≠ l) (hjo : j ≠ o)
  (hreg : IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J q)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hp hp' hij hjl hlo hio hil hjo hP hJ hreg

/-- **The end at the first vertex.** -/
theorem isGluedEnd_first
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x' y z v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x x'}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x x' φ)
    (hureg : TR.IsRegularDisc p (P 0) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      x x' u) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (vertexEndSet
      (fun m : ↥(rectangleModuli J (spliceRectangleFirst φ R)) => m.1.2) (fun m => m.1.1) 0
      q.1 q.2 (halfTurn u)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  obtain ⟨hh, hb, -⟩ := id hq
  refine isGluedEnd_vertexEndSet_first hh ?_
    (fun h => Δ.isGluedEnd_frameEndSet_first hemb hp hp' hij hjl hlo hio.symm hil
      hP hJ hq (hreg.1 h).1 hR hu hureg hφ) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 0).symm
  · rw [turnClass_spliceRectangleFirst hNc hNo hNd φ R]
    exact Δ.isGluedEnd_frameEndSet_last hemb hp hp' hjl hlo hio.symm hij hjo
      (isNearlySymmetricPathFor_turnedPaths hP) hJ.turned
      (turnPair_mem hq) (hreg.2 h).1
      (hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve o)
        (D.pair i j hij).crosses (D.pair i o hio).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (isMaslovIndex_classMap hij hφ)

/-- **The end at the second vertex.** -/
theorem isGluedEnd_second
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y' z v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) y y'}
    (hφ : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y y' φ)
    (hureg : TR.IsRegularDisc p (P 1) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      y y' u) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (vertexEndSet
      (fun m : ↥(rectangleModuli J (spliceRectangleSecond φ R)) => m.1.2) (fun m => m.1.1) 1
      q.1 q.2 (halfTurn u)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isGluedEnd_vertexEndSet_second hh ?_ (fun h => ?_) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 1).symm
  · rw [turnClass_turnClass_spliceRectangleSecond hNc hNo hNd φ R]
    exact Δ.isGluedEnd_frameEndSet_last hemb hp hp' hlo hio.symm hij hjl hil.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned (turnPair_mem (turnPair_mem hq)) (hreg.1 h).2
      (hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve i)
        (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (isMaslovIndex_classMap hjl hφ)
  · rw [turnClass_spliceRectangleSecond hNc hNo hNd φ R]
    exact Δ.isGluedEnd_frameEndSet_first hemb hp hp' hjl hlo hio.symm hij hjo
      (isNearlySymmetricPathFor_turnedPaths hP) hJ.turned
      (turnPair_mem hq) (hreg.2 h).1 hR₁ hu hureg hφ

/-- **The end at the third vertex.** -/
theorem isGluedEnd_third
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z' v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) z z'}
    (hφ : IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 2) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) z z' φ)
    (hureg : TR.IsRegularDisc p (P 2) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      z z' u) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (vertexEndSet
      (fun m : ↥(rectangleModuli J (spliceRectangleThird φ R)) => m.1.2) (fun m => m.1.1) 2
      q.1 q.2 (halfTurn u)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  have hR₂ := hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.isCurveFamily_curve i) (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isGluedEnd_vertexEndSet_third hh ?_ (fun h => ?_) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 2).symm
  · rw [turnClass_spliceRectangleThird hNc hNo hNd φ R,
      turnClass_spliceRectangleSecond (joinsCloseMaps_turn hNc) hNo hNd φ (turnClass R)]
    exact Δ.isGluedEnd_frameEndSet_first hemb hp hp' hlo hio.symm hij hjl hil.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned (turnPair_mem (turnPair_mem hq)) (hreg.1 h).2 hR₂ hu hureg hφ
  · rw [turnClass_turnClass_turnClass_spliceRectangleThird hNc hNo hNd φ R]
    exact Δ.isGluedEnd_frameEndSet_last hemb hp hp' hio.symm hij hjl hlo hjo.symm
      (isNearlySymmetricPathFor_turnedPaths
        (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)))
      hJ.turned.turned.turned (turnPair_mem (turnPair_mem (turnPair_mem hq))) (hreg.2 h).2
      (hR₂.turnClass (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.isCurveFamily_curve j)
        (D.pair l o hlo).crosses (D.pair l j hjl.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (isMaslovIndex_classMap hlo hφ)

/-- **The end at the last vertex.** -/
theorem isGluedEnd_last
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v'}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v' v}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v' v φ)
    (hureg : TR.IsRegularDisc p (P 3) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))
      v' v u) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsGluedEnd (vertexEndSet
      (fun m : ↥(rectangleModuli J (spliceRectangleLast R φ)) => m.1.2) (fun m => m.1.1) 3
      q.1 q.2 u) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  have hR₂ := hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.isCurveFamily_curve i) (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isGluedEnd_vertexEndSet_last hh ?_
    (fun h => Δ.isGluedEnd_frameEndSet_last hemb hp hp' hij hjl hlo hio.symm hil
      hP hJ hq (hreg.1 h).1 hR hu hureg hφ) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 3).symm
  · rw [turnClass_spliceRectangleLast hNc hNo hNd R φ,
      turnClass_spliceRectangleThird (joinsCloseMaps_turn hNc) hNo hNd (classMap φ) (turnClass R),
      turnClass_spliceRectangleSecond (joinsCloseMaps_turn (joinsCloseMaps_turn hNc)) hNo hNd
        (classMap φ) (turnClass (turnClass R))]
    exact Δ.isGluedEnd_frameEndSet_first hemb hp hp' hio.symm hij hjl hlo hjo.symm
      (isNearlySymmetricPathFor_turnedPaths
        (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)))
      hJ.turned.turned.turned (turnPair_mem (turnPair_mem (turnPair_mem hq))) (hreg.2 h).2
      (hR₂.turnClass (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.isCurveFamily_curve j)
        (D.pair l o hlo).crosses (D.pair l j hjl.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (isMaslovIndex_classMap hio hφ)

end MultiAnalyticData

end FloerAnalysis
