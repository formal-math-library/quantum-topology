/-
Families of attaching circles of a diagram.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Families of attaching circles

## Main results

* `FloerAnalysis.isAttachingFamily_of_component`: disjoint smooth circles whose complement is
  connected and holds the basepoint are attaching circles.
* `FloerAnalysis.isAttachingFamily_diagram`: so are the two families of a diagram.
* `FloerAnalysis.isTransversePair_iff`: transversality by the velocities.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerTheory.AbsoluteGrading

namespace FloerAnalysis

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- The circles of a diagram are two families of attaching circles off the basepoint. -/
theorem isAttachingFamily_diagram :
    IsAttachingFamily D.lower D.basepoint ∧ IsAttachingFamily D.upper D.basepoint := by
  have key : ∀ {a : Fin (D.genus + 1 - 1) → Circle → D.Surface}, IsPointedSystem D.basepoint a →
      IsAttachingFamily a D.basepoint := fun h =>
    ⟨h.isSmoothEmbedding, h.disjoint, h.isConnected_compl.isPreconnected, fun hz =>
      let ⟨i, hi⟩ := mem_iUnion.1 hz
      h.notMem i hi⟩
  exact ⟨key (isPointedSystem_lower D), key (isPointedSystem_upper D)⟩

/-- Disjoint smooth circles whose complement is connected and holds the basepoint are attaching
circles. -/
theorem isAttachingFamily_of_component {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {γ : Fin d → Circle → S} {z : S}
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγ : ∀ p ∉ ⋃ i, range (γ i), z ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) :
    IsAttachingFamily γ z := by
  obtain ⟨p, hp⟩ :=
    (dense_compl_iUnion_range (Diag.isCurveFamily_of_isSmoothEmbedding he hdis)).nonempty
  exact ⟨he, hdis, isPreconnected_of_forall z fun p hp =>
    ⟨connectedComponentIn (⋃ i, range (γ i))ᶜ p, connectedComponentIn_subset _ _, hγ p hp,
      mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩,
    connectedComponentIn_subset _ _ (hγ p hp)⟩

/-- Two families are transverse when their velocities at common points are linearly independent. -/
theorem isTransversePair_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Circle → S} : IsTransversePair a b ↔ CurveFamily.Crosses a b := by
  refine forall₄_congr fun i j s t => imp_congr_right fun _ => not_congr ?_
  rw [crossingSign, ← sign_eq_zero_iff (α := ℝ)]
  cases SignType.sign ((starRingEnd ℂ) (velocity (a i) s) * velocity (b j) t).im <;> simp

end FloerAnalysis
