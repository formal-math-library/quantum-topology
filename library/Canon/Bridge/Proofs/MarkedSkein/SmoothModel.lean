/-
Smooth models of marked surfaces in which given curves are smooth diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Parametrisation
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.StraightModel

/-!
# Smooth models

Finitely many connected irreducible curves in general position on a compact oriented marked
surface are, on a homeomorphic marked surface with a smooth structure, the images of crossingless
diagrams of one curve.

## Main results

* `Canon.MarkedSurface.exists_smoothModel`: the smooth model.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

/-- **A smooth model.** -/
theorem exists_smoothModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {M : Set S}
    (hSM : _root_.MarkedSurface.IsMarkedSurface I S M) {n : ℕ} (C : Fin n → Set S)
    (hC : ∀ i, _root_.MarkedSurface.IsIrreducible M (C i) ∧ IsConnected (C i \ M))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) :
    ∃ (T : Canon.MarkedSurface) (h : T.carrier ≃ₜ S), h '' (T.marked : Set T.carrier) = M ∧
      ∀ i, ∃ D : CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧ h '' D.image = C i := by
  obtain ⟨T, h, hmark, hT'⟩ := exists_straightModel o hSM (fun i => (hC i).1) hT hK
  refine ⟨T, h, hmark, fun i => ?_⟩
  obtain ⟨hirr, hline, hstar⟩ := hT' i
  have hM : h.symm '' M = (T.marked : Set T.carrier) := by
    rw [← hmark, ← image_comp, h.symm_comp_self, image_id]
  have hconn : IsConnected (h.symm '' C i \ (T.marked : Set T.carrier)) := by
    rw [← hM, ← image_sdiff h.symm.injective]
    exact (hC i).2.image _ h.symm.continuous.continuousOn
  obtain ⟨D, h1, h2, h3⟩ := exists_curveDiagram_image_eq hirr hconn hline hstar
  exact ⟨D, h1, h2, by rw [h3, ← image_comp, h.self_comp_symm, image_id]⟩

end Canon.MarkedSurface

end
