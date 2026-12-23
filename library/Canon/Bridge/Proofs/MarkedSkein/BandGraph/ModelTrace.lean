/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopPath
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopTrace

/-!
# The trace of a triangulated model

The classical skein algebra of a triangulated model of a realisation embeds in a field, the edges
over the labels of the realisation going to algebraically independent elements `W`.  A loop of the
model then goes to the value in `W` of the band graph of the closed path of triangles that the
loop follows.

## Main results

* `MarkedSurface.TriangulatedModel.exists_trace_bandValue`: the trace and its values.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

open Canon Canon.TriangleGluing in
/-- **The trace of a model.**  The classical skein algebra of a model embeds in a field, the edge
over each label to an element of an algebraically independent family and each loop, in any of
whose colourings the strand runs along a closed path, to the band value of that path. -/
theorem TriangulatedModel.exists_trace_bandValue {R : Realisation o T} (m : TriangulatedModel R)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hX₁ : ¬m.X.HasOncePuncturedSphereComponent) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (Θ : Canon.MarkedSurface.ClassicalSkeinAlgebra m.X →+* K)
      (W : ι ⊕ Fin R.segmentCount → K), Function.Injective Θ ∧ AlgebraicIndependent ℤ W ∧
      (∀ e L, m.U.IsEdgeLink (m.edgeEquiv e) L →
        Θ (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk L.toCurveDiagram) = W e) ∧
      ∀ (B : Canon.MarkedSurface.ShiftBoxes m.X) (D : Canon.MarkedSurface.CurveDiagram m.X)
        (c : Fin m.U.numFaces × Fin 3 → ℕ) (hc : B.HasNormalColour m.U D c),
        D.numCurves = 1 → (∀ i, D.isArc i = false) →
        ∀ (d : ℕ) (p : CrossingPath R.triangulation.side d),
          IsStrandPath hc.isCornerData m.faceEquiv p →
          Θ (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk D) = p.bandValue W := by
  have hbm : m.X.BoundaryMarked := fun x hx => by
    have := hb _ (Finset.mem_coe.1 (m.image_marked ▸ mem_image_of_mem m.h (Finset.mem_coe.2 hx)))
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
      m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at this
    exact this
  obtain ⟨K, hK, hK', Θ, w, hinj, hind, hedge, hloop⟩ :=
    Canon.MarkedSurface.exists_classicalTrace_bandValue hbm hX₁ m.U
  refine ⟨K, hK, hK', Θ, fun e => w (m.edgeEquiv e), hinj, hind.comp _ m.edgeEquiv.injective,
    fun e L hL => hedge _ L hL, fun B D c hc h1 harc d p hp => ?_⟩
  exact hloop B D c hc h1 harc (side := R.triangulation.side) m.faceEquiv
    (fun e => m.edgeEquiv e) m.side_eq d p hp

end MarkedSurface

end
