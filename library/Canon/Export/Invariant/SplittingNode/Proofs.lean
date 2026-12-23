/-
Proof that every Heegaard diagram is realised by a gradient-like flow.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Export.Invariant.SplittingNode.Statements

/-!
# Realisation of Heegaard diagrams: proof

## Main results

* `Export.exists_splittingNode_proved`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

-- The instance paths of the statement, which further imports would change.
attribute [local instance 10000] chartedSpaceSelf ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot

namespace Export

/-- Two cut systems on a closed oriented surface are the diagram of a gradient-like flow.

Route: departure from attaching 2-handles to the thickened surface and capping the spheres with
balls: two copies of the lower part of a standard flow are glued along the surface
(`Canon.CutVertex.exists_splittingNode`), using that any two maximal cut systems differ by a
positive diffeomorphism (`Canon.CutVertex.exists_diffeomorph_image_eq`). The Morse function is a
self-indexing function of that flow
(`Canon.HeegaardFlow.MiddleSurface.exists_isSelfIndexing`), and the surface is moved along the flow
to its middle level by `Canon.HeegaardFlow.MiddleSurface.exists_shift`; the circles are read there
by `Canon.HeegaardFlow.MiddleSurface.isDiagramOfFlow`. -/
theorem exists_splittingNode_proved (g : ℕ) (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S g) (α β : Fin g → Circle → S)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαc : IsConnected (⋃ i, range (α i))ᶜ)
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hβc : IsConnected (⋃ i, range (β i))ᶜ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡 3) M)
      (H₁ H₂ : Set M) (C : S × ℝ → M),
      Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ ∧
      IsSplittingSurfaceCollar Sg.orientation o H₁ H₂ C ∧
      IsDiagramOfFlow H₁ H₂ (fun i z => C (α i z, 0)) (fun i z => C (β i z, 0)) := by
  obtain ⟨M, H₁, H₂, C, hC, hinj, hor, h₁, h₂, hr, hs, hconn, hflow⟩ :=
    Sg.exists_flowDiagram hα hαd hαc hβ hβd hβc
  exact ⟨M.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hconn, Manifold.Orientation.ofOther M.orientation, H₁, H₂, C, hs,
    ⟨hC, hinj, hor, h₁, h₂, hr⟩, hflow⟩

end Export

end
