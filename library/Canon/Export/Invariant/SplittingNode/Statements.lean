/-
Every Heegaard diagram is realised by a gradient-like flow.
-/
import Canon.Export.Invariant.FlowDiagram
import Canon.Export.Invariant.SplittingSurfaceCollar
import Canon.Manifold.Orientation
import Canon.Manifold3.HeegaardSplitting
import Canon.Surface.ClosedOriented
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Realisation of Heegaard diagrams

Two cut systems on a closed oriented surface are the diagram of a gradient-like flow on some
closed oriented 3-manifold.
-/

open scoped Manifold ContDiff
open Set

namespace Export

/-- Let `S` be a closed oriented surface of genus `g` and let `α`, `β` be two cut systems on it:
`g` disjoint smooth simple closed curves each, with connected complement. Then there are a closed
connected oriented 3-manifold `M` with a smooth Heegaard splitting `(H₁, H₂)` of genus `g` and an
oriented collar `C : S × ℝ → M` of the splitting surface with low side `H₁`, whose zero level
carries `S` diffeomorphically and with its orientation onto the surface, such that the splitting and
the images of the curves are those of a gradient-like flow: the `i`-th curve of `α` goes to the
circle in which the invariant manifold of the `i`-th of the `g` zeros of index one meets the
surface, and the `i`-th curve of `β` to that of the `i`-th of the `g` zeros of index one of the
reversed flow.

Catalogue: qt-thm-w-export-cutvertex-exists-splittingnode -/
theorem exists_splittingNode (g : ℕ) (S : Type) [TopologicalSpace S] [T2Space S]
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
      IsDiagramOfFlow H₁ H₂ (fun i z => C (α i z, 0)) (fun i z => C (β i z, 0)) :=
  sorry

end Export
