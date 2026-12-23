/-
Sufficiently large and Haken manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.BoundaryIncompressible
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Haken
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Haken manifolds in the two parts of the library

A surface that witnesses sufficient largeness here witnesses it in the other part of the library.  Back, the
surface must be connected and no disc isotopic into the boundary.

## Main results

* `Manifold3.IsSufficientlyLarge.toOther`, `Manifold3.IsHaken.toOther`: from this library.
* `Manifold3.IsSufficientlyLarge.isWitness_of_other`: a witness from a surface of the other one.
-/

open Set Topology Metric
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A sufficiently large space is a 3-manifold. -/
theorem IsSufficientlyLarge.isTopologicalManifold_three (h : IsSufficientlyLarge M) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨S, -, -, -, -, hinc, -⟩ := h
  exact hinc.isSurfaceIn.isTopologicalManifold

/-- A sufficiently large 3-manifold is sufficiently large in the other part of the library. -/
theorem IsSufficientlyLarge.toOther (h : IsSufficientlyLarge M) : Canon.IsSufficientlyLarge M := by
  have hM := h.isTopologicalManifold_three
  obtain ⟨S, hK, hS, hsub, h2, hinc, hb⟩ := h
  exact ⟨hM.toOther, S, hS.nonempty, hK, h2.toOther hM (hsub.isTopologicalManifold hM),
    hinc.toOther h2 hS, hb.toOther hM (hsub.isProperlyEmbeddedSurface h2 hM)⟩

/-- A connected Haken manifold is Haken in the other part of the library. -/
theorem IsHaken.toOther [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    [ConnectedSpace M] (h : IsHaken M) : Canon.IsHaken M := by
  obtain ⟨hK, hor, hirr, hsl⟩ := h
  have hM := hsl.isTopologicalManifold_three
  have := hM.t2Space
  have := hM.secondCountableTopology
  exact ⟨hK, inferInstance, Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor,
    hirr.toOther hM, hsl.toOther⟩

/-- A connected surface of the other part of the library that witnesses sufficient largeness does so here,
unless it is a disc isotopic into the boundary. -/
theorem IsSufficientlyLarge.isWitness_of_other (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hK : IsCompact S) (hc : IsConnected S) (h2 : Canon.IsTwoSided S)
    (hinc : Canon.IsIncompressible S) (hb : Canon.IsBoundaryIncompressible S)
    (hiso : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) → ¬ IsIsotopicIntoBoundary S) :
    IsSufficientlyLarge.IsWitness S :=
  ⟨hK, hc, hinc.properlyEmbedded.isProperSubmanifold, h2.toManifold3,
    hinc.toManifold3 hM h2 hc hiso, hb.toManifold3 hM⟩

end Manifold3
