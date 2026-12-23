import Canon.Surface.ClosedOriented
import Canon.Surface.Torus
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Closed surfaces of genus one

A closed oriented smooth surface of genus one is the standard torus.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- A closed connected oriented smooth surface of genus one has an orientation-preserving
diffeomorphism onto the torus `S¹ × S¹` with its product structure and standard orientation.

Catalogue: qt-thm-w-export-exists-diffeomorph-torus -/
theorem exists_diffeomorph_torus_of_genusOne {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S 1) :
    ∃ f : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      Sg.orientation.Preserves Surface.torusOrientation f :=
  sorry

end Export
