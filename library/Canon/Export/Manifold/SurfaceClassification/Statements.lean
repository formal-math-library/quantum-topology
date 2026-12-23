import Canon.Surface.ClosedOriented
import Canon.Topology.MappingClassGroup.StandardSurface
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Classification of closed oriented surfaces up to diffeomorphism

A closed oriented smooth surface of genus `g` is diffeomorphic to the standard one, respecting
orientations.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- A closed connected oriented smooth surface of genus `g` has an orientation-preserving
diffeomorphism onto the standard closed surface of genus `g`, whichever orientation the latter
carries.

Catalogue: qt-thm-w-export-exists-diffeomorph-of-issurfaceoftype
Convention: the standard surface is the connected sum of `g` tori in a row, the sphere for `g = 0`; each orientation of it is allowed, the standard one among them. -/
theorem exists_diffeomorph_standard_of_closedOriented {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g)
    (o : Manifold.Orientation (𝓡 2) (StandardSurface g).carrier) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardSurface g).carrier, Sg.orientation.Preserves o e :=
  sorry

end Export
