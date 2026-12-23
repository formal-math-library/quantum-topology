/-
A connected fibre of an essential map to the circle is no sphere: statement.
-/
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Basic
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Connected fibres of essential maps to the circle
-/

open Metric

namespace Export

/-- Let `M` be an irreducible 3-manifold and `f : M → S¹` continuous.

1. `f` has no lift `M → ℝ` through `t ↦ exp (i t)` exactly when it is not null-homotopic.
2. If there is no lift and the fibre `F = f⁻¹(1)` is a connected, properly embedded, two-sided
   surface, then `F` is not homeomorphic to the 2-sphere.

Catalogue: qt-thm-w-export-isempty-homeomorph-sphere
Convention: in place of transversality of `f` to `1` only what it gives is assumed, that the fibre is a properly embedded two-sided surface, so that a map transverse in the smooth or the topological sense is covered. -/
theorem isEmpty_homeomorph_sphere {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (f : C(M, Circle)) :
    ((¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x) ↔ ¬ f.Nullhomotopic) ∧
      (TopManifold.IsProperSubmanifold 3 2 (f ⁻¹' {1}) → Manifold3.IsTwoSided (f ⁻¹' {1}) →
        (¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x) → IsConnected (f ⁻¹' {1}) →
          IsEmpty ((f ⁻¹' {1} : Set M) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  sorry

end Export
