/-
The circles round the holes of the standard surface of genus `g` form a cut system.
-/
import Canon.Surface.Basic
import Canon.Manifold3.CutAlong
import Canon.Surface.Curve
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# A cut system of the standard surface

The standard surface of genus `g` is the smooth surface in `ℝ³` of `Canon.Surface.Basic`, a double
of the disc with `g` round holes; the boundary circle of the `i`-th hole runs round the `i`-th
handle.
-/

open scoped Manifold ContDiff
open Function

namespace Export

/-- For every `g ≥ 0` the standard closed surface of genus `g` has `g` smooth simple closed curves
`c i`, the `i`-th being the circle round the `i`-th hole, that form a cut system: they are
pairwise disjoint, their complement is connected, and cutting the surface along their union
leaves a sphere with `2 g` open discs removed.

Catalogue: qt-thm-w-export-exists-iscutsystem
Convention: the curve round the i-th handle is taken to be the rim of the i-th hole in the plane of symmetry; a smooth curve is a smoothly embedded circle in ℝ³ lying on the surface; cutting is that of `Manifold3.IsCutAlong`, which is stated for spaces of every dimension. -/
theorem exists_cutSystem_standard (g : ℕ) :
    ∃ c : Fin g → Set (Surface.standard g), (∀ i, Surface.IsSimpleClosedCurve (c i)) ∧
      (∀ i, c i = {q : Surface.standard g | q.1 2 = 0 ∧
          (q.1 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q.1 1 ^ 2 = (1 / (3 * (g : ℝ))) ^ 2}) ∧
      (∀ i, ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ Set.range γ = Subtype.val '' c i) ∧
      Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ ∧
      ∃ K : Set (Surface.standard g), Manifold3.IsCutAlong (⋃ i, c i) K ∧
        Surface.IsOfType K 0 (2 * g) 0 :=
  sorry

end Export
