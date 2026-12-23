/-
Closed oriented surfaces in a closed oriented 3-manifold as fibres of circle-valued maps.
-/
import Canon.Manifold.Period

/-!
# Surfaces as fibres of circle-valued maps

Every closed oriented surface in a closed oriented 3-manifold is the fibre over `1` of a smooth map
`θ` to the unit circle of which `1` is a regular value, by the construction of Pontryagin.  The
closed one-form `dθ / 2π` is then dual to the surface.

## Main definitions

* `InstantonFloer.Admissible.FibreSurface I M`: a surface with a map.
* `InstantonFloer.Admissible.FibreSurface.carrier`: the points of the surface.
* `InstantonFloer.Admissible.FibreSurface.map`: the map.
* `InstantonFloer.Admissible.FibreSurface.dualForm`: the dual one-form.
* `InstantonFloer.Admissible.FibreSurface.ofMap`: the fibre of a map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A closed oriented surface in the closed oriented 3-manifold `M`, with a smooth map `θ` to the
unit circle of which it is the fibre over the regular value `1`.  It is oriented so that the
direction in which `θ` turns anticlockwise, put before an oriented basis of the surface, gives the
orientation of `M`. -/
def FibreSurface : Type _ :=
  {R : Set M × (M → ℂ) // R.1 = {p | R.2 p = 1} ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ R.2 ∧
    (∀ p, ‖R.2 p‖ = 1) ∧ ∀ p, R.2 p = 1 → Manifold.angularForm I R.2 p ≠ 0}

namespace FibreSurface

variable {I M} (R : FibreSurface I M)

/-- The points of the surface. -/
def carrier : Set M := R.1.1

/-- The map to the circle. -/
def map : M → ℂ := R.1.2

/-- The closed one-form `dθ / 2π`, which is dual to the surface. -/
def dualForm : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.angularForm I R.map

/-- The fibre over the regular value `1` of a map to the circle. -/
def ofMap {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h : ∀ p, ‖θ p‖ = 1)
    (h' : ∀ p, θ p = 1 → Manifold.angularForm I θ p ≠ 0) : FibreSurface I M :=
  ⟨({p | θ p = 1}, θ), rfl, hθ, h, h'⟩

end FibreSurface

end InstantonFloer.Admissible
