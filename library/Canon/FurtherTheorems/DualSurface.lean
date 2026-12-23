/-
Properly embedded surfaces dual to a first cohomology class of a 3-manifold.
-/
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.ThurstonNormOfHom
import Canon.TopManifold.Submanifold

/-!
# Properly embedded dual surfaces

Every class `φ ∈ H¹(M; ℤ)` of a 3-manifold `M` is the class of a map from `M` to the circle, and
the inverse image of a regular value is a properly embedded surface whose fundamental class is the
Poincaré–Lefschetz dual of `φ`.  By the Pontryagin–Thom construction all properly embedded
surfaces dual to `φ` arise in this way.

## Main definition

* `FurtherTheorems.DualSurface.IsProperDual φ S`: the set `S` is a compact orientable surface,
  properly embedded in `M` and dual to `φ`.
-/

open Manifold3

namespace FurtherTheorems.DualSurface

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The subset `S` of the 3-manifold `M` is a **properly embedded surface dual to** the class
`φ ∈ H¹(M; ℤ)`: it is a compact orientable surface, possibly empty, disconnected or with boundary,
as the spaces with a complexity `χ₋` are; it is properly embedded in `M`, that is, locally flat with
its boundary on the boundary of `M`; and it is the inverse image of a regular value of a map from
`M` to the circle that represents `φ`.

See more: kitayama-survey-thurston-norm p.5
Convention: duality in the Pontryagin–Thom form: a surface is dual to `φ` when it is a fibre of a circle map inducing `φ`, over a point near which the map is a product (topological regularity); the surface carries the orientation given by the map. -/
def IsProperDual (φ : IntegralFirstCohomology M x₀) (S : Set M) : Prop :=
  (∃ c : ℕ, Surface.HasChiMinus S c) ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsDualSurface φ S

end FurtherTheorems.DualSurface
