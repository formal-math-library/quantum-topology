/-
Lemmas only: surfaces with complex tangent planes near a given curve.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.Curve

/-!
# Surfaces near a curve

Curves near a given one are surfaces of the same domain whose tangent planes are complex lines; the
complex structure of the domain changes.

## Main definitions

* `BareCurves.around`: the bare maps near a given one, at near times.
* `BareCurves.HasComplexPlaneAt`: immersed surfaces with complex tangent planes.
* `BareCurves.nearTangent`: the surfaces near a given one, with their tangent planes.

This file contains definitions for lemmas only.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The bare maps near `u` at times near `t`; nodes may be smoothed. -/
def around {X : Type} [TopologicalSpace X] {L : Set X} (t : ℝ) (u : BareMap L) :
    Filter (ℝ × BareMap L) :=
  ⨆ P : Finset u.carrier, (𝓝 t ×ˢ u.exactApproach P).map
    fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The surface `w` is immersed at `p`, and its tangent plane is a complex line for `J` with the
orientation of the surface. -/
def HasComplexPlaneAt (J : EndoField E X) (w : S → X) (p : S) : Prop :=
  Function.Injective (curveDeriv (E := E) w p) ∧ ∀ v, v ≠ 0 → ∃ v',
    structureAt J (w p) (curveDeriv (E := E) w p v) = curveDeriv w p v' ∧
      0 < v 1 * v' 0 - v 0 * v' 1

variable (E) in
/-- The maps near `u`, with their first derivatives. -/
def nearTangent [IsManifold (𝓡∂ 2) ∞ S] (u : S → X) : Filter (S → X) :=
  ⨅ q ∈ {q : Set (TangentBundle (𝓡∂ 2) S) × Set (TangentBundle 𝓘(ℝ, E) X) |
      IsCompact q.1 ∧ IsOpen q.2 ∧ MapsTo (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u) q.1 q.2},
    𝓟 {w | MapsTo (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) w) q.1 q.2}

end BareCurves
