/-
Equivalence of oriented knots of the 3-sphere by orientation-preserving homeomorphisms, and the
reversed mirror image of a knot.
-/
import Canon.Knot.Ambient
import Canon.Knot.Polygonal
import Canon.Knot.Stereographic
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Homotopy.Basic

/-!
# Oriented knots up to orientation-preserving homeomorphisms of the 3-sphere

An oriented knot is given by a parametrisation `k` of it by the unit circle; it is oriented by
the counterclockwise direction of the circle, and only the image and this direction matter.

## Main definitions

* `Knot.IsTameCurve k`: `k` is an embedded circle that a homeomorphism of the sphere carries onto
  a polygon.
* `Knot.CarriesOrientation h k k'`: `h` carries the oriented knot `k` onto the oriented knot `k'`.
* `Knot.HomeomorphEquivalent k k'`: some orientation-preserving homeomorphism of the sphere does.
* `Knot.reverseCurve k`: the knot with the opposite orientation.
* `Knot.reversedMirror k`: the mirror image of `k`, with the opposite orientation.
-/

open Metric Topology

namespace Knot

/-- A map `k` of the unit circle into the `3`-sphere is a *tame oriented knot* if it is a
topological embedding and some homeomorphism of the sphere onto itself carries its image onto a
polygonal knot, a simple closed polygon of Euclidean `3`-space carried into the sphere by the
inverse stereographic projection.  The homeomorphism is not asked to preserve orientation.

See more: standard textbooks
Convention: the knot is given by a parametrisation, run counterclockwise; the sphere is the unit sphere of ℝ⁴, and 3-space sits in it by the inverse stereographic projection from (0, 0, 0, 1). -/
def IsTameCurve (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  IsEmbedding k ∧
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧
      CoarseEquivalent (Set.range k) (stereoInv '' P)

variable {M : Type*} [TopologicalSpace M]

/-- The homeomorphism `h` of `M` carries the oriented knot `k` onto the oriented knot `k'`: there
is a homeomorphism `φ` of the circle homotopic to the identity, that is, one that preserves the
orientation of the circle, with `h (k z) = k' (φ z)` for all `z`.  Thus `h` maps the image of `k`
onto that of `k'` and the direction of `k` to the direction of `k'`.

See more: standard textbooks
Convention: the orientation of a knot is the counterclockwise direction of its parametrisation; for homeomorphisms of the circle, preserving orientation is being homotopic to the identity. -/
def CarriesOrientation (h : M ≃ₜ M) (k k' : Circle → M) : Prop :=
  ∃ φ : Circle ≃ₜ Circle,
    (φ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) ∧ ∀ z, h (k z) = k' (φ z)

/-- Two oriented knots `k`, `k'` of the oriented `3`-sphere are *equivalent* if some
orientation-preserving homeomorphism of the sphere carries the first onto the second with its
orientation.

See more: standard textbooks
Convention: the sphere is oriented as the boundary of the unit ball; the condition is the same for the opposite orientation; no isotopy is asked. -/
def HomeomorphEquivalent (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (Manifold.sphereOrientation 3).HomeomorphPreserves (Manifold.sphereOrientation 3) h ∧
      CarriesOrientation h k k'

/-- The knot `k` run in the opposite direction: `k` composed with complex conjugation of the unit
circle.

See more: kamada-knot-invariants-derived p.5 -/
noncomputable def reverseCurve (k : Circle → M) : Circle → M :=
  fun z => k z⁻¹

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere in its great 2-sphere
`x₂ = 0`: the restriction of the orthogonal reflection of Euclidean 4-space in that hyperplane. -/
noncomputable def mirrorReflection :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 4) (1 : ℝ)})ᗮ.reflection.toHomeomorph.subtype
    fun x => by simp

/-- The *reversed mirror image* `-k*` of the oriented knot `k`: the image of `k` under the
reflection of the 3-sphere in a great 2-sphere, run in the direction opposite to the one carried
over from `k`.

See more: kamada-knot-invariants-derived p.5
See more: friedl-vidussi-survey-twisted-alexander p.11
Convention: the 2-sphere of the reflection is x₂ = 0, which contains the pole of the stereographic projection, so this is the usual mirror (x, y, z) ↦ (x, y, -z) of 3-space; every orientation-reversing homeomorphism gives an equivalent knot. -/
noncomputable def reversedMirror (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  mirrorReflection ∘ reverseCurve k

end Knot
