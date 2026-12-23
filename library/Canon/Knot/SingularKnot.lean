/-
Singular knots: smooth maps of the circle to three-space that are not embeddings.
-/
import Canon.Geometry.Manifold.DoublePoint
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Singular knots

A singular knot is a smooth map of the circle to three-space that is not an embedding.  The
singular knots used in the theory of Vassiliev invariants have only the simplest singularities:
they are immersions whose self-intersections are transversal double points.

## Main definitions

* `Knot.IsSingularKnot f`: the map `f` of the circle to `ℝ³` is a singular knot.
* `Knot.HasOnlyDoublePoints f`: the map `f` is an immersion all of whose multiple points are
  double points.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The map `f` of the unit circle to Euclidean three-space is a singular knot: it is smooth and
it is not an embedding, that is, it is not both injective and with a differential that vanishes
nowhere.

See more: cdm-vassiliev-book p.72
Convention: the circle is Mathlib's `Circle`, the unit circle of the complex plane with its manifold structure; every smooth map that is not an embedding counts, for instance a constant map; the singular knots with the simplest singularities are those that moreover satisfy `Knot.HasOnlyDoublePoints`. -/
def IsSingularKnot (f : Circle → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
    ¬ (Function.Injective f ∧ ∀ z, mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z ≠ 0)

/-- The map `f` of the unit circle to Euclidean three-space has only the simplest singularities:
its differential vanishes nowhere, and every point of three-space with more than one preimage
under `f` is a double point of `f` (`Manifold.IsDoublePoint`), that is, a transversal
self-intersection.

See more: cdm-vassiliev-book p.72
Convention: a condition on an arbitrary map `f` of Mathlib's `Circle`, smooth or not; the source's singular knots with the simplest singularities are the maps with `Knot.IsSingularKnot f` and `Knot.HasOnlyDoublePoints f`; an embedding has the property too, with no double point. -/
def HasOnlyDoublePoints (f : Circle → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ z, mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z ≠ 0) ∧
    ∀ p, (∃ z w, z ≠ w ∧ f z = p ∧ f w = p) → Manifold.IsDoublePoint (𝓡 1) f p

end Knot
