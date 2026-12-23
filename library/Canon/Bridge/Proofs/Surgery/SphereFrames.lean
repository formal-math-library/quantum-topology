import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Positive frames of the three-sphere

A map of the sphere that preserves orientation in the sense of `Manifold.Orientation.PreservesAt`
carries the standard frames of `ℝ³`, seen in the sphere by the inverse stereographic projection,
to positive frames.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold.Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] (o : Orientation (𝓡 3) M)

/-- Preservation of the orientation of the 3-sphere is preservation of the sphere orientation of
positive frames. -/
theorem sphereOrientation_preservesAt_iff_other
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrientation 3).PreservesAt o ψ q ↔
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o.toOther ψ q := by
  rw [← toOther_sphereOrientation]
  exact (sphereOrientation 3).preservesAt_iff_other o ψ q

/-- A map of the 3-sphere that preserves orientation at a point of space seen in the sphere
carries the standard frame there to a positive frame. -/
theorem isPositiveFrame_of_preservesAt_stereoInv
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (Knot.stereoInv x))
    (h : (sphereOrientation 3).PreservesAt o ψ (Knot.stereoInv x)) :
    Canon.IsPositiveFrame (o.toOther.orient (ψ (Canon.toSphereThree x)))
      fun i => Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ Canon.toSphereThree) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
  rw [← Knot.toSphereThree_eq_stereoInv] at hψ h
  exact Canon.isPositiveFrame_differential_single
    (((o.sphereOrientation_preservesAt_iff_other ψ _).1 h).comp
      (Canon.preservesOrientationAt_toSphereThree x) hψ
      (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp)))

end Manifold.Orientation
