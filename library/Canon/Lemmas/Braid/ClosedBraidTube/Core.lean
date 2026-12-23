/-
An explicit tube around a closed braid, with its meridian discs in the half-planes of the axis.
-/
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The orientation of tubes under stereographic projection

* `Knot.Tube.preservesOrientation_toSphere`: a tube of a link of `ℝ³` each of whose parametrizations
  preserves orientation at one point gives, under the inverse stereographic projection, a tube of
  the link in the 3-sphere that preserves orientation.
-/

open scoped Manifold ContDiff
open Module

namespace Knot

namespace Tube

/-- A tube of a link of `ℝ³` each of whose parametrizations preserves orientation at one point
gives, under the inverse stereographic projection, a tube of the link in the 3-sphere that
preserves orientation. -/
theorem preservesOrientation_toSphere {n : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Tube k)
    (h : ∀ i, ∃ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3)
        (T i) x) :
    T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (preservesOrientation_iff_forall_exists _ _).2 fun i => ?_
  obtain ⟨x, hx⟩ := h i
  exact ⟨x, Manifold.Orientation.PreservesAt.comp (g := stereoInv) (f := T i)
    (preserves_stereoInv _) hx ((contMDiff_stereoInv _).mdifferentiableAt (by simp))
    (((T.contMDiff_self i) x).mdifferentiableAt (by simp))⟩

end Tube

end Knot
