import Canon.Export.Skein.MeridianBand
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.Module
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Adding a meridian

The statement that adjoining a meridian of a knot is a linear operation on skein classes.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/-- Let `K` be a knot in the 3-sphere, the complement carrying the orientation induced from the
sphere.  Some endomorphism `X` of its skein module sends the class of a framed link `L` to that
of every framed link `U` obtained from `L` by adjoining a meridian of `K`, framed by the boundary
torus of a tube of `K` that `L` misses.

Catalogue: qt-thm-w-export-exists-meridianaction
Convention: the complement of the knot stands for the exterior, the framed links being the same, and the adjoined meridian is framed by the boundary torus, as the source leaves its framing unsaid and another framing multiplies the class by a power of -A^3. -/
theorem exists_meridianAction (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) K.complement)
    (ho : o.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ X : Skein.SkeinModule o R A →ₗ[R] Skein.SkeinModule o R A,
      ∀ (T : Knot.Tube K) (L U : Skein.FramedLink (𝓡 3) K.complement),
        IsMeridianAdjoined T 0 L U →
        X (Skein.SkeinModule.mk o R A L) = Skein.SkeinModule.mk o R A U :=
  sorry

end Export
