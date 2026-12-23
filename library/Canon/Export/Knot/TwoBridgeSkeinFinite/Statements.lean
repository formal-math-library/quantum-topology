import Canon.Diagram.Presents
import Canon.Diagram.Rational
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.LocalizedSkein
import Canon.Skein.Module
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Skein modules of two-bridge knots over the meridian
-/

open scoped Manifold
open Metric

noncomputable section

namespace Export

/-- Let `K` be the knot drawn by the plat of an integer twist sequence `a` whose continued
fraction has a non-zero denominator.  In the skein module of the complement of `K` over any
commutative ring, at any unit, some endomorphism adjoins a meridian of `K` to every framed link,
and for each such endomorphism the module is finitely generated over the polynomials in it.

Catalogue: qt-thm-w-export-finite-aeval-meridian-twistword
Convention: the plat of a twist sequence is drawn as the denominator closure of its rational tangle with a leading zero, the continued fraction `b + 1/(⋯)` starting with that zero, computed as a pair of numerator and denominator from `1/0`; the ring lives in the lowest universe. -/
theorem finite_aeval_meridian_twoBridge
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (a : List ℤ)
    (ha : ((0 :: a).foldr (fun (b : ℤ) (v : ℤ × ℤ) => (b * v.1 + v.2, v.1)) (1, 0)).2 ≠ 0) (d : (Diagram.twoBridge a).Orientation)
    (hK : (Diagram.twoBridge a).IsDiagramOfSphere d K)
    (o : Manifold.Orientation (𝓡 3) K.complement)
    (ho : o.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (R : Type) [CommRing R] (A : Rˣ) :
    (∃ X : Module.End R (Skein.SkeinModule o R A), Skein.IsMeridianOperator K o A X) ∧
      ∀ X : Module.End R (Skein.SkeinModule o R A), Skein.IsMeridianOperator K o A X →
        Module.Finite (Polynomial R) (Module.AEval' X) := sorry

end Export
