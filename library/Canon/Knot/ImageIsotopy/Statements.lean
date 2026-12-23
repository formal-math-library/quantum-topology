/-
Knots with ambient isotopic images.
-/
import Canon.Knot.Ambient
import Canon.Knot.Sphere

/-!
# A knot is determined by its image up to reversal

Knots are parametrized knots in Euclidean 3-space, and their images are regarded in the 3-sphere
through the inverse stereographic projection.
-/

open scoped Manifold

namespace Knot.Link

/-- If the images in the 3-sphere of two knots are ambient isotopic, then the second knot is
isotopic to the first or to the reverse of the first.

Catalogue: qt-thm-w-port-knot-isisotopic-or-reverse-of-areambientisotopic -/
theorem isotopic_or_reverse_of_ambientIsotopic
    (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : AmbientIsotopic K.toSphere.carrier K'.toSphere.carrier) :
    K.IsotopicB K' ∨ K.reverse.IsotopicB K' := sorry

end Knot.Link
