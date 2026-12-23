import Canon.Knot.ImageIsotopy.Statements
import Canon.Lemmas.Knot.OrientedComplement.KnotType

/-!
# A knot is determined by its image up to reversal: the proof

After the change of parameter to period one, ambient isotopic images give a diffeomorphism of the
sphere that keeps orientation and carries one knot onto the other; it is realised by an ambient
isotopy of space and a change of parameter of either sign.
-/

open scoped Manifold

namespace Knot.Link

/-- Knots with ambient isotopic images are isotopic up to reversal.

Route: the diffeomorphism from a topological ambient isotopy of Seifert framed tubes and its
realisation by an ambient isotopy (`Port.Knot.isIsotopic_or_reverse_of_areAmbientIsotopic`), read
for knots of period `2π` (`Knot.Link.isotopicB_or_reverse_of_carrier_toSphere`). -/
theorem isotopic_or_reverse_of_ambientIsotopic_proved
    (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : AmbientIsotopic K.toSphere.carrier K'.toSphere.carrier) :
    K.IsotopicB K' ∨ K.reverse.IsotopicB K' :=
  isotopicB_or_reverse_of_carrier_toSphere h

end Knot.Link
