/-
Shende's theorem on conormal tori: statement.
-/
import Canon.Knot.Standard
import Canon.KnotContact.LegendrianTorus
import Canon.Skein.AmbientIsotopyB

/-!
# The conormal torus determines the knot up to mirroring: statement

* `Knot.legendrianIsotopic_unitConormalTorus`: isotopic knots have Legendrian isotopic conormal
  tori, and knots with Legendrian isotopic conormal tori are isotopic or mirror images.
-/

open KnotContact
open scoped Manifold

namespace Knot

/-- **The unit conormal torus is a complete knot invariant up to mirroring (Shende).**  Let `K`
and `K'` be knots in `ℝ³`, taken without orientation.  If a smooth ambient isotopy carries `K`
onto `K'` then their unit conormal tori are Legendrian isotopic in the unit cotangent bundle
`U*ℝ³`; and if these tori are Legendrian isotopic then `K'` is ambient isotopic to `K` or to the
mirror image of `K`.

Catalogue: qt-thm-w-shende-s-theorem-the-unit-conormal-torus-determi

Convention: an unoriented knot is the image of a parametrized one; an ambient isotopy carries image onto image and has compact support, which gives the same relation between knots; the mirror image is by the reflection in the plane `x₂ = 0`.
First proved or stated (we believe): Shende (2016), The conormal torus is a complete knot invariant. -/
theorem legendrianIsotopic_unitConormalTorus
    (K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier →
        KnotContact.LegendrianIsotopic (unitConormal K) (unitConormal K')) ∧
      (KnotContact.LegendrianIsotopic (unitConormal K) (unitConormal K') →
        Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier ∨
          Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.mirror.carrier K'.carrier) :=
  sorry

end Knot
