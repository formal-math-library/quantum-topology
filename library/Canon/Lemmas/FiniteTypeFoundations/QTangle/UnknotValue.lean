/-
The series of the unknot in the calculus of q-tangles and the Kontsevich integral.
-/
import Canon.Kontsevich.Unknot
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedChords
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.Kontsevich.Combinatorial.NuReduced
import Canon.Lemmas.Kontsevich.FinalKnotInvariant

/-!
# The series of the unknot is a Kontsevich integral

The normalisation of the integral of q-tangles uses a series `ν` on one strand, which is made from
an associator.  Over the complex numbers it closes up to the Kontsevich integral of the unknot,
whatever the associator.

## Main results

* `FiniteTypeFoundations.toReduced_circleChords_nu`: the series `Kontsevich.unknotIntegral`.
* `FiniteTypeFoundations.toReduced_circleChords_nu_eq_finalIntegral`: the integral of any knot
  isotopic to the unknot.
-/

open ChordDiagram StrandChord
open scoped Manifold

namespace FiniteTypeFoundations

variable {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ)

include hΦ

/-- **The series `ν` is the Kontsevich integral of the unknot**, for every associator over `ℂ`,
once it is closed up and the framing is forgotten. -/
theorem toReduced_circleChords_nu :
    Space.Completed.toReduced ℂ 1 (circleChords ℂ (nu Φ)) = Kontsevich.unknotIntegral := by
  have h0 := hΦ.component_zero
  rw [circleChords_nu Φ h0, Space.Completed.toReduced_ringInverse
      (Space.Completed.isUnit_of_apply_zero _
        (Kontsevich.ParenthesizedDiagram.humpValue_apply_zero h0)),
    Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq_integral_hump hΦ,
    Kontsevich.unknotIntegral]

/-- The series `ν` of an associator over `ℂ` closes up to the final Kontsevich integral of every
knot isotopic to the unknot. -/
theorem toReduced_circleChords_nu_eq_finalIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Knot.unknot.IsotopicB K) :
    Space.Completed.toReduced ℂ 1 (circleChords ℂ (nu Φ)) = Kontsevich.finalIntegral K := by
  rw [toReduced_circleChords_nu hΦ, Kontsevich.unknotIntegral,
    Kontsevich.finalIntegral_eq_of_isotopicB
      (hK.symm.trans Kontsevich.Invariance.unknot_isotopic_hump),
    Kontsevich.Invariance.finalIntegral_knot Kontsevich.Invariance.isMorse_hump,
    Kontsevich.Invariance.numCritical_hump, pow_two, ← mul_assoc,
    Ring.mul_inverse_cancel _ (Kontsevich.isUnit_integral Kontsevich.hump), one_mul]

end FiniteTypeFoundations
