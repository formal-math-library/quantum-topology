/-
The Kontsevich integral of a zero-framed knot as a series of open Jacobi diagrams.
-/
import Canon.Kontsevich.FramedLink
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.LoopPart
import Canon.Jacobi.WheelingEquiv
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.RingTheory.GradedCompletionExp

/-!
# The Kontsevich integral among open diagrams

The symmetrization `χ` is a bijection from the completed space of open Jacobi diagrams onto the
completed space of diagrams on a circle, so the Kontsevich integral of a knot with framing zero
has a preimage among the series of open diagrams, whose logarithm for the disjoint union is split
by the loop degree.  There are two usual normalisations of the integral: the final framed
integral, whose value on the unknot is the wheels element, and its quotient by this value, which
is multiplicative under connected sum.  Since `χ` alone is no map of algebras, the second one is
regarded in the algebra of open diagrams with the disjoint union through the Wheeling isomorphism
`χ ∘ ∂_Ω`; its logarithm there is additive under connected sum and a series of
connected diagrams.

## Main definitions

* `Kontsevich.openIntegral K`: `χ⁻¹ I^fr(K)`.
* `Kontsevich.normalizedOpenIntegral K`: `χ⁻¹ (I^fr(K) / I^fr(O))`.
* `Kontsevich.openLogIntegral K`: `log_⊔ ∂_Ω⁻¹ χ⁻¹ (I^fr(K) / I^fr(O))`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

/-- The inverse of the symmetrization map on the completed spaces. -/
def symmetrizationInverse :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.circle)
      ≃ₗ[ℂ]
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  (LinearEquiv.ofBijective (Jacobi.completedSymmetrization ℂ)
    (Jacobi.completedSymmetrization_bijective ℂ)).symm

/-- The final framed Kontsevich integral of a knot `K` in `ℝ³ = ℂ × ℝ` with framing zero, as a
series of open Jacobi diagrams: the series `χ⁻¹ I^fr(K)`, the chord diagrams being read as closed
Jacobi diagrams.  For a Morse knot `I^fr(K)` is the final framed integral of the knot itself
(`SkeinStructure.openIntegral_eq`), and isotopic knots have the same series
(`Kontsevich.openIntegral_congr`), so for a knot in any position, where `I^fr(K)` is
`Kontsevich.framedLinkIntegral`, it is that of any Morse knot isotopic to it.  Its coefficients are
rational (`Kontsevich.existsUnique_rational_openIntegral`).  For the unknot it is the wheels element
`Ω`, Theorem 11.4.1 of the source (`SkeinStructure.LoopExpansion.component_openIntegral_of_unknot`).

See more: cdm-vassiliev-book p.342
See more: cdm-vassiliev-book p.337
See more: cdm-vassiliev-book p.343
Convention: the coefficients are complex and the framing is zero; the integral of a knot in any position is that of a Morse knot isotopic to it, as for the invariant of framed links. -/
def openIntegral (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  symmetrizationInverse (Jacobi.ofCompletedChordSpace ℂ (framedLinkIntegral ⟨K, 0⟩))

/-- The Kontsevich integral of a knot `K` with framing zero normalised to be `1` on the unknot,
with values in the completed space of open diagrams: the series `χ⁻¹ (I^fr(K) / I^fr(O))`, the
quotient being taken in the algebra of chord diagrams on a circle, that is, for the connected sum.
Its symmetrization on the line is the Kontsevich integral of the long knot, which is `1` for the
straight strand.  Its coefficients are
rational (`Kontsevich.existsUnique_rational_normalizedOpenIntegral`), and isotopic knots, in any
position, have the same integral (`Kontsevich.normalizedOpenIntegral_congr`).

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.4
See more: garoufalidis-rozansky-loop-expansion-kontsevich p.21
Convention: the setting is that of knots in the 3-sphere, drawn in `ℝ³`; the coefficients are complex and the framing is zero; the integral is the one with value `1` on the trivial long knot, a long knot being read as the knot that closes it; the unknot `O` is the hump; the integral of a knot in any position is that of a Morse knot isotopic to it. -/
def normalizedOpenIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  symmetrizationInverse (Jacobi.ofCompletedChordSpace ℂ
    (framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0)))

/-- The logarithm `log Z(K)` of the Kontsevich integral of a knot `K` with framing zero, `Z`
taking the value `1` on the unknot, so that this logarithm is additive under connected sum
(`Kontsevich.openLogIntegral_add_of_isConnectedSum`).  The algebra of open Jacobi diagrams under
disjoint union is identified with the algebra of diagrams on a circle, whose product is the
connected sum, by the Wheeling isomorphism `χ ∘ ∂_Ω`; under this identification `Z(K)` itself is the
series `∂_Ω⁻¹ χ⁻¹ Z(K)`, and its logarithm is the image of the logarithm taken among the diagrams on
a circle (`SkeinStructure.LoopExpansion.openLogIntegral_eq_wheelingEquiv_symm`).  Hence it is a
series of connected diagrams and is zero on the unknot.  The logarithm in the normalisation that
sends the unknot to the wheels element, in which the one-loop formula has a term `sinh`, is this one
plus the logarithm of that element.  The part with one loop is the Alexander term of Ohtsuki's
formula (24), and with that logarithm added it is the formula as printed:
`ShortProofs.LoopExpansion.component_loopPart_one_openLogIntegral`.

Convention: where sources differ `Z(O) = 1`, as additivity on page 6 of Garoufalidis–Rozansky needs; so Ohtsuki's (24), whose left side is this series plus the log of the wheels element, has here the Alexander term alone; `Z(K)` regarded in B⊔ by wheeling after χ⁻¹ as in his (21); framing zero; ℂ. 

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.6
See more: ohtsuki-problems-invariants p.65
See more: ohtsuki-problems-invariants p.66 -/
def openLogIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  GradedCompletion.log ((Jacobi.wheelingEquiv ℂ).symm (normalizedOpenIntegral K))

end Kontsevich

end
