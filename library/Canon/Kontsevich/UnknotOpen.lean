/-
The Kontsevich integral of the unknot as a series of open Jacobi diagrams.
-/
import Canon.Kontsevich.Framed
import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# The Kontsevich integral of the unknot among open diagrams

The final framed Kontsevich integral of the unknot with framing zero is a series of chord
diagrams on a circle. The symmetrization map `χ` carries the space `B` of open Jacobi diagrams
bijectively onto the space of diagrams on a circle, and it keeps the degree, so this series has
exactly one preimage among the series of open diagrams. The preimage is the object that the
Wheels formula computes: it is the wheels element.

## Main definitions

* `Kontsevich.unknotOpenIntegral`: the series `Z(O) = χ⁻¹ (I^fr(O))` of open Jacobi diagrams.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

/-- The Kontsevich integral of the unknot as a series of open Jacobi diagrams,
`Z(O) = χ⁻¹ (I^fr(O))`: the element of the graded completion of the space `B` of open Jacobi
diagrams over the complex numbers whose image under the symmetrization map `χ`, extended to the
graded completions, is the final framed Kontsevich integral `I^fr(O)` of the unknot `O` with
framing zero. The series `I^fr(O)` lies in the graded completion of the algebra of chord
diagrams on a circle modulo the four-term relations; it is read in the graded completion of the
space of closed Jacobi diagrams, the target of `χ`, through the map `λ` that regards a chord
diagram as a closed diagram without trivalent vertices. The map `χ` sends an open diagram to
the average of the closed diagrams obtained by placing its legs on the circle in all orders, and
is a bijection of the completions, so that exactly one series of open diagrams has the image
`I^fr(O)`.

See more: cdm-vassiliev-book p.337
Convention: the unknot is taken as the hump, a Morse knot isotopic to the plane circle; all such knots have the same final framed integral for the framing zero. Chord diagrams are read as closed Jacobi diagrams by `λ`, as in the source; `χ⁻¹` is the inverse of the bijection `χ` of the completions. -/
def unknotOpenIntegral :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  (LinearEquiv.ofBijective (Jacobi.completedSymmetrization ℂ)
      (Jacobi.completedSymmetrization_bijective ℂ)).symm
    (Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral hump 0))

end Kontsevich

end
