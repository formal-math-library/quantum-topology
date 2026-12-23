/-
The Wheels formula for the framed Kontsevich integral of the unknot.
-/
import Canon.Kontsevich.Framed
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Wheeling
import Canon.Knot.Standard

/-!
# The Wheels formula

The framed Kontsevich integral of the unknot with framing zero, read as a series of closed Jacobi
diagrams, is the symmetrization of the wheels element `Ω`.
-/

open scoped Manifold

namespace Kontsevich

/-- **The Wheels formula.** Let `K` be a Morse knot in `ℝ³ = ℂ × ℝ` isotopic to the unknot, with
framing zero, and let `ν` be its final framed Kontsevich integral, read as a formal sum of closed
Jacobi diagrams on a circle by means of the map `λ` from chord diagrams to closed diagrams. Then
`ν = χ(Ω)` in the graded completion of the space of closed Jacobi diagrams over `ℂ`, where `Ω` is
the wheels element, the exponential for the disjoint union of the series of wheels
`∑ b_{2n} ω_{2n}` with the modified Bernoulli numbers as coefficients, in the graded completion
of the algebra of open Jacobi diagrams, and `χ` is the symmetrization map, applied term by term.

Catalogue: qt-thm-wheels-formula-kontsevich-integral-of-the-unknot
Convention: the ground field is `ℂ`, in which the Kontsevich integral takes its values (`Ω` has rational coefficients); the unknot is any knot in Morse position isotopic to the standard plane circle, the integral being that of Morse knots; framing zero is self-linking number zero.
First proved or stated (we believe): Thurston (2000), Wheeling: A Diagrammatic Analogue of the Duflo Isomorphism [thesis; joint work with Le]; Bar-Natan, Le, Thurston (2003), Two applications of elementary knot theory to Lie algebras and Vassiliev invariants [Theorem 3]. -/
theorem ofCompletedChordSpace_finalFramedIntegral_unknot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral K 0)
      = Jacobi.completedSymmetrization ℂ (Jacobi.wheelsElement ℂ) :=
  sorry

end Kontsevich
