/-
The element `ν = Z(U)⁻¹` of the completed algebra of chord diagrams with support a circle, after
Le–Murakami–Ohtsuki, On a universal perturbative invariant of 3-manifolds, §1.3.

Main declaration: `Kontsevich.nu`.
-/
import Canon.Kontsevich.Framed
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Algebra
import Canon.Jacobi.SupportSpace
import Canon.Jacobi.SupportConnSum
import Canon.Lemmas.Kontsevich.NuInverse

noncomputable section

namespace Kontsevich

open Jacobi

/-- The series `Z(U)` among the chord diagrams with support a circle: the term of each degree of
the framed Kontsevich integral of `Kontsevich.hump` with framing number zero, a closed Jacobi
diagram, read by the linear map that sends the class of a closed diagram to the class of the
same diagram with support a circle. -/
def nu.integral (d : ℕ) : SupportSpace ℂ (fun _ : Unit => true) :=
  (Submodule.span ℂ (TangleSpace.relators ℂ (fun _ : Unit => SiteKind.circle))).liftQ
    (Finsupp.lift (SupportSpace ℂ (fun _ : Unit => true)) ℂ (TangleDiagram Unit)
      (fun D => SupportSpace.of ℂ (fun _ : Unit => true) D.toSupport))
    (SupportSpace.span_relators_le_ker_lift_toSupport ℂ)
    (GradedCompletion.component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle)) d
      (ofCompletedChordSpace ℂ (framedIntegral hump 0)))

/-- The product of two series of chord diagrams with support a circle for the connected sum: its
term of degree `n` is the sum, over `i + j = n`, of the connected sums of the term of degree `i`
of the first with the term of degree `j` of the second. The support of a connected sum of two
circles is one circle, next to the empty family of the other components of the first support. -/
def nu.product (x y : ℕ → SupportSpace ℂ (fun _ : Unit => true)) (n : ℕ) :
    SupportSpace ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true)) :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    SupportSpace.connSumAlong ℂ (fun _ : Unit => true) () () (x p.1) (y p.2)

/-- Among the series of chord diagrams with support a circle, `Z(U)` has an inverse for the
connected sum. -/
theorem nu.exists_inverse :
    ∃ x : SupportSpace.Completed ℂ (fun _ : Unit => true), ∀ n, nu.product nu.integral x.1 n =
      if n = 0 then
        SupportSpace.of ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true))
          (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ Unit))
      else 0 :=
  exists_connSum_inverse_framedIntegral hump 0

/-- The element `ν = Z(U)⁻¹` of the completed algebra `Â(S¹)` of chord diagrams with support an
oriented circle over `ℂ`, in the sense of Le, Murakami and Ohtsuki: dashed uni-trivalent graphs
with their univalent vertices on the circle, components without univalent vertices being
allowed, modulo the relations AS, IHX and STU, graded by half the number of vertices and
multiplied by the connected sum `Jacobi.SupportSpace.connSumAlong`. It is the series whose
connected sum with `Z(U)` is the unit, the diagram with empty dashed graph; it is the only one.

Here `U` is the unknot drawn as a hump, a plane curve without crossings with two maxima and two
minima, and `Z(U)` is the integral of the curve itself, which depends on the curve and not only
on its isotopy class: the framed Kontsevich integral of `Kontsevich.hump` with framing number
zero, read term by term as chord diagrams with support a circle.

See more: le-murakami-ohtsuki p.9
See more: le-murakami-ohtsuki p.4
See more: le-murakami-ohtsuki p.5
Convention: `Â(S¹)` is `Jacobi.SupportSpace.Completed` of one circle, a series being the sequence of its terms; a product of series is taken degree by degree with `Jacobi.SupportSpace.connSumAlong`; `U` is `Kontsevich.hump`, and `Z(U)` is `Kontsevich.framedIntegral` of it with framing zero.
-/
def nu : SupportSpace.Completed ℂ (fun _ : Unit => true) :=
  nu.exists_inverse.choose

end Kontsevich
