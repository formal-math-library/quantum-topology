/-
The parts of a series of Jacobi diagrams modulo the one-term relation.
-/
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.FramingIndependence

/-!
# Jacobi diagrams modulo the one-term relation

For invariants of unframed knots the part of degree `n` of a series of Jacobi diagrams on the
circle is read in the quotient `Ā_n` of `A_n` by the one-term relation, in which a chord diagram
with an isolated chord is zero.

## Main definitions

* `Jacobi.oneTermPart`: the image in `Ā_n` of the part of degree `n` of a series.
* `Jacobi.oneTermChordClass`: the image in `Ā_n` of a chord diagram with `n` chords.
-/

noncomputable section

namespace Jacobi

variable (k : Type*) [CommRing k]

/-- The map that takes a series of Jacobi diagrams on the circle to the image of its part of
degree `n` in the quotient `Ā_n` of `A_n` by the one-term relation. It vanishes exactly when the
part of degree `n` is a combination of diagrams with an isolated chord
(`Jacobi.oneTermPart_eq_zero_iff`).

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.59
Convention: the series are those of p.59, whose coefficients are real: the elements of the completed algebra of closed diagrams under connected sum, formed where 2 is invertible, the hypothesis on `k`. The quotient, that of p.26, is `Jacobi.ClosedSpace.FIQuotient`, over any commutative ring. -/
def oneTermPart [Invertible (2 : k)] (n : ℕ) :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      ClosedSpace.FIQuotient k n :=
  (ClosedSpace.FIQuotient.mk k n).comp
    (LinearMap.codRestrict _ (GradedCompletion.component _ n) fun x => x.2 n)

/-- The class in `Ā_n` of a chord diagram with `n` chords, read as a Jacobi diagram on the circle
without trivalent vertices. By `Jacobi.exists_linearEquiv_oneTermChordClass` these classes have no
linear relations but the four-term and the one-term relations of chord diagrams, and by
`Jacobi.exists_linearEquiv_unframedWeightSystem` the functionals on `Ā_n` are the unframed weight
systems of order `n`.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.59
Convention: `Ā_n` is the quotient of the part of degree `n` of `A(S¹; k)` by the one-term relation, as in `Jacobi.oneTermPart`. -/
def oneTermChordClass (n : ℕ) (D : {D : ChordDiagram.OnCircles 1 // D.order = n}) :
    ClosedSpace.FIQuotient k n :=
  ClosedSpace.FIQuotient.mk k n
    ⟨ofChordSpace k (ChordDiagram.Space.of k D.1),
      ofChordSpace_mem_degreePart k n _ (by
        have h := ChordDiagram.Space.of_mem_degree k D.1
        rwa [D.2] at h)⟩

end Jacobi
