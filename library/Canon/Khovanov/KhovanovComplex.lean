/-
The Khovanov cochain complex of an oriented link diagram.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.PieceComplex

/-!
# The Khovanov complex of an oriented link diagram

The complex of a link diagram that is built from its cube of smoothings does not use an
orientation, and its homology is not an invariant of the link.  For an oriented diagram the
complex is shifted in both gradings by numbers that depend on the signs of the crossings, and the
homology of the shifted complex is Khovanov's invariant.  This file builds the shifted complex.

## Main definitions

* `KhovanovB.khovanovComplex D o j`: the part of quantum degree `j` of the Khovanov complex of
  the diagram `D` with the orientation `o`, a cochain complex of abelian groups.
-/

namespace KhovanovB

open Diagram

/-- The Khovanov complex `C(D)` of the link diagram `D` with the orientation `o`, with integer
coefficients: `khovanovComplex D o j` is its part of quantum degree `j`, a cochain complex of
abelian groups whose group in cohomological degree `i` is `C^{i,j}(D)`.  Let `C̄(D)` be the
complex of the cube of smoothings of `D`, which ignores the orientation: `C̄^{r,s}(D)` is the
group of the chains of height `r` and degree `s`, and its coboundary map `d` is the Khovanov
differential.  Let `x` be the number of the negative crossings of the oriented diagram and `y`
the number of its positive crossings.  Then `C(D) = C̄(D)[x]{2x - y}`: the group `C^{i,j}(D)` is
`C̄^{i + x, j + 2x - y}(D)`, and the coboundary map is the same map `d`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.10
See more: lipshitz-sarkar-steenrod-square p.4
See more: lawson-lipshitz-sarkar-burnside p.8
Convention: a diagram is a code `Diagram.PD` and the signs of its crossings are `Diagram.PD.sign`; the bigraded complex is given by its parts of each quantum degree `j`. -/
noncomputable def khovanovComplex (D : PD) (o : D.Orientation) (j : ℤ) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ModuleComplex.ofPieces (differential ℤ D)
    (fun i => bracketPiece ℤ D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card))
    (bracketPiece_condition ℤ D.isPlanar _ _).1 (bracketPiece_condition ℤ D.isPlanar _ _).2

end KhovanovB
