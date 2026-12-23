/-
The Khovanov complex of an oriented link diagram with rational coefficients.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.PieceComplex

/-!
# The Khovanov complex with rational coefficients

Rasmussen's invariant of a knot is read off from Khovanov homology with coefficients in a field,
and his account builds the complex over `ℚ`: the rational vector space with one basis vector for
each labelling by `v₊` or `v₋` of the circles of each resolution of the diagram, with the
differential that sums the maps of the saddles along the edges of the cube of resolutions, each
with a sign.  It has a homological grading and a quantum grading, both normalised by the numbers
of positive and negative crossings, and the differential respects the quantum grading.  This file
builds the complex one quantum grading at a time.

## Main definitions

* `KhovanovB.rationalComplex D o q`: the subcomplex of quantum grading `q` of the Khovanov complex
  `CKh` of the diagram `D` with the orientation `o`, a cochain complex of rational vector spaces.
-/

namespace KhovanovB

open Diagram

/-- The Khovanov complex `CKh(L)` of the link diagram `D` with the orientation `o`, with rational
coefficients: `rationalComplex D o q` is its subcomplex of quantum grading `q`, a cochain complex
of rational vector spaces.  A labelling of the circles of the resolution at a vertex `v` of the
cube by `v₊` and `v₋` is a basis vector; its homological grading is `gr(v) = |v| - n₋` and its
quantum grading is `p + gr(v) + n₊ - n₋`, where `|v|` is the number of crossings with the
1-resolution, `p` is the number of circles labelled `v₊` minus the number labelled `v₋`, and `n₊`
and `n₋` are the numbers of positive and negative crossings.  The differential is the Khovanov
differential: the signed sum over the edges of the cube leaving `v` of the maps `m` and `Δ` of
the saddles.  The signs are one choice for which the two products around every square of the
cube are opposite, and every such choice gives an isomorphic complex.

See more: rasmussen-slice-genus p.2
See more: rasmussen-slice-genus p.3
See more: rasmussen-slice-genus p.4
Convention: a diagram is a code `Diagram.PD`, its crossings ordered by their labels; the edge that changes a crossing has the sign `-1` to the number of 1-resolved crossings before it, one admissible choice; the bigraded complex is given by its subcomplexes of each quantum grading `q`. -/
noncomputable def rationalComplex (D : PD) (o : D.Orientation) (q : ℤ) :
    CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  ModuleComplex.ofPieces (differential ℚ D)
    (fun i => bracketPiece ℚ D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (q + 2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card))
    (bracketPiece_condition ℚ D.isPlanar _ _).1 (bracketPiece_condition ℚ D.isPlanar _ _).2

end KhovanovB
