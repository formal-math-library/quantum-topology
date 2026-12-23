import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.Tangle.LinkCode
import Canon.MatrixFactorization.CohomologyFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The link homology of Khovanov and Rozansky

For a link diagram the polynomial ring in the end points is `ℚ`, the complex `C(D)` of
factorizations is a complex of 2-periodic complexes of graded rational vector spaces, and the
cohomology of the factorizations turns it into a complex of graded rational vector spaces.  The
cohomology groups of this complex are the groups `Hₙ^{i,j}(D)`.

## Main definitions

* `KhovanovRozansky.linkHomology`: the rational vector space `Hₙ^{i,j}(D)` of an oriented link
  diagram `D`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- The orientation of the tangle diagram without end points given by an oriented link diagram. -/
def linkOrientation (D : Diagram.PD) (o : D.Orientation) :
    (TangleB.PD.ofLinkCode D).Orientation where
  out := Sum.elim o.out fun _ => false
  out_edge := by
    rintro (d | p)
    · exact o.out_edge d
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
  out_opp := fun x => o.out_opp x
  loopDir := o.loopDir

/-- The complex of rational vector spaces obtained from the complex `C(D)` of an oriented link
diagram `D`, marked once on every arc between two crossings and nowhere else, by taking the
cohomology of each of its factorizations in the parity `ε` and the degree `j`.  A component of `D`
without crossings carries no mark, and `KhovanovRozansky.complex` gives it the factor `A⟨1⟩` of a
circle without marks. -/
noncomputable def linkComplex (n : ℕ) (D : Diagram.PD) (o : D.Orientation) (ε : ZMod 2) (j : ℤ) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  ((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (complex n (TangleB.PD.ofLinkCode D) (linkOrientation D o)
      (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))

/-- The Khovanov–Rozansky homology `Hₙ^{i,j}(D)` of an oriented link diagram `D`, a rational
vector space: the cohomology in cohomological degree `i` of the complex `C(D)`, reduced to a
complex of graded rational vector spaces by taking the cohomology of its factorizations, in the
degree `j` of the internal grading.  The cohomology of a factorization is the sum of its
cohomology spaces in the two parities.

The diagram is marked once on every arc between two crossings.  A component without crossings
carries no mark: it is one of the circles without crossings and without marks to which the
complex `C(D)` gives the factor `A⟨1⟩`, so that the diagram of the unknot without crossings has
the homology `A⟨1⟩`.  By Proposition 35 of the source another choice of marks gives isomorphic
spaces.  The source takes `n` positive; for `n = 0` the same formulas are used, and then the
homology of the unknot is zero.

See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.11
Convention: one mark on each arc between two crossings, none on a circle without crossings, which gets the factor `A⟨1⟩` of `KhovanovRozansky.complex`; both parities of the cohomology are summed, the source finding it in one; crossing signs as in `complex`; `n = 0`, outside the source, by the same formulas. -/
noncomputable def linkHomology (n : ℕ) (D : Diagram.PD) (o : D.Orientation) (i j : ℤ) :
    ModuleCat ℚ :=
  ModuleCat.of ℚ (((linkComplex n D o 0 j).homology i) × ((linkComplex n D o 1 j).homology i))

end KhovanovRozansky
