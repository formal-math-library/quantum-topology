/-
Lee's theorem on the rank of Lee homology.
-/
import Canon.Khovanov.Lee
import Mathlib.Algebra.DirectSum.Module

open scoped DirectSum

namespace KhovanovB

/-- **Lee's theorem** (Rasmussen, Theorem 2.2; Lee, Theorem 5.1).  For an oriented diagram `D`
of a link with `n` components, Lee homology `Kh′(D)` with rational coefficients, the direct sum
of its parts in all homological degrees, is a vector space of dimension `2 ^ n` over `ℚ`.

Catalogue: qt-thm-lee-s-theorem-on-the-rank-of-kh-l
First proved or stated (we believe): Lee (2005), An endomorphism of the Khovanov invariant. -/
theorem finrank_leeHomology (D : Diagram.PD) (o : D.Orientation) :
    Module.finrank ℚ (⨁ i, leeHomologyDegree D o i) = 2 ^ D.numComponentsB := sorry

end KhovanovB
