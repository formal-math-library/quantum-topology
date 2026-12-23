/-
Lee homology of a knot, the numbers `s_min` and `s_max`, and Rasmussen's invariant: statement.
-/
import Canon.Khovanov.Rasmussen
import Canon.Diagram.Presents
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.DirectSum.Module

/-!
# Lee homology of a knot and the evenness of Rasmussen's invariant

For an oriented diagram of a knot in the 3-sphere, Lee homology with rational coefficients is
two-dimensional, its two generators have gradings `s_min` and `s_max = s_min + 2` for the
filtration induced by the `q`-grading, both numbers are odd, and Rasmussen's invariant
`s = s_max - 1 = s_min + 1` is even; none of the three numbers depends on the diagram.
-/

open scoped Manifold DirectSum

namespace KhovanovB

/-- Let `K` be a knot in the 3-sphere and `(D, o)` any oriented diagram of `K`.  Lee homology
`Kh′(D)` with rational coefficients, the direct sum of its parts in the homological degrees,
is isomorphic to `ℚ ⊕ ℚ`.  The homology of Lee's complex is the direct sum of these parts, and
for the filtration that the `q`-grading of the complex induces on it, `Kh′(D)` has a basis of
two classes whose gradings are `s_min` and `s_max`, the least and the greatest grading of a
nonzero class: the first lies in the term `s_min` of the filtration and not in the term
`s_min + 1`, the second in the term `s_max` and not in the term `s_max + 1`.  These satisfy
`s_max = s_min + 2`, and both are odd.  Hence Rasmussen's invariant `s`, which is defined as
`s_max - 1`, is also `s_min + 1`, and it is even.  The numbers `s_min`, `s_max` and `s` take the
same values on every oriented diagram of `K`: they are invariants of the knot.

Catalogue: qt-thm-newst-114
Convention: the filtration of Lee homology is decreasing, and a class has filtration degree i when it lies in the term i and not in the term i + 1.
First proved or stated (we believe): Lee (2005), An endomorphism of the Khovanov invariant; Rasmussen (2010), Khovanov homology and the slice genus. -/
theorem leeHomology_knot_rasmussenS_even
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    Nonempty ((⨁ i, leeHomologyDegree D o i) ≃ₗ[ℚ] ℚ × ℚ) ∧
      DirectSum.IsInternal (leeHomologyDegree D o) ∧
      (∃ b : Module.Basis (Fin 2) ℚ (⨁ i, leeHomologyDegree D o i),
        (DirectSum.coeLinearMap (leeHomologyDegree D o) (b 0) ∈ leeFiltration D o (sMin D o) ∧
          DirectSum.coeLinearMap (leeHomologyDegree D o) (b 0) ∉
            leeFiltration D o (sMin D o + 1)) ∧
        (DirectSum.coeLinearMap (leeHomologyDegree D o) (b 1) ∈ leeFiltration D o (sMax D o) ∧
          DirectSum.coeLinearMap (leeHomologyDegree D o) (b 1) ∉
            leeFiltration D o (sMax D o + 1))) ∧
      sMax D o = sMin D o + 2 ∧ Odd (sMin D o) ∧ Odd (sMax D o) ∧
      rasmussenS D o = sMin D o + 1 ∧ Even (rasmussenS D o) ∧
      ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOfSphere o' K →
        sMin D' o' = sMin D o ∧ sMax D' o' = sMax D o ∧ rasmussenS D' o' = rasmussenS D o :=
  sorry

end KhovanovB
