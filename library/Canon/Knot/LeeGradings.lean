/-
The numbers `s_min` and `s_max` of a knot of the three-sphere.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Diagram.ExistsCode

/-!
# The numbers `s_min` and `s_max` of a knot

Lee's complex of an oriented diagram of a knot is filtered by the `q`-grading of Khovanov's
complex.  The filtration induced on Lee homology, with rational coefficients, gives every
nonzero class a grading: the class has the grading `i` when it lies in the `i`-th term of the
filtration and not in the next one.  The least and the greatest of these gradings are the
numbers `s_min` and `s_max` of the diagram.  Every knot of the three-sphere has an oriented
diagram, and the two numbers are the same for all of them, so they are attached to the knot.

## Main definition

* `Knot.sMinMax K`: the pair `(s_min(K), s_max(K))` of the knot `K`.
-/

open scoped Manifold

namespace Knot

/-- The numbers `s_min(K)` and `s_max(K)` of a knot `K` of the three-sphere, as the pair
`(s_min(K), s_max(K))`: the least and the greatest grading of a nonzero class of the Lee
homology of an oriented diagram of `K`, with rational coefficients.  A class `x` has the grading
`i` when it lies in the `i`-th term of the filtration of Lee homology induced by the
`q`-grading of Lee's complex and not in the `(i + 1)`-st term.

See more: rasmussen-slice-genus p.6
See more: rasmussen-slice-genus p.6
Convention: an oriented diagram code of the knot is chosen (every knot has one; all give the same pair); the filtration decreases: term `i` is spanned by classes of cycles of `q`-grading at least `i`; the gradings of a knot diagram form a non-empty bounded set, so `sInf`, `sSup` are its minimum and maximum. -/
noncomputable def sMinMax
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℤ × ℤ :=
  have h : ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K :=
    Diagram.PD.exists_isDiagramOfSphere_link K
  (sInf {i | ∃ x : KhovanovB.LeeHomology h.choose, x ≠ 0 ∧
      x ∈ KhovanovB.leeFiltration h.choose h.choose_spec.choose i ∧
      x ∉ KhovanovB.leeFiltration h.choose h.choose_spec.choose (i + 1)},
    sSup {j | ∃ y : KhovanovB.LeeHomology h.choose, y ≠ 0 ∧
      y ∈ KhovanovB.leeFiltration h.choose h.choose_spec.choose j ∧
      y ∉ KhovanovB.leeFiltration h.choose h.choose_spec.choose (j + 1)})

end Knot
