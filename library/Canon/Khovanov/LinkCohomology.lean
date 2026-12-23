/-
The Khovanov cohomology groups of an oriented link in `ℝ³`.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Lemmas.Diagram.ExistsCode

/-!
# Khovanov cohomology of a link

Khovanov's invariant is computed from a diagram, and `KhovanovB.homology` is the group that an
oriented diagram gives in one bidegree.  Here the invariant becomes a function of the link: for
an oriented link `K` in `ℝ³` and integers `i` and `j`, `K.khovanovCohomology i j` is the group
`Kh^{i,j}(K)`, where `i` is the cohomological degree and `j` the quantum degree, and the family
of all these groups is `Kh(K)`.

The tests prove that the group is the one that any diagram of `K` gives, that isotopic links
have isomorphic groups, and they compute `Kh` for the empty link, the unknot and the Hopf link.

## Main definitions

* `Knot.Link.khovanovCohomology`: the group `Kh^{i,j}(K)` of a parametrized link in `ℝ³`, with
  integer coefficients.
-/

namespace Knot

namespace Link

open scoped Manifold

noncomputable section

/-- The Khovanov cohomology group `Kh^{i,j}(K)` of an oriented link `K` in `ℝ³`: the part of
Khovanov's invariant of `K`, taken with integer coefficients, in cohomological degree `i` and
quantum degree `j`.  It is the group `KhovanovB.homology ℤ D o i j` of an oriented diagram
`(D, o)` of `K`, with the bigrading of Khovanov's paper: for a diagram with `n₊` positive and
`n₋` negative crossings, the generators over a smoothing with the 1-smoothing at `r` crossings
have cohomological degree `r - n₋`, and their quantum degree is the number of circles labelled
`v₊` minus the number of circles labelled `v₋` plus `r + n₊ - 2n₋`.  Every link has an oriented
diagram (`Diagram.PD.exists_isDiagramOf_link`), and the one used here is a diagram that this
theorem provides; any other diagram of `K` gives an isomorphic group.  The groups for all `i` and
`j` together are `Kh(K)`.

See more: kronheimer-mrowka-unknot-detector p.5
See more: bar-natan-khovanov-2002 p.3
Convention: bidegrees are those of Khovanov's paper `A categorification of the Jones polynomial`, which is [Kh1] in Bar-Natan's bibliography; footnote 1 on p.3 of Bar-Natan's paper states that its conventions follow [Kh1], and `KhovanovB.homology` uses them: a positive diagram has its groups in degrees i ≥ 0; links are parametrized links in ℝ³ with n ≥ 0 numbered components; the group is that of one diagram of K. -/
def khovanovCohomology {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : ℤ) : Type :=
  KhovanovB.homology ℤ (Diagram.PD.exists_isDiagramOf_link K).choose
    (Diagram.PD.exists_isDiagramOf_link K).choose_spec.choose i j
deriving AddCommGroup

end

end Link

end Knot
