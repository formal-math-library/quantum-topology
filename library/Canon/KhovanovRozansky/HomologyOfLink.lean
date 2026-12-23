/-
The link homology of Khovanov and Rozansky as a homology of oriented links.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.Diagram.Presents

/-!
# The Khovanov–Rozansky homology of an oriented link

`KhovanovRozansky.linkHomology` is the homology of an oriented link diagram.  Here the homology
is attached to an oriented link `L` in `ℝ³`: the space `Hₙ^{i,j}(L)` is the space `Hₙ^{i,j}(D)`
of a diagram `D` of `L`.

## Main definitions

* `KhovanovRozansky.DiagramOf`: an oriented diagram of a given link.
* `KhovanovRozansky.homologyOfLink`: the space `Hₙ^{i,j}(L)`, computed from a diagram of `L`.
-/

open scoped Manifold

namespace KhovanovRozansky

/-- An oriented diagram of the link `L` in `ℝ³`: a code, with a direction of its strands, that is
a diagram of `L` directed as `L` is. -/
structure DiagramOf {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) where
  /-- The code of the diagram. -/
  code : Diagram.PD
  /-- The direction of the strands of the code. -/
  orientation : code.Orientation
  /-- The directed code is a diagram of `L`. -/
  isDiagramOf : code.IsDiagramOf orientation L

/-- The Khovanov–Rozansky homology `Hₙ^{i,j}(L)` of an oriented link `L` in `ℝ³`, a rational
vector space, for integers `i` and `j`: the space `Hₙ^{i,j}(D)` of a diagram `D` of `L`, with `i`
the cohomological degree and `j` the degree of the internal grading.  The spaces for all `i` and
`j` are the bigraded summands of `Hₙ(L)`.  The diagram is the argument `d`.  By the invariance
theorem of the source two diagrams of `L` give isomorphic spaces, which is why the source
attaches the space to `L`; the definition does not use that theorem.

See more: khovanov-rozansky-matrix-factorizations-i p.101
See more: khovanov-rozansky-matrix-factorizations-i p.101
Convention: the diagram of `L` is an argument and no diagram is chosen; links are parametrized links in `ℝ³`, directed by their parametrization, with numbered components; `n = 0` is allowed, the source taking `n ≥ 1`; degrees, marks and crossing signs as in `KhovanovRozansky.linkHomology`. -/
noncomputable def homologyOfLink (n : ℕ) {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (d : DiagramOf L) (i j : ℤ) : ModuleCat ℚ :=
  linkHomology n d.code d.orientation i j

end KhovanovRozansky
