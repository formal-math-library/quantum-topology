/-
Skein triples of oriented links.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Skein

/-!
# Skein triples of oriented links

The skein relations of the Conway, Jones and HOMFLY-PT polynomials compare the values of a link
invariant on three oriented links that are the same outside a ball, in which they show a positive
crossing, a negative crossing and the smoothing that respects the orientation.  This file says
when three oriented links of the 3-sphere form such a triple, through their diagrams.

## Main definitions

* `Diagram.IsLinkSkeinTriple L₊ L₋ L₀`: the oriented links `L₊`, `L₋`, `L₀` of the 3-sphere have
  oriented diagrams that form a skein triple of diagrams.
-/

open scoped Manifold

namespace Diagram

/-- Three oriented links `L₊`, `L₋`, `L₀` of the 3-sphere form a skein triple: they have oriented
diagrams `D₊`, `D₋`, `D₀` that are the same outside one crossing, which is positive in `D₊`, is
changed to a negative crossing in `D₋`, and is replaced in `D₀` by the smoothing that respects the
orientation.

The links `L₊` and `L₋` have the same number `n` of components, and `L₀` has `m` components, one
more or one less.  Each of the three links enters only through its class as an oriented link: a
link equivalent to one of the three may be put in its place.

See more: ohtsuki-problems-invariants p.18
See more: przytycki-skein-modules-handbook p.11
See more: cdm-vassiliev-book p.45
Convention: the links lie in the 3-sphere and are compared through their diagrams: links that are the same outside a ball and differ inside it as in the figure of the source have such diagrams, and links with such diagrams are equivalent to three links of that kind. -/
def IsLinkSkeinTriple {n m : ℕ}
    (Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ P M Z : Σ D : PD, D.Orientation,
    PD.IsSkeinTriple P M Z ∧ P.1.IsDiagramOfSphere P.2 Lp ∧ M.1.IsDiagramOfSphere M.2 Lm ∧
      Z.1.IsDiagramOfSphere Z.2 L0

end Diagram
