/-
The naive rules which remove crossings from a diagram on a surface.
-/
import Canon.Diagram.MarkedMoves
import Canon.Diagram.SurfaceMoves.LinkIsotopy

/-!
# Naive removal of crossings: kinks of one sign, and bigons

The first and the second Reidemeister move, read in the direction in which the number of
vertices goes down, give two rewriting rules for link diagrams on a surface `F`: `r₁` removes a
kink, and is allowed only for kinks whose vertex has one prescribed sign; `r₂` removes a bigon
of two strands of which one passes over the other at both vertices.

This file states one step of this rewriting system for the marked diagrams of
`Canon.Diagram.Marked`.  Diagrams count up to isotopy of the surface, so an isotopy may come
before and after the rule.  At a vertex the marked corner and the opposite corner make the same
branch the upper one, so the isotopies are those of `ComplementaryLemmas.LinkIsotopicVia`, which may
exchange the two.

## Main definitions

* `Diagram.MarkedDiagram.IsNaiveReduction`: a marked diagram reduces to another one by one
  application of `r₁`, for a given sign, or of `r₂`.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The marked diagram `D` on the surface `F` **reduces to** the marked diagram `D'` by one
application of a naive crossing-removal rule: `r₁`, which removes a kink whose vertex has the
sign `σ`, or `r₂`, which removes a bigon.

Diagrams count up to isotopy of `F`: there are marked diagrams `X` and `Y` such that `D` is
isotopic to `X`, `Y` is isotopic to `D'`, and `Y` arises from `X` inside a closed disc of the
surface, the preimage of the closed unit disc under a smooth chart.  Outside the arcs that the
disc contains, `X` and `Y` have the same curves and the same marked corners, and the disc
contains the same arcs of the parameter circles for both.  What it contains is

* for `r₁`: one arc, which in `X` passes twice through exactly one point, a vertex of `X` of
  sign `σ`, and which in `Y` has no double point;
* for `r₂`: two arcs without double points, which in `X` meet in exactly two points, the marked
  corners making the same arc the upper one at both, and which in `Y` are disjoint.

So `X` has one vertex more than `Y` for `r₁` and two more for `r₂`, and the relation leads from
the diagram with more vertices to the diagram with fewer.  The sign of the vertex of a kink is
the one that it contributes to the Tait number (`selfSign`): `1` if the marked corner is bounded
by two half-branches leaving the vertex or by two arriving at it, and `-1` otherwise.

See more: sikora-westbury-confluence p.29
Convention: diagrams are `Diagram.MarkedDiagram`s: numbered smooth closed curves (the source's: unnumbered graphs), a marked corner at each vertex giving the upper branch; `σ` is the sign prescribed for `r₁`, read as in the Tait number; the disc is a coordinate disc, not asked to meet the curves transversally. -/
def IsNaiveReduction (σ : ℤˣ) (D D' : MarkedDiagram J F n) : Prop :=
  ∃ (X Y : MarkedDiagram J F n) (e₁ e₂ : Fin n ≃ Fin n),
    ComplementaryLemmas.LinkIsotopicVia D e₁ X ∧ ComplementaryLemmas.LinkIsotopicVia Y e₂ D' ∧
      ((∃ c i a b s t,
          (IsDiscChart J c ∧
            (∀ j u, ¬ PlaneDiagram.InArc i a b j u →
              X j u = Y j u ∧ (X.IsAhead j u ↔ Y.IsAhead j u)) ∧
            (∀ j u, Y j u ∈ disc c ↔ PlaneDiagram.OnArc i a b j u) ∧
            (∀ j u, X j u ∈ disc c ↔ PlaneDiagram.OnArc i a b j u) ∧
            Y.arcSelfMeet i a b = ∅ ∧ X.arcSelfMeet i a b = {(s, t), (t, s)}) ∧
          X.selfSign i (X i s) = σ) ∨
        ∃ c i j a b a' b' p q,
          IsDiscChart J c ∧
            (∀ k u, ¬ PlaneDiagram.InArc i a b k u → ¬ PlaneDiagram.InArc j a' b' k u →
              X k u = Y k u ∧ (X.IsAhead k u ↔ Y.IsAhead k u)) ∧
            (∀ k u, Y k u ∈ disc c ↔
              PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) ∧
            (∀ k u, X k u ∈ disc c ↔
              PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) ∧
            Y.arcSelfMeet i a b = ∅ ∧ Y.arcSelfMeet j a' b' = ∅ ∧
            Y.arcMeet i a b j a' b' = ∅ ∧
            X.arcSelfMeet i a b = ∅ ∧ X.arcSelfMeet j a' b' = ∅ ∧
            X.arcMeet i a b j a' b' = {p, q} ∧ p ≠ q ∧
            X.OverIn c i p.1 j p.2 ∧ X.OverIn c i q.1 j q.2)

end MarkedDiagram

end Diagram
