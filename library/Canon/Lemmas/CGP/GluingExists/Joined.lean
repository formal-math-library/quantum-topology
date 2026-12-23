/-
Graphs joined along the middle surface of a glued bordism.
-/
import Canon.CGP.CobordismGluing

/-!
# Joined graphs

What a glued cobordism needs of the graph drawn in a glued bordism: it has the points and figures
of the two graphs, and each of its ribbons is crossed by a meridian disc which is the image of a
meridian disc of one of them.

## Main definitions

* `CGP.GluingExists.SharesDisc`: a disc is the image of a meridian disc of another graph.
* `CGP.GluingExists.IsJoined`: a graph is joined from the graphs of two decorated cobordisms.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} [NeZero r]

/-- The disc `p + a u + b v` in the chart of the graph `G` is the image under `j` of a meridian
disc in the chart of the graph `P` about a ribbon of the colour of the ribbon `ρ` of `G`. -/
def SharesDisc {S S' T T' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
    {X : BordismB T.surface T'.surface} (P : CobordismGraph (S := S) (S' := S') W)
    (j : W.carrier → X.carrier) (G : CobordismGraph (S := T) (S' := T') X) (h : G.nhd.Nonempty)
    (ρ : Fin G.diagram.graph.ribbons) (p u v : ℝ × ℝ × ℝ) : Prop :=
  ∃ (h' : P.nhd.Nonempty) (ρ' : Fin P.diagram.graph.ribbons) (p' u' v' : ℝ × ℝ × ℝ),
    P.diagram.IsMeridianDisc ρ' p' u' v' ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p' + a • u' + b • v' ∈ P.nhd) ∧
    P.diagram.colouring.ribbon ρ' = G.diagram.colouring.ribbon ρ ∧
    ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      G.chart h (p + a • u + b • v) = j (P.chart h' (p' + a • u' + b • v'))

/-- The graph `G` in a gluing of the bordisms of `M` and `N` is joined from their graphs: its
points and, off the seam, its figure are those of the two graphs, and every ribbon has a meridian
disc shared with one of them. -/
structure IsJoined {R S T : DecoratedSurface r} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) {X : BordismB R.surface T.surface}
    (j₁ : M.toBordismB.carrier → X.carrier) (j₂ : N.toBordismB.carrier → X.carrier)
    (G : CobordismGraph (S := R) (S' := T) X) : Prop where
  /-- The points are those of the two graphs. -/
  support : G.support = j₁ '' M.graph.support ∪ j₂ '' N.graph.support
  /-- Off the seam the figure is the union of the two figures. -/
  points : {z ∈ G.figure.1 | z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)} =
    (M.graph.figure.map j₁).1 ∪ (N.graph.figure.map j₂).1
  /-- The coupons are those of the two graphs. -/
  squares : G.figure.2 = (M.graph.figure.map j₁).2 ∪ (N.graph.figure.map j₂).2
  /-- Every ribbon has a meridian disc shared with one of the graphs. -/
  meridian : ∀ ρ, ∃ (h : G.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ),
    G.diagram.IsMeridianDisc ρ p u v ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ G.nhd) ∧
    (SharesDisc M.graph j₁ G h ρ p u v ∨ SharesDisc N.graph j₂ G h ρ p u v)

end CGP.GluingExists
