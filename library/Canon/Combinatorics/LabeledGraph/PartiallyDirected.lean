import Canon.Combinatorics.LabeledGraph.Basic

universe v

/-- A partially directed (mixed) graph with no external vertices: a labeled graph with
labels `Λ = {±1, 0}` (`SignType`), `ν(x) = -x` and `V_ext = ∅`. An edge `{e, τ e}` with
`λ(e) = 0` is undirected.
The source (§3.1, p. 7) writes a partially directed graph as a tuple of eight entries, while the
labeled graph on the same page is a tuple of seven entries. The source does not explain the fifth
entry `∅`. Reading it as `V_ext = ∅` (the field `ext_eq_empty`) is this library's own reading,
not the source's. The abbreviation `PartiallyDirectedGraph` leaves `ext` free and is wider.
See more: Sikora–Westbury, Confluence theory for graphs, §3.1 (unnumbered, prose).
Catalogue: qt-def-partially-directed-graph-mixed-graph. -/
structure PartiallyDirectedGraphData extends AbstractLabeledGraph.{0, v} SignType Neg.neg where
  /-- There are no external vertices: `V_ext = ∅`. -/
  ext_eq_empty : ext = ∅

/-- The direction of the edge `{e, τ e}` of a partially directed graph with no external
vertices: `none` if it is undirected (`λ(e) = 0`), `e` if `λ(e) = 1`, and `τ(e)` if `λ(e) = -1`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.1 (unnumbered, prose).
Catalogue: qt-def-partially-directed-graph-mixed-graph. -/
def PartiallyDirectedGraphData.direction (Γ : PartiallyDirectedGraphData.{v}) (e : Γ.E) :
    Option Γ.E :=
  match Γ.label e with
  | .zero => none
  | .pos => some e
  | .neg => some (Γ.rev e)
