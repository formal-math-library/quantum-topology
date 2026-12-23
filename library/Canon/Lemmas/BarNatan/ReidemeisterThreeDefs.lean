import Canon.BarNatan.Bracket
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.LabelCobordism
import Canon.Lemmas.BarNatan.WireAct

/-!
# The triangles of the third Reidemeister move and the models of their smoothings

The two sides of the third Reidemeister move, `BarNatan.TangleDiagram.triangle` and
`BarNatan.TangleDiagram.triangle'`, have three crossings and six ends.  Their cubes are computed
for the diagrams whose odd strands are over (`BarNatan.triO`, `BarNatan.triC`); the cubes for
the other heights of the strands are the same cubes with some coordinates reversed.  Every
smoothing is replaced by a model, a smoothing given by the table of its arcs and the number of
its loops (`BarNatan.tableSmoothing`, `BarNatan.triModelL`, `BarNatan.triModelR`), so that
composites of cobordisms between them can be evaluated.
-/

namespace BarNatan

/-- The smoothing with six boundary points whose arcs are given by a table, with `n` loops. -/
def tableSmoothing (p : Fin 6 → Fin 6) (n : ℕ)
    (h : (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) ∧ IsCrossingless p := by decide) : Smoothing 6 :=
  ⟨p, h.1, h.2.1, h.2.2, Fin n⟩

/-- The smoothings of three crossings whose odd strands are over, in a state. -/
abbrev triO (u : Fin 3 → Bool) (c : Fin 3) : Smoothing 4 := crossingSmoothing true (u c)

/-- The cobordisms between the smoothings of three crossings whose odd strands are over, from
a state to another state. -/
abbrev triC (u u' : Fin 3 → Bool) (c : Fin 3) : Cobordism (triO u c) (triO u' c) :=
  crossingCob true (u c) (u' c)

open TangleDiagram

/-- The arcs of the triangle of the third Reidemeister move, before the move. -/
def triArcs : ArcDiagram (Fin 3) (fun _ => 4) 6 := (triangle 1).arcs

/-- The arcs of the triangle of the third Reidemeister move, after the move. -/
def triArcs' : ArcDiagram (Fin 3) (fun _ => 4) 6 := (triangle' 1).arcs

/-- The arcs of the triangle before the move form a planar arc diagram. -/
theorem triArcs_isDrawable : triArcs.IsDrawable := (triangle 1).planar

/-- The arcs of the triangle after the move form a planar arc diagram. -/
theorem triArcs'_isDrawable : triArcs'.IsDrawable := (triangle' 1).planar

/-- The regions at the marked points of the triangle before the move. -/
def triRegion : ArcEnd (Fin 3) (fun _ => 4) 6 → Fin 7 := (triangle 1).region

/-- The regions at the base points of the triangle before the move. -/
def triBase : Option (Fin 3) → Fin 7 := (triangle 1).base

/-- The regions at the marked points of the triangle after the move. -/
def triRegion' : ArcEnd (Fin 3) (fun _ => 4) 6 → Fin 7 := (triangle' 1).region

/-- The regions at the base points of the triangle after the move. -/
def triBase' : Option (Fin 3) → Fin 7 := (triangle' 1).base

/-- The regions of the triangle before the move are regions of its arcs. -/
theorem triArcs_isRegions : triArcs.IsRegions 7 triRegion triBase Fin.elim0 :=
  (triangle 1).isRegions

/-- The regions of the triangle after the move are regions of its arcs. -/
theorem triArcs'_isRegions : triArcs'.IsRegions 7 triRegion' triBase' Fin.elim0 :=
  (triangle' 1).isRegions

/-- The triangle before the move, the odd strands at the crossings `c` with `o c = true` being
over. -/
abbrev triT (o : Fin 3 → Bool) : TangleDiagram 6 :=
  ⟨3, triArcs, o, 7, triRegion, triBase, Fin.elim0, triArcs_isRegions⟩

/-- The triangle after the move, the odd strands at the crossings `c` with `o c = true` being
over. -/
abbrev triT' (o : Fin 3 → Bool) : TangleDiagram 6 :=
  ⟨3, triArcs', o, 7, triRegion', triBase', Fin.elim0, triArcs'_isRegions⟩

/-- The models of the smoothings of the triangle before the move, its odd strands being over:
the arcs and the number of loops of the smoothing in the state `(u₀, u₁, u₂)`. -/
def triModelLB : Bool → Bool → Bool → Smoothing 6
  | false, false, false => tableSmoothing ![5, 2, 1, 4, 3, 0] 0
  | false, false, true => tableSmoothing ![1, 0, 5, 4, 3, 2] 0
  | false, true, false => tableSmoothing ![5, 2, 1, 4, 3, 0] 1
  | false, true, true => tableSmoothing ![5, 2, 1, 4, 3, 0] 0
  | true, false, false => tableSmoothing ![3, 2, 1, 0, 5, 4] 0
  | true, false, true => tableSmoothing ![1, 0, 3, 2, 5, 4] 0
  | true, true, false => tableSmoothing ![5, 2, 1, 4, 3, 0] 0
  | true, true, true => tableSmoothing ![5, 4, 3, 2, 1, 0] 0

/-- The model of the smoothing of the triangle before the move, its odd strands being over, in
the state `u`. -/
def triModelL (u : Fin 3 → Bool) : Smoothing 6 := triModelLB (u 0) (u 1) (u 2)

/-- The models of the smoothings of the triangle after the move, its odd strands being over:
the arcs and the number of loops of the smoothing in the state `(u₀, u₁, u₂)`. -/
def triModelRB : Bool → Bool → Bool → Smoothing 6
  | false, false, false => tableSmoothing ![1, 0, 3, 2, 5, 4] 0
  | false, false, true => tableSmoothing ![1, 0, 5, 4, 3, 2] 0
  | false, true, false => tableSmoothing ![1, 0, 3, 2, 5, 4] 1
  | false, true, true => tableSmoothing ![1, 0, 3, 2, 5, 4] 0
  | true, false, false => tableSmoothing ![3, 2, 1, 0, 5, 4] 0
  | true, false, true => tableSmoothing ![5, 2, 1, 4, 3, 0] 0
  | true, true, false => tableSmoothing ![1, 0, 3, 2, 5, 4] 0
  | true, true, true => tableSmoothing ![5, 4, 3, 2, 1, 0] 0

/-- The model of the smoothing of the triangle after the move, its odd strands being over, in
the state `u`. -/
def triModelR (u : Fin 3 → Bool) : Smoothing 6 := triModelRB (u 0) (u 1) (u 2)

end BarNatan
