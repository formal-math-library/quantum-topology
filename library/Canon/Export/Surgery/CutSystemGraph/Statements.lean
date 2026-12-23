/-
Connectedness of the graph of cut systems of a closed surface.
-/
import Canon.Surface.CutSystem.MoveGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The graph of cut systems is connected

The vertices are the cut systems of a closed connected orientable surface of genus `n`, for every
`n ≥ 0`; the edges are the simple moves.
-/

namespace Export

/-- **Hatcher and Thurston.** For a closed, connected, oriented surface `F` of genus `n` the graph
of cut systems, with an edge for each replacement of one curve by a curve meeting it once and
missing the others, is connected: any two cut systems are the ends of a finite path of adjacent
cut systems, and there is at least one cut system.

Catalogue: qt-thm-w-export-exists-ispath
Convention: the surface is given by its topological type (closed, connected, orientable, of genus n) and curves are taken up to topological isotopy; this includes every closed connected oriented smooth surface, where these classes are those of smooth curves. -/
theorem cutSystemGraph_connected {F : Type*} [TopologicalSpace F] {n : ℕ}
    (hF : Surface.IsOfType F n 0 0) : (Surface.CutSystem.moveGraph F n).Connected :=
  sorry

end Export
