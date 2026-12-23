/-
A graph with two vertices that hang on one link each.
-/
import Canon.CombinatorialMap.Branching
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.LatticeConjectures.WalkerWang

/-!
# Two vertices that hang on one link each

The vertex `0` of the graph lies on two triangles with the vertices `1` and `2`, which are joined by
two edges, and is linked to the rest of the graph by the edge `0` alone. The same holds for the
vertex `5`, the vertices `6` and `7` and the edge `7`. Between these two links lies a ring of two
edges.

There are five two-cells: the four triangles and the ring. The two triangles at a vertex lie on
different sheets.

## Main definitions

* `AdditionalLemmas.WalkerWang.LinkedGraph.graph`, `AdditionalLemmas.WalkerWang.LinkedGraph.cells`: the graph
  and its two-cells.
-/

open CombinatorialMapB LatticeConjectures

namespace AdditionalLemmas.WalkerWang.LinkedGraph

/-- Two pairs of triangles and a ring of two edges between them, drawn in the sphere. -/
def graph : CombinatorialMapB (Fin 24) (Fin 8) (Fin 12) (Fin 6) :=
  ofTables
    ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21],
      ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22],
      by decide, by decide⟩
    ⟨![9, 6, 3, 2, 8, 7, 1, 5, 4, 0, 14, 13, 15, 11, 10, 12, 21, 18, 17, 23, 22, 16, 20, 19],
      ![9, 6, 3, 2, 8, 7, 1, 5, 4, 0, 14, 13, 15, 11, 10, 12, 21, 18, 17, 23, 22, 16, 20, 19],
      by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7]
    ![0, 1, 2, 2, 3, 4, 1, 4, 3, 0, 5, 6, 7, 6, 5, 7, 8, 9, 9, 10, 11, 8, 11, 10]
    ![0, 1, 0, 1, 2, 0, 0, 2, 1, 0, 3, 0, 0, 3, 0, 0, 4, 0, 4, 5, 0, 0, 5, 4] 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

/-- An orientation of the edges. -/
abbrev branching : {dir : Fin 12 → Fin 24 // graph.IsBranching dir} :=
  ⟨![9, 1, 2, 4, 7, 10, 13, 12, 16, 17, 19, 22], by decide⟩

/-- The number of two-cells that run along an edge in a sheet. -/
abbrev mid (e : Fin 12) (top : Bool) : ℕ :=
  bif top then ![0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0] e else ![0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1] e

/-- The chord of a two-cell at a vertex joins the two legs along which it runs. -/
def chordTable (d : Fin 24) (c top : Bool) : Fin 24 × Bool :=
  (bif c then d else bif top then
    ![0, 2, 1, 4, 3, 5, 8, 7, 6, 9, 11, 10, 12, 14, 13, 15, 17, 16, 19, 18, 20, 23, 22, 21] d else
    ![0, 2, 1, 5, 4, 3, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 20, 19, 18, 22, 21, 23] d, c)

set_option synthInstance.maxSize 2000 in
/-- The triangles at the vertex `0`, the ring and the triangles at the vertex `5`. -/
def system : graph.PlaquetteSystem (Fin 5) where
  trivalent := by decide
  mid := mid
  corner := fun _ => 0
  chord := ⟨pairingOfTable chordTable (by decide), pairingOfTable chordTable (by decide),
    by decide +kernel, by decide +kernel⟩
  start p := ⟨![4, 5, 10, 19, 20] p, false, ![true, false, true, true, false] p,
    ⟨0, by revert p; decide⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  once := once_of_periodic _ _ 6 (by decide) (by decide +kernel) (by decide +kernel)
  cover := cover_of_periodic _ _ 6 (by decide) (by decide +kernel) (by decide +kernel)

/-- The two-cells as a family of curves. -/
abbrev cells : PlaquetteCurves graph (Fin 5) := ofSystem system

/-- The curve of a two-cell closes after six steps, if not before. -/
theorem iterate_next_start (p : Fin 5) : cells.next^[6] (cells.start p) = cells.start p := by
  revert p
  decide +kernel

/-- The points of the curve of a two-cell. -/
theorem exists_iterate_of_mem_loop {p : Fin 5} {x : graph.SidePoint cells.mid cells.corner}
    (hx : x ∈ cells.loop p) : ∃ n : Fin 6, cells.next^[n] (cells.start p) = x := by
  obtain ⟨n, rfl⟩ := cells.mem_loop_iff_iterate.1 hx
  exact ⟨⟨n % 6, Nat.mod_lt _ (by decide)⟩,
    Function.IsPeriodicPt.iterate_mod_apply (iterate_next_start p) n⟩

/-- No other two-cell runs along the edge at which a two-cell starts. -/
theorem eq_of_edge_eq_start {p q : Fin 5} {x : graph.SidePoint cells.mid cells.corner}
    (hx : x ∈ cells.loop q) (h : graph.edge x.1 = graph.edge (cells.start p).1) : q = p := by
  obtain ⟨n, rfl⟩ := exists_iterate_of_mem_loop hx
  clear hx
  revert n p q
  decide +kernel

/-- No two-cell runs along the two links. -/
theorem edge_ne_of_mem_loop {q : Fin 5} {x : graph.SidePoint cells.mid cells.corner}
    (hx : x ∈ cells.loop q) : graph.edge x.1 ≠ 0 ∧ graph.edge x.1 ≠ 7 := by
  obtain ⟨n, rfl⟩ := exists_iterate_of_mem_loop hx
  clear hx
  revert n q
  decide +kernel

/-- The vertices that the two-cells pass. -/
theorem mem_plaquetteVertices_iff {p : Fin 5} {v : Fin 8} : v ∈ cells.plaquetteVertices p ↔
    v ∈ (![{0, 1, 2}, {0, 1, 2}, {3, 4}, {5, 6, 7}, {5, 6, 7}] p : Finset (Fin 8)) := by
  have h : v ∈ cells.plaquetteVertices p ↔
      ∃ n : Fin 6, graph.vert (cells.next^[n] (cells.start p)).1 = v := by
    rw [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, rfl⟩ := exists_iterate_of_mem_loop hx
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, cells.mem_loop_iff_iterate.2 ⟨n, rfl⟩, rfl⟩
  rw [h]
  clear h
  revert p v
  decide +kernel

end AdditionalLemmas.WalkerWang.LinkedGraph
