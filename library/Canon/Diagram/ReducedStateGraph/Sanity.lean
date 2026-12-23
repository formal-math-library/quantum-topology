/-
Tests for reduced state graphs.
-/
import Canon.Diagram.Montesinos
import Canon.Diagram.ReducedStateGraph
import Canon.Diagram.Witnesses.Standard
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Tests for `Diagram.PD.reducedStateGraph`

The all-`A` state of `P(2, 2, 2, 2)` has four circles in a cyclic order, consecutive ones joined
by two crossings: four edges, no loop.  The kink has in one of its two states one circle with a
loop, which is not a tree; the round circle gives a tree.  The reduced graph joins the same circles
as the state graph, it is simple exactly for an adequate state, and for the trefoil it is a single
edge in one state and a triangle in the other.
-/

namespace Diagram.ReducedStateGraphSanity

open Diagram

/-- The edges are the pairs of circles joined by some crossing. -/
theorem mem_edgeSet_iff (D : PD) (s : D.State) (u v : D.Circle s) :
    s(u, v) ∈ (D.reducedStateGraph s).edgeSet ↔ ∃ c, (D.stateGraph s).IsLink c u v := by
  rw [Graph.edge_mem_iff_exists_isLink]
  constructor
  · rintro ⟨x, y, h, c, hc⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨c, hc⟩, ⟨c, hc.symm⟩]
  · exact fun ⟨c, hc⟩ => ⟨u, v, rfl, c, hc⟩

/-- The edges as the set of the pairs that the crossings join. -/
theorem edgeSet_eq (D : PD) (s : D.State) :
    (D.reducedStateGraph s).edgeSet =
      ↑(Finset.univ.image fun c : Fin D.numCrossings =>
        s(D.dartCircle s (c, 0), D.dartCircle s (c, 2))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet_iff]
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and]
    exact exists_congr fun c => ⟨Eq.symm, Eq.symm⟩

/-- The all-`A` graph of `P(2, 2, 2, 2)`: four vertices, eight crossings giving four edges. -/
theorem reducedStateGraph_pretzel_2222 :
    Fintype.card ((pretzel [2, 2, 2, 2]).Circle fun _ => false) = 4 ∧
      ((pretzel [2, 2, 2, 2]).reducedStateGraph fun _ => false).edgeSet.ncard = 4 := by
  rw [edgeSet_eq, Set.ncard_coe_finset]
  decide +kernel

/-- All-`B`, the graph of `P(2, 2, 2)` is that of the three bands with their middle circles. -/
theorem reducedStateGraph_pretzel_222_true :
    Fintype.card ((pretzel [2, 2, 2]).Circle fun _ => true) = 5 ∧
      ((pretzel [2, 2, 2]).reducedStateGraph fun _ => true).edgeSet.ncard = 6 := by
  rw [edgeSet_eq, Set.ncard_coe_finset]
  decide +kernel

/-- In one state of the kink the crossing joins the only circle to itself: a loop, so the graph
is not a tree. -/
theorem reducedStateGraph_kink :
    ∃ b : Bool, Fintype.card ((pretzel [1]).Circle fun _ => b) = 1 ∧
      ((pretzel [1]).reducedStateGraph fun _ => b).edgeSet.ncard = 1 ∧
      ¬ ((pretzel [1]).reducedStateGraph fun _ => b).Loopless := by
  have h : ∃ b : Bool, Fintype.card ((pretzel [1]).Circle fun _ => b) = 1 ∧
      (Finset.univ.image fun c : Fin (pretzel [1]).numCrossings =>
        s((pretzel [1]).dartCircle (fun _ => b) (c, 0),
          (pretzel [1]).dartCircle (fun _ => b) (c, 2))).card = 1 ∧
      ∃ c : Fin (pretzel [1]).numCrossings,
        (pretzel [1]).dartCircle (fun _ => b) (c, 0) =
          (pretzel [1]).dartCircle (fun _ => b) (c, 2) := by
    decide +kernel
  obtain ⟨b, h1, h2, c, hc⟩ := h
  refine ⟨b, h1, by rw [edgeSet_eq, Set.ncard_coe_finset]; exact h2, fun hl => ?_⟩
  exact hl.not_isLoopAt s((pretzel [1]).dartCircle (fun _ => b) (c, 0), _)
    ((pretzel [1]).dartCircle (fun _ => b) (c, 0))
    (show Graph.IsLink _ _ _ _ from ⟨rfl, c, by
      show s(_, _) = s(_, _)
      rw [hc]⟩)

/-- The round circle: one vertex and no edge, a tree. -/
theorem reducedStateGraph_circle_isTree :
    ((pretzel [0]).reducedStateGraph fun _ => false).Loopless ∧
      ((pretzel [0]).reducedStateGraph fun _ => false).toSimpleGraph.IsTree := by
  have h : Fintype.card ((pretzel [0]).Circle fun _ => false) = 1 := by decide +kernel
  have : Subsingleton ((pretzel [0]).Circle fun _ => false) :=
    Fintype.card_le_one_iff_subsingleton.1 h.le
  obtain ⟨x⟩ : Nonempty ((pretzel [0]).Circle fun _ => false) :=
    Fintype.card_pos_iff.1 (h ▸ one_pos)
  have : Nonempty ↥(((pretzel [0]).reducedStateGraph fun _ => false).vertexSet) :=
    ⟨⟨x, Set.mem_univ x⟩⟩
  have h0 : (pretzel [0]).numCrossings = 0 := by decide +kernel
  refine ⟨⟨fun e y hy => ?_⟩, SimpleGraph.IsTree.of_subsingleton⟩
  obtain ⟨-, c, -⟩ := (hy : Graph.IsLink _ e y y)
  exact (h0 ▸ c : Fin 0).elim0

/-- The same circles are joined as in the state graph: merging parallel edges changes nothing in the
simple graph that Mathlib attaches to a graph. -/
theorem toSimpleGraph_eq (D : PD) (s : D.State) :
    (D.reducedStateGraph s).toSimpleGraph = (D.stateGraph s).toSimpleGraph := by
  ext u v
  exact and_congr_right fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

/-- The reduced graph has no parallel edges: it is simple in the sense of Mathlib exactly for an
adequate state, one whose state graph has no loop. -/
theorem simple_iff (D : PD) (s : D.State) :
    (D.reducedStateGraph s).Simple ↔ (D.stateGraph s).Loopless := by
  refine ⟨fun h => ⟨fun c u hc => h.not_isLoopAt s(u, u) u ⟨rfl, c, hc⟩⟩, fun h => ?_⟩
  exact { not_isLoopAt := fun e u ⟨_, c, hc⟩ => h.not_isLoopAt c u hc
          eq_of_isLink := fun e f u v he hf => he.1.trans hf.1.symm }

/-- The trefoil: three crossings join the same two circles in one state, which leaves one edge; in
the other they form a triangle. -/
theorem reducedStateGraph_trefoil :
    (Fintype.card (Example.trefoilLeft.Circle fun _ => false) = 3 ∧
      (Example.trefoilLeft.reducedStateGraph fun _ => false).edgeSet.ncard = 3) ∧
    Fintype.card (Example.trefoilLeft.Circle fun _ => true) = 2 ∧
      (Example.trefoilLeft.reducedStateGraph fun _ => true).edgeSet.ncard = 1 := by
  rw [edgeSet_eq, edgeSet_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide +kernel

end Diagram.ReducedStateGraphSanity
