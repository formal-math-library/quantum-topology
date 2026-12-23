/-
Reduced state graphs.
-/
import Canon.Diagram.StateGraph
import Mathlib.Data.Sym.Sym2

/-!
# Reduced state graphs

The reduced graph of a state is the state graph with all but one of the edges between the same
circles removed.  A crossing whose two arcs lie on one circle leaves a loop.

## Main definition

* `Diagram.PD.reducedStateGraph D s`: the state graph with parallel edges merged.
-/

namespace Diagram.PD

/-- The **reduced state graph** `G'_σ` of a state: its vertices are the circles of the state and
its edges are the pairs of circles that some crossing joins, each pair one edge.  A pair may be
one circle twice: this edge is a loop, so for an inadequate state the graph is not a tree.

See more: fkp-guts-surfaces-colored p.7
Convention: the edge between the circles `u` and `v` is named by the unordered pair `s(u, v)`. -/
def reducedStateGraph (D : PD) (s : D.State) : Graph (D.Circle s) (Sym2 (D.Circle s)) where
  vertexSet := Set.univ
  IsLink e u v := e = s(u, v) ∧ ∃ c, (D.stateGraph s).IsLink c u v
  isLink_symm := fun _ _ => ⟨fun _ _ ⟨h, c, hc⟩ => ⟨h.trans Sym2.eq_swap, c, hc.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨h, _⟩ ⟨h', _⟩ =>
    (Sym2.eq_iff.1 (h.symm.trans h')).imp And.left And.left
  left_mem_of_isLink := fun _ u _ _ => Set.mem_univ u

end Diagram.PD
