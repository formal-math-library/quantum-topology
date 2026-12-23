import Canon.Jacobi.TangleDiagram
import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.Sum

/-!
# Stacking Jacobi diagrams

The diagram obtained by placing one Jacobi diagram on a skeleton after another one on the same
skeleton: on a skeleton of strands this is the diagram of the product of string links.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The product of two Jacobi diagrams on the same lines, the diagram `D` placed on top of the
diagram `E`: the graph is the disjoint union of the two graphs and, at every site, the legs of `D`
come first and the legs of `E` after them, both in their own order. On a line of the skeleton the
legs of `D` are thus met before those of `E` along the orientation of the line.

See more: le-murakami-ohtsuki p.7

Convention: the lines are the sites, oriented downwards, so the legs of the diagram on top come first along every line; the same rule is applied at every site, whatever kind of component it stands for. -/
def stack (D E : TangleDiagram S) : TangleDiagram S where
  V := D.V ⊕ E.V
  L := D.L ⊕ E.L
  graph := D.graph.sum E.graph
  legs t := (D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr
  legs_nodup t := by
    refine List.Nodup.append ((D.legs_nodup t).map Sum.inl_injective)
      ((E.legs_nodup t).map Sum.inr_injective) ?_
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, hy⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl hy
  legs_disjoint t u htu := by
    intro a ha hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
      rw [Sum.inl_injective hxy] at hy
      exact D.legs_disjoint t u htu hx hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, hy⟩ := List.mem_map.mp hb
      exact Sum.inr_ne_inl hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, hy⟩ := List.mem_map.mp hb
      exact Sum.inl_ne_inr hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
      rw [Sum.inr_injective hxy] at hy
      exact E.legs_disjoint t u htu hx hy
  legs_cover l := by
    rcases l with l | l
    · obtain ⟨t, ht⟩ := D.legs_cover l
      exact ⟨t, List.mem_append_left _ (List.mem_map.mpr ⟨l, ht, rfl⟩)⟩
    · obtain ⟨t, ht⟩ := E.legs_cover l
      exact ⟨t, List.mem_append_right _ (List.mem_map.mpr ⟨l, ht, rfl⟩)⟩
  linked_leg v := by
    rcases v with v | v
    · obtain ⟨l, hl⟩ := D.linked_leg v
      exact ⟨Sum.inl l, Diagram.Linked.sum_inl E.graph hl⟩
    · obtain ⟨l, hl⟩ := E.linked_leg v
      exact ⟨Sum.inr l, Diagram.Linked.sum_inr D.graph hl⟩

end TangleDiagram

end Jacobi
