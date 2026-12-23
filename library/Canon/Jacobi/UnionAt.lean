import Canon.Jacobi.TangleDiagram
import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.Sum

/-!
# Products of Jacobi diagrams

The diagram obtained by placing a diagram on one site next to a diagram on several sites: the
disjoint union of open diagrams and the connected sum of closed diagrams are instances.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The connected sum of a diagram `D` on one component with a diagram `E` on the components
`S`, along the component `s`: the graph consists of the two graphs side by side, and on `s` the
legs of `D` are followed by the legs of `E`, each in their own order, while the other components
keep the legs of `E`. When `D` and `E` are closed diagrams whose Wilson loops are presented cut at
a point, the two cut loops are joined into one loop, which runs through `D` and then through `E`:
this is the product of closed diagrams. The spaces of diagrams use the same construction for legs
that hang free, listed in some order; there it is the disjoint union of the two diagrams.

See more: cdm-vassiliev-book p.137

Convention: each Wilson loop is presented cut into an interval, its legs listed from the cut, and the first diagram comes first along the glued loop; the second diagram may have further components besides the glued one, which keep their legs (two closed diagrams have none); when 2 is invertible in the ground ring, the class of the product in the space of diagrams does not depend on the cuts or on the order. -/
def unionAt (s : S) (D : TangleDiagram Unit) (E : TangleDiagram S) : TangleDiagram S where
  V := D.V ⊕ E.V
  L := D.L ⊕ E.L
  graph := D.graph.sum E.graph
  legs t := (if t = s then (D.legs ()).map Sum.inl else []) ++ (E.legs t).map Sum.inr
  legs_nodup t := by
    refine List.Nodup.append ?_ ((E.legs_nodup t).map Sum.inr_injective) ?_
    · split_ifs
      · exact (D.legs_nodup ()).map Sum.inl_injective
      · exact List.nodup_nil
    · intro a ha hb
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      split_ifs at ha
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp ha
        exact Sum.inl_ne_inr hx
      · exact List.not_mem_nil ha
  legs_disjoint t u htu := by
    intro a ha hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · split_ifs at ha hb with h1 h2
      · exact htu (h1.trans h2.symm)
      all_goals simp_all
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      split_ifs at ha
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp ha
        exact Sum.inl_ne_inr hx
      · exact List.not_mem_nil ha
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
      split_ifs at hb
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp hb
        exact Sum.inl_ne_inr hx
      · exact List.not_mem_nil hb
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
      rw [Sum.inr_injective hxy] at hy
      exact E.legs_disjoint t u htu hx hy
  legs_cover l := by
    rcases l with l | l
    · obtain ⟨u, hu⟩ := D.legs_cover l
      exact ⟨s, List.mem_append_left _ (by rw [if_pos rfl]; exact List.mem_map.mpr ⟨l, hu, rfl⟩)⟩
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
