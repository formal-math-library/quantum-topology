import Canon.Lemmas.WFoam.SKTG.Renumber

/-!
# The operations on signed knotted trivalent graphs need the names of the edges

An operation on signed knotted trivalent graphs is made at a specified edge. In `WFoamB.sKTG` an edge
is named by one of its ends, an end by the number of its vertex. Graphs that differ in the numbers of
their vertices cannot be counted as one graph: the operation at the edge with a given name then has
no well-defined value. The operations tell two such graphs apart already by the direction of the edge
at a tangle end.

See more: Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, Section 4.7.
-/

namespace AdditionalLemmas.WFoam

open WFoamB WFoamB.Diagram WFoamB.SKTG

/-- **The numbers of the vertices are needed to name the edges.** No relation between diagrams is
respected by the orientation switches and the unzips, keeps the direction of the edge at a tangle end,
and identifies every plane diagram with the diagram in which two vertices have exchanged their
numbers. For the bubble, the name of the edge below it becomes the name of the edge above it. -/
theorem not_exists_forget_numbers :
    ¬ ∃ R : Diagram Bool → Diagram Bool → Prop,
      (∀ d, IsDiagram d → R d (exchangeVertices 0 d)) ∧
        (∀ i a b, R a b → R (gaussUnary i a) (gaussUnary i b)) ∧
          ∀ a b, R a b → a.isOut (End.tangle 0) = b.isOut (End.tangle 0) := by
  rintro ⟨R, h, hop, hout⟩
  have key := hout _ _ (hop (Sum.inl (Sum.inl (End.leg 0 0))) _ _
    (h (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 0 2, [], End.leg 1 1), (End.leg 0 1, [], End.leg 1 2),
      (End.leg 1 0, [], End.tangle 1)] [] []) (by decide)))
  revert key
  decide

end AdditionalLemmas.WFoam
