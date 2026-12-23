/-
The end of the edge of a leaf of a connected graph clasper with a node lies at a node.
-/
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# The edge of a leaf of a connected clasper with a node ends at a node

In a connected incidence graph without disk-leaves and with at least one node, the edge at a
leaf has its other end at a node: otherwise the two leaves and their edge would be a component.
-/

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- The only place at a leaf is the place of that leaf. -/
theorem endConstituent_eq_inl_iff {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {l : Fin nl} :
    endConstituent x = Sum.inl l ↔ x = Sum.inl l := by
  rcases x with l' | d | ⟨v, k⟩ <;> simp [endConstituent]

/-- An edge has two ends only: a place on the edge of two different places `a` and `b` of one
edge is `a` or `b`. -/
theorem eq_or_eq_of_ends_fst_eq {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {a b x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hab : a ≠ b)
    (hb : (ends b).1 = (ends a).1) (hx : (ends x).1 = (ends a).1) : x = a ∨ x = b := by
  have h2 : (ends a).2 ≠ (ends b).2 := fun h => hab (ends.injective (Prod.ext hb.symm h))
  by_cases h : (ends x).2 = (ends a).2
  · exact Or.inl (ends.injective (Prod.ext hx h))
  · refine Or.inr (ends.injective (Prod.ext (hx.trans hb.symm) ?_))
    revert h h2
    cases (ends x).2 <;> cases (ends a).2 <;> cases (ends b).2 <;> simp

/-- If the places of two different leaves are the two ends of one edge, then a constituent
adjacent to one of the two leaves in the incidence graph is the other leaf. -/
theorem eq_inl_of_adj_incidenceGraph_inl
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {l l' : Fin nl}
    (hll' : (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ≠ Sum.inl l')
    (h : (ends (Sum.inl l')).1 = (ends (Sum.inl l)).1) {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    (hadj : (incidenceGraph ends).Adj (Sum.inl l) c) : c = Sum.inl l' := by
  obtain ⟨hne, x, z, hx, hz, hxz⟩ := hadj
  rw [endConstituent_eq_inl_iff] at hx
  subst hx
  rcases eq_or_eq_of_ends_fst_eq hll' h hxz.symm with rfl | rfl
  · exact (hne hz).elim
  · exact hz.symm

/-- If the incidence graph is connected, there is no disk-leaf and there is a node, then the
other end of the edge at a leaf is at a node. -/
theorem exists_node_of_connected_incidenceGraph
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    (hc : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) (l : Fin nl)
    {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hy : (ends y).1 = (ends (Sum.inl l)).1)
    (hne : y ≠ Sum.inl l) : ∃ v k, y = Sum.inr (Sum.inr (v, k)) := by
  rcases y with l' | d | ⟨v, k⟩
  · exfalso
    have hmem : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, (incidenceGraph ends).Reachable (Sum.inl l) c →
        c = Sum.inl l ∨ c = Sum.inl l' := by
      intro c hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Or.inl rfl
      | tail _ hadj ih =>
        rcases ih with rfl | rfl
        · exact Or.inr (eq_inl_of_adj_incidenceGraph_inl hne.symm hy hadj)
        · exact Or.inl (eq_inl_of_adj_incidenceGraph_inl hne hy.symm hadj)
    rcases hmem (Sum.inr (Sum.inr ⟨0, hn⟩)) (hc.preconnected _ _) with h | h <;>
      exact Sum.inr_ne_inl h
  · subst hd
    exact d.elim0
  · exact ⟨v, k, rfl⟩

end Clasper
