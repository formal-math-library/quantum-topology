/-
The parts of a drawn subdivision off a set of its vertices.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Parts of a drawn subdivision off some vertices

If a set in a drawing holds every open cell with a vertex outside a given set, its components hold
those vertices with the cells.  In a subdivision with no inner vertex in the given set, each such
component holds the inner vertices of a whole triangle and the free middles of its edges.

## Main results

* `FinePattern.Drawing.point_mem_connectedComponentIn`: a vertex is in the part of its cells.
* `FinePattern.Drawing.exists_triangle_subset_connectedComponentIn`: **a part holds a triangle**.
-/

universe u

noncomputable section

open Set

namespace FinePattern

namespace Drawing

variable {V : Type u} [DecidableEq V] {W : Type*} [TopologicalSpace W] {K : Set (Finset V)}
  {D : Drawing K W}

/-- A vertex is the open cell of its singleton. -/
theorem point_mem_openCell_singleton (v : V) : D.point v ∈ D.openCell {v} :=
  mem_image_of_mem _ ⟨⟨fun w => by by_cases h : w = v <;> simp [h],
    fun w hw => Pi.single_eq_of_ne (fun h : w = v => hw (Finset.mem_singleton.2 h)) _,
    by simp⟩, fun w hw => by simp [Finset.mem_singleton.1 hw]⟩

/-- **A vertex is in the part of the points of its open cells**. -/
theorem point_mem_connectedComponentIn {A : Set W} {s : Finset V} (hs : s ∈ simplices K)
    (hsA : D.openCell s ⊆ A) {v : V} (hv : v ∈ s) (hvA : D.point v ∈ A) {x : W}
    (hx : x ∈ D.openCell s) : D.point v ∈ connectedComponentIn A x := by
  have h : D.point v ∈ closure (D.openCell s) :=
    D.cell_subset_closure_openCell hs (D.cell_mono (Finset.singleton_subset_iff.2 hv)
      (D.openCell_subset _ (point_mem_openCell_singleton v)))
  exact ((D.isPreconnected_openCell hs).subset_closure (subset_insert (D.point v) _)
    (insert_subset h subset_closure)).subset_connectedComponentIn (.inr hx)
    (insert_subset hvA hsA) (mem_insert _ _)

/-- **Each part off some vertices of a drawn subdivision holds a triangle**, if none of them is an
inner vertex: the inner vertices of the triangle and the middles outside the given set, each of
them joined in the graph to a vertex of the simplex. -/
theorem exists_triangle_subset_connectedComponentIn {D : Drawing (cliques (fineGraph K)) W}
    {Z : Set (FineVertex K)} {A : Set W}
    (hA : ∀ s ∈ simplices (cliques (fineGraph K)), ¬ (s : Set (FineVertex K)) ⊆ Z →
      D.openCell s ⊆ A)
    (hZ : ∀ n : FineVertex K, ∀ t a, n.1 = .inner t a → n ∉ Z)
    (hedge : ∀ e ∈ K, e.card = 2 → ∃ t ∈ K, t.card = 3 ∧ e ⊆ t)
    (hvertex : ∀ a : V, ∃ t ∈ K, t.card = 3 ∧ a ∈ t)
    {s : Finset (FineVertex K)} (hs : s ∈ simplices (cliques (fineGraph K)))
    (hsZ : ¬ (s : Set (FineVertex K)) ⊆ Z) {x : W} (hx : x ∈ D.openCell s) :
    ∃ t ∈ K, t.card = 3 ∧ ∀ n : FineVertex K, n ∉ Z →
      ((∃ a, n.1 = .inner t a) ∨ ∃ e ⊆ t, n.1 = .mid e) →
      D.point n ∈ connectedComponentIn A x ∧ ∃ v ∈ s, (fineGraph K).Reachable v n := by
  have hpt : ∀ n ∉ Z, D.point n ∈ A := fun n hn =>
    hA {n} (.inr (Finset.card_singleton n)) (by simpa using hn) (point_mem_openCell_singleton n)
  -- two adjacent vertices outside the set are in one part
  have step : ∀ {n m : FineVertex K}, n.1.Adjacent m.1 → n ∉ Z → m ∉ Z →
      D.point n ∈ connectedComponentIn A x → D.point m ∈ connectedComponentIn A x := by
    intro n m hnm hn hm hnx
    have hne : n ≠ m := (fineGraph_adj.2 hnm).ne
    have hmem : ({n, m} : Finset (FineVertex K)) ∈ simplices (cliques (fineGraph K)) :=
      .inl (pair_mem_cliques hnm)
    have hsub : ¬ (({n, m} : Finset (FineVertex K)) : Set (FineVertex K)) ⊆ Z :=
      fun h => hn (h (by simp))
    obtain ⟨y, hy⟩ : (D.openCell {n, m}).Nonempty := closure_nonempty_iff.1
      ⟨_, D.cell_subset_closure_openCell hmem
        (D.cell_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self n {m}))
          (D.openCell_subset _ (point_mem_openCell_singleton n)))⟩
    have h₁ := point_mem_connectedComponentIn hmem (hA _ hmem hsub)
      (Finset.mem_insert_self n {m}) (hpt n hn) hy
    have h₂ := point_mem_connectedComponentIn hmem (hA _ hmem hsub)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)) (hpt m hm) hy
    rwa [connectedComponentIn_eq hnx, ← connectedComponentIn_eq h₁]
  obtain ⟨v, hv, hvZ⟩ := not_subset.1 hsZ
  have hvx := point_mem_connectedComponentIn hs (hA s hs hsZ) hv (hpt v hvZ) hx
  -- a triangle with an inner vertex next to the vertex
  obtain ⟨t, ht, h3, a, hat, hva⟩ : ∃ t ∈ K, t.card = 3 ∧ ∃ a ∈ t,
      v.1 = .inner t a ∨ v.1.Adjacent (.inner t a) := by
    obtain ⟨⟨c⟩ | ⟨e⟩ | ⟨t, a⟩, hval⟩ := v
    · obtain ⟨t, ht, h3, hct⟩ := hvertex c
      exact ⟨t, ht, h3, c, hct, .inr rfl⟩
    · obtain ⟨t, ht, h3, het⟩ := hedge e hval.1 hval.2
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (hval.2.symm ▸ Nat.two_pos)
      exact ⟨t, ht, h3, a, het ha, .inr ⟨het, ha⟩⟩
    · exact ⟨t, hval.1, hval.2.1, a, hval.2.2, .inl rfl⟩
  let inner : ∀ b ∈ t, FineVertex K := fun b hb => ⟨.inner t b, ht, h3, hb⟩
  have hin : ∀ b (hb : b ∈ t), inner b hb ∉ Z := fun b hb => hZ _ t b rfl
  have ha : D.point (inner a hat) ∈ connectedComponentIn A x := by
    rcases hva with h | h
    · rwa [show inner a hat = v from Subtype.ext h.symm]
    · exact step h hvZ (hin a hat) hvx
  have hra : (fineGraph K).Reachable v (inner a hat) := by
    rcases hva with h | h
    · rw [show inner a hat = v from Subtype.ext h.symm]
    · exact SimpleGraph.Adj.reachable (G := fineGraph K) (v := inner a hat) h
  have hall : ∀ b (hb : b ∈ t), D.point (inner b hb) ∈ connectedComponentIn A x ∧
      (fineGraph K).Reachable v (inner b hb) := fun b hb => by
    rcases eq_or_ne a b with rfl | hne
    · exact ⟨ha, hra⟩
    · exact ⟨step (n := inner a hat) (m := inner b hb) ⟨rfl, hne⟩ (hin a hat) (hin b hb) ha,
        hra.trans (fineGraph_adj.2 (show (inner a hat).1.Adjacent (inner b hb).1 from
          ⟨rfl, hne⟩)).reachable⟩
  refine ⟨t, ht, h3, ?_⟩
  rintro ⟨n, hval⟩ hn (⟨b, rfl⟩ | ⟨e, het, rfl⟩)
  · exact ⟨(hall b hval.2.2).1, v, hv, (hall b hval.2.2).2⟩
  · obtain ⟨b, hb⟩ := Finset.card_pos.1 (hval.2.symm ▸ Nat.two_pos)
    refine ⟨step (n := inner b (het hb)) ⟨het, hb⟩ (hin b (het hb)) hn (hall b (het hb)).1,
      v, hv, (hall b (het hb)).2.trans ?_⟩
    exact (fineGraph_adj.2 (show (inner b (het hb)).1.Adjacent (.mid e) from ⟨het, hb⟩)).reachable

end Drawing

end FinePattern

end
