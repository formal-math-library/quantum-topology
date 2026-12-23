/-
The open diagrams that a marked graph stands for have as many loops as the graph.
-/
import Canon.Lemmas.Jacobi.Linked
import Canon.Lemmas.Jacobi.LoopGraphEuler

/-!
# The loops of the terms of a marked open diagram

A marked open diagram stands for a series of open diagrams: they are its graph with legs attached
along the edges.  If the graph is connected and trivalent with `n` loops, each of these diagrams is
connected and has `n` loops.  So the series lies in the part of loop degree `n`, and shaving off the
legs of its terms gives back a graph with the same number of loops.

## Main results

* `Checks.MarkedLoops.hasLoopDegree_attach`: the loops of the graph with legs attached.
* `Checks.MarkedLoops.loopPart_expand`: the parts of all loop degrees of the series.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.MarkedOpenDiagram

namespace Checks.MarkedLoops

variable {k : Type*} [CommRing k] {M : MarkedOpenDiagram k}

/-- A vertex or a leg of the graph with `m` legs along the edges lies on the edge `e`. -/
def OnEdge (M : MarkedOpenDiagram k) (m : M.E → ℕ) (e : M.E) :
    (M.V ⊕ Σ e : M.E, Fin (m e)) ⊕ (Σ e : M.E, Fin (m e)) → Prop
  | Sum.inl (Sum.inl v) => ∃ i j, M.glue (Sum.inr (e, i)) = Sum.inl (v, j)
  | Sum.inl (Sum.inr b) => b.1 = e
  | Sum.inr b => b.1 = e

/-- Every half-edge is linked to the half-edge with which it makes up an edge. -/
theorem linked_attachFun (m : M.E → ℕ) (x) :
    (M.attachGraph m).Linked (vertexOf x) (vertexOf (attachFun M.glue m x)) :=
  Adj.linked ⟨x, rfl, rfl⟩

/-- The new vertices on one edge are linked. -/
theorem linked_new (m : M.E → ℕ) (e : M.E) (h : 0 < m e) (i : Fin (m e)) :
    (M.attachGraph m).Linked (Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩)) (Sum.inl (Sum.inr ⟨e, i⟩)) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Linked.refl _ _
  | succ i ih =>
    refine (ih (by omega)).trans ?_
    have := linked_attachFun m (Sum.inl (Sum.inr ⟨e, ⟨i, by omega⟩⟩, 1))
    simpa [attachFun, hi, vertexOf] using this

/-- A vertex at an end of an edge with new vertices is linked to them. -/
theorem linked_end (m : M.E → ℕ) {e : M.E} (h : 0 < m e) {v : M.V} {i : Fin 2} {j : Fin 3}
    (hg : M.glue (Sum.inr (e, i)) = Sum.inl (v, j)) :
    (M.attachGraph m).Linked (Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩)) (Sum.inl (Sum.inl v)) := by
  have hg' : M.glue (Sum.inl (v, j)) = Sum.inr (e, i) := by rw [← hg, M.glue_glue]
  have := linked_attachFun m (Sum.inl (Sum.inl v, j))
  rw [attachFun_slot hg', dif_pos h] at this
  split_ifs at this
  · exact this.symm
  · exact (linked_new m e h _).trans this.symm

/-- Any two places on one edge are linked. -/
theorem linked_of_onEdge (m : M.E → ℕ) (e : M.E) {a b} (ha : OnEdge M m e a)
    (hb : OnEdge M m e b) : (M.attachGraph m).Linked a b := by
  by_cases h : 0 < m e
  · have key : ∀ a, OnEdge M m e a →
        (M.attachGraph m).Linked (Sum.inl (Sum.inr ⟨e, ⟨0, h⟩⟩)) a := by
      rintro ((v | ⟨f, i⟩) | ⟨f, i⟩) ha
      · obtain ⟨i, j, hg⟩ := ha
        exact linked_end m h hg
      · obtain rfl : f = e := ha
        exact linked_new m f h i
      · obtain rfl : f = e := ha
        exact (linked_new m f h i).trans (linked_attachFun m (Sum.inl (Sum.inr ⟨f, i⟩, 0)))
    exact (key a ha).symm.trans (key b hb)
  · have key : ∀ a, OnEdge M m e a → ∃ v i j, a = Sum.inl (Sum.inl v) ∧
        M.glue (Sum.inr (e, i)) = Sum.inl (v, j) := by
      rintro ((v | ⟨f, i⟩) | ⟨f, i⟩) ha
      · obtain ⟨i, j, hg⟩ := ha
        exact ⟨v, i, j, rfl, hg⟩
      · obtain rfl : f = e := ha
        exact absurd i.pos h
      · obtain rfl : f = e := ha
        exact absurd i.pos h
    obtain ⟨v, i, j, rfl, hv⟩ := key a ha
    obtain ⟨w, i', j', rfl, hw⟩ := key b hb
    by_cases hi : i' = i
    · subst hi
      rw [hv] at hw
      cases hw
      exact Linked.refl _ _
    · obtain rfl : i' = 1 - i := fin_two_eq_one_sub hi
      have hv' : M.glue (Sum.inl (v, j)) = Sum.inr (e, i) := by rw [← hv, M.glue_glue]
      have := linked_attachFun m (Sum.inl (Sum.inl v, j))
      rwa [attachFun_slot hv', dif_neg h, across_of_slot hw] at this

/-- Beyond an end of an edge lies a place on the same edge. -/
theorem onEdge_across (m : M.E → ℕ) (e : M.E) (i : Fin 2) {c}
    (hc : OnEdge M m e (vertexOf c)) : OnEdge M m e (vertexOf (across M.glue m e i c)) := by
  cases hg : M.glue (Sum.inr (e, i)) with
  | inl y =>
    rw [across_of_slot hg]
    exact ⟨i, y.2, hg⟩
  | inr y => rwa [across_of_end hg]

/-- The two ends of an edge of the graph with legs lie on one edge of the graph without them. -/
theorem exists_onEdge (m : M.E → ℕ) (x) :
    ∃ e, OnEdge M m e (vertexOf x) ∧ OnEdge M m e (vertexOf (attachFun M.glue m x)) := by
  rcases x with ⟨v | ⟨e, i⟩, j⟩ | ⟨e, i⟩
  · cases hg : M.glue (Sum.inl (v, j)) with
    | inl y => exact absurd hg (M.glue_slot _ _)
    | inr y =>
      obtain ⟨e, i⟩ := y
      have hv : OnEdge M m e (Sum.inl (Sum.inl v)) := ⟨i, j, by rw [← hg, M.glue_glue]⟩
      refine ⟨e, hv, ?_⟩
      rw [attachFun_slot hg]
      split_ifs
      exacts [rfl, rfl, onEdge_across m e _ hv]
  · refine ⟨e, rfl, ?_⟩
    rw [attachFun]
    split_ifs
    exacts [rfl, rfl, onEdge_across m e _ rfl, rfl, onEdge_across m e _ rfl]
  · exact ⟨e, rfl, rfl⟩

/-- If the graph is connected, so is every graph that arises from it by attaching legs, as soon as
each circle without vertices receives a leg. -/
theorem connected_attachGraph (hM : (M.attachGraph fun _ => 1).Connected) {m : M.E → ℕ}
    (hm : ∀ e, M.glue (Sum.inr (e, 0)) = Sum.inr (e, 1) → 0 < m e) :
    (M.attachGraph m).Connected := by
  have hne : ∀ e, ∃ a, OnEdge M m e a := fun e => by
    cases hg : M.glue (Sum.inr (e, 0)) with
    | inl y => exact ⟨Sum.inl (Sum.inl y.1), 0, y.2, hg⟩
    | inr y => exact ⟨Sum.inl (Sum.inr ⟨e, ⟨0, hm e (glue_end_eq hg).1⟩⟩), rfl⟩
  have hplace : ∀ a, ∃ e, OnEdge M m e a := fun a => by
    obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
    exact (exists_onEdge m x).imp fun _ h => h.1
  have key : ∀ e a, OnEdge M m e a → ∀ c,
      (M.attachGraph fun _ => 1).Linked (Sum.inr ⟨e, 0⟩) c →
        ∀ f, OnEdge M (fun _ => 1) f c → ∀ b, OnEdge M m f b → (M.attachGraph m).Linked a b := by
    intro e a ha c hc
    induction hc with
    | refl =>
      rintro f rfl b hb
      exact linked_of_onEdge m e ha hb
    | @tail c d _ hcd ih =>
      intro f hf b hb
      obtain ⟨x, rfl, rfl⟩ := hcd
      obtain ⟨g, hg1, hg2⟩ := exists_onEdge (fun _ => 1) x
      revert hg2 hf
      generalize hd : vertexOf ((M.attachGraph fun _ => 1).pair x) = d
      have hd' : vertexOf (attachFun M.glue (fun _ => 1) x) = d := hd
      rw [hd']
      rcases d with (v | ⟨g', i⟩) | ⟨g', i⟩
      · intro hf hg2
        exact (ih g hg1 (Sum.inl (Sum.inl v)) hg2).trans (linked_of_onEdge m f hf hb)
      · rintro rfl rfl
        exact ih _ hg1 b hb
      · rintro rfl rfl
        exact ih _ hg1 b hb
  refine ⟨?_, fun a b => ?_⟩
  · obtain ⟨c⟩ := hM.1
    obtain ⟨x, rfl⟩ := exists_vertexOf_eq c
    obtain ⟨e, -⟩ := exists_onEdge (fun _ => 1) x
    exact ⟨(hne e).choose⟩
  · obtain ⟨e, he⟩ := hplace a
    obtain ⟨f, hf⟩ := hplace b
    exact key e a he (Sum.inr ⟨f, 0⟩) (hM.2 _ _) f rfl b hf

/-- **The loops of the terms.** If the graph is connected and trivalent with `n` loops, then so is
every open diagram that arises from it by attaching legs. -/
theorem hasLoopDegree_attach {n : ℕ} (hM : M.IsLoopGraph n) {m : M.E → ℕ} (h : M.HasLegs m) :
    (M.attach m h).HasLoopDegree n := by
  refine ⟨connected_attachGraph hM.1 h.1, ?_⟩
  change Fintype.card (M.V ⊕ Σ e : M.E, Fin (m e)) + 2 = Fintype.card (Σ e : M.E, Fin (m e)) + 2 * n
  rw [Fintype.card_sum, ← hM.2]
  ring

/-- The terms of the series that the graph stands for have `n` loops. -/
theorem loopComponent_term {n : ℕ} (hM : M.IsLoopGraph n) (m : M.E → ℕ) (l : ℕ) :
    loopComponent k l (M.term m) = if l = n then M.term m else 0 := by
  rw [term]
  split_ifs with h hl hl
  · rw [loopComponent_of, if_pos (hl ▸ hasLoopDegree_attach hM h)]
  · refine (loopComponent_of k l _).trans (if_neg fun h' => hl ?_)
    have h1 := h'.2
    have h2 := (hasLoopDegree_attach hM h).2
    omega
  · exact map_zero _
  · exact map_zero _

/-- **The loop degree of a marked diagram.** If the graph is connected and trivalent with `n` loops,
the series of open diagrams that it stands for is its own part of loop degree `n`, and its parts of
the other loop degrees are zero. -/
theorem loopPart_expand [Invertible (2 : k)] {n : ℕ} (hM : M.IsLoopGraph n)
    {x : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.asterisk)}
    (hx : ∀ d, GradedCompletion.component _ d x = (M.expand.1 d : OpenSpace k)) (l : ℕ) :
    loopPart k l x = if l = n then x else 0 := by
  refine GradedCompletion.ext fun d => ?_
  have h : GradedCompletion.component _ d (loopPart k l x) =
      if l = n then GradedCompletion.component _ d x else 0 := by
    rw [loopPart, GradedCompletion.component_mapL, hx, expand]
    simp only [map_sum, map_smul, loopComponent_term hM]
    split_ifs
    · rfl
    · simp
  rw [h]
  split_ifs
  · rfl
  · exact (map_zero _).symm

end Checks.MarkedLoops
