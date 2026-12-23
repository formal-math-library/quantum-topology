/-
The summands of a connected diagram code are connected.
-/
import Canon.Lemmas.Diagram.ConnectSumSplit

/-!
# Summands of connected diagram codes

* `Diagram.PD.IsConnected.of_connectSum`: if a connected sum of two codes is connected, so are both
  codes.
-/

namespace Diagram

namespace PD

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- A code without circles free of crossings is connected if its crossings are the images of those
of a connected code under a map that carries the ends of each arc to crossings joined by arcs. -/
theorem IsConnected.of_map {D S : PD} (hS : S.IsConnected) (x₀ : S.Crossing) (hl : D.loops = 0)
    (π : S.Crossing → D.Crossing) (hπ : Function.Surjective π)
    (h : ∀ d : S.Dart, Relation.ReflTransGen D.Adj (π d.1) (π (S.edge d).1)) : D.IsConnected := by
  have hr : ∀ x, Relation.ReflTransGen D.Adj (π x₀) (π x) := fun x => by
    induction (hS.loops_eq_zero_and_reflTransGen x₀).2 x with
    | refl => exact .refl
    | @tail y _ _ hy ih =>
      obtain ⟨i, rfl⟩ := hy
      exact ih.trans (h (y, i))
  refine D.isConnected_iff_numPieces_add_loops.2 ?_
  rw [hl, D.numPieces_eq_one_of_reachable (π x₀).pos fun c c' => ?_]
  obtain ⟨x, rfl⟩ := hπ c
  obtain ⟨y, rfl⟩ := hπ c'
  exact (D.reflTransGen_adj_symm (hr x)).trans (hr y)

/-- If a connected sum of two codes is connected, so are both codes. -/
theorem IsConnected.of_connectSum (h : (D₁.connectSum a D₂ b).IsConnected) :
    D₁.IsConnected ∧ D₂.IsConnected := by
  have hl : D₁.loops + D₂.loops = 0 := (h.loops_eq_zero_and_reflTransGen (sumInl a b a).1).1
  have adj : ∀ (D : PD) (d : D.Dart), Relation.ReflTransGen D.Adj d.1 (D.edge d).1 := fun D d =>
    .single ⟨d.2, rfl⟩
  constructor
  · obtain ⟨π, hL, hR⟩ : ∃ π : (D₁.connectSum a D₂ b).Crossing → D₁.Crossing,
        (∀ d, π (sumInl a b d).1 = d.1) ∧ ∀ d, π (sumInr a b d).1 = a.1 :=
      ⟨Fin.addCases id fun _ => a.1, fun d => Fin.addCases_left d.1,
        fun d => Fin.addCases_right d.1⟩
    refine h.of_map (sumInl a b a).1 (by omega) π (fun c => ⟨_, hL (c, 0)⟩) fun d => ?_
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_sumInl_or_sumInr d
    · by_cases h1 : d = a
      · rw [h1, connectSum_edge_sumInl_self, hL, hR]
      by_cases h2 : d = D₁.edge a
      · rw [h2, connectSum_edge_sumInl_edge, hL, hR]
        exact D₁.reflTransGen_adj_symm (adj D₁ a)
      rw [connectSum_edge_sumInl_of_ne h1 h2, hL, hL]
      exact adj D₁ d
    · by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, hL, hR]
        exact adj D₁ a
      by_cases h2 : d = D₂.edge b
      · rw [h2, connectSum_edge_sumInr_edge, hL, hR]
      rw [connectSum_edge_sumInr_of_ne h1 h2, hR, hR]
  · obtain ⟨π, hL, hR⟩ : ∃ π : (D₁.connectSum a D₂ b).Crossing → D₂.Crossing,
        (∀ d, π (sumInl a b d).1 = b.1) ∧ ∀ d, π (sumInr a b d).1 = d.1 :=
      ⟨Fin.addCases (fun _ => b.1) id, fun d => Fin.addCases_left d.1,
        fun d => Fin.addCases_right d.1⟩
    refine h.of_map (sumInl a b a).1 (by omega) π (fun c => ⟨_, hR (c, 0)⟩) fun d => ?_
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_sumInl_or_sumInr d
    · by_cases h1 : d = a
      · rw [h1, connectSum_edge_sumInl_self, hL, hR]
        exact adj D₂ b
      by_cases h2 : d = D₁.edge a
      · rw [h2, connectSum_edge_sumInl_edge, hL, hR]
      rw [connectSum_edge_sumInl_of_ne h1 h2, hL, hL]
    · by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, hL, hR]
      by_cases h2 : d = D₂.edge b
      · rw [h2, connectSum_edge_sumInr_edge, hL, hR]
        exact D₂.reflTransGen_adj_symm (adj D₂ b)
      rw [connectSum_edge_sumInr_of_ne h1 h2, hR, hR]
      exact adj D₂ d

end PD

end Diagram
