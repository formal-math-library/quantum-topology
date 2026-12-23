import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval

/-!
# Small diagrams for the parts of a series

Which small graphs are substantial or connected, and the projection onto the diagrams of a stable
condition, in one degree of a series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

namespace DiagramSpace

variable {k : Type u} [CommRing k] {C : Type} {P : Condition C}

/-- The projection of a stable condition on a strut. -/
theorem keep_strut (hP : P.Stable) (x y : C) [Decidable (P Empty (Fin 2) SmallDiagram.strut.graph
    ![x, y])] : keep k hP (strut k x y) =
      if P Empty (Fin 2) SmallDiagram.strut.graph ![x, y] then strut k x y else 0 := by
  classical
  refine (keep_of hP (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![x, y]).trans ?_
  by_cases h : P Empty (Fin 2) SmallDiagram.strut.graph ![x, y]
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]

/-- A strut is substantial for `T` unless both its colours lie in `T`. -/
theorem isSubstantial_strut_iff (T : Set C) (x y : C) :
    IsSubstantial T (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![x, y] ↔
      ¬ (x ∈ T ∧ y ∈ T) := by
  refine ⟨fun h => h (0 : Fin 2) (1 : Fin 2) rfl, fun h l l' hl => ?_⟩
  fin_cases l <;> fin_cases l'
  · exact absurd hl (SmallDiagram.strut.graph.pair_ne (Sum.inr (0 : Fin 2)))
  · exact h
  · exact fun hh => h ⟨hh.2, hh.1⟩
  · exact absurd hl (SmallDiagram.strut.graph.pair_ne (Sum.inr (1 : Fin 2)))

/-- The tripod has no strut. -/
theorem isSubstantial_tripod (T : Set C) (col : Fin 3 → C) : IsSubstantial T Diagram.tripod col :=
  fun _ _ h => absurd h Sum.inl_ne_inr

/-- The strut is connected. -/
theorem connected_strutGraph :
    Diagram.Connected (V := Empty) (L := Fin 2) SmallDiagram.strut.graph := by
  have h01 : Diagram.Linked (V := Empty) (L := Fin 2) SmallDiagram.strut.graph (Sum.inr 0)
      (Sum.inr 1) :=
    Diagram.linked_pair (V := Empty) (L := Fin 2) SmallDiagram.strut.graph (Sum.inr 0)
  have h0 : ∀ a : Empty ⊕ Fin 2, Diagram.Linked (V := Empty) (L := Fin 2)
      SmallDiagram.strut.graph (Sum.inr 0) a := by
    rintro (e | i)
    · exact e.elim
    · fin_cases i
      · exact Diagram.Linked.refl _ _
      · exact h01
  exact ⟨⟨Sum.inr 0⟩, fun a b => (h0 a).symm.trans (h0 b)⟩

/-- The tripod is connected. -/
theorem connected_tripodGraph : Diagram.tripod.Connected := by
  have h0 : ∀ a : Fin 1 ⊕ Fin 3, Diagram.tripod.Linked (Sum.inl 0) a := by
    rintro (v | i)
    · rw [Subsingleton.elim v 0]
      exact Diagram.Linked.refl _ _
    · exact Diagram.linked_pair Diagram.tripod (Sum.inl (0, i))
  exact ⟨⟨Sum.inl 0⟩, fun a b => (h0 a).symm.trans (h0 b)⟩

/-- The theta graph is connected. -/
theorem connected_thetaGraph : Diagram.theta.Connected := by
  have h01 : Diagram.theta.Linked (Sum.inl 0) (Sum.inl 1) :=
    Diagram.linked_pair Diagram.theta (Sum.inl (0, 0))
  have h0 : ∀ a : Fin 2 ⊕ Empty, Diagram.theta.Linked (Sum.inl 0) a := by
    rintro (v | e)
    · fin_cases v
      · exact Diagram.Linked.refl _ _
      · exact h01
    · exact e.elim
  exact ⟨⟨Sum.inl 0⟩, fun a b => (h0 a).symm.trans (h0 b)⟩

/-- In a disjoint union no chain of edges leaves a summand. -/
theorem linked_sum_side {V W L M : Type} (G : Diagram V L) (H : Diagram W M)
    {a b : (V ⊕ W) ⊕ (L ⊕ M)} (h : (G.sum H).Linked a b) :
    Sum.elim Sum.isLeft Sum.isLeft a = Sum.elim Sum.isLeft Sum.isLeft b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨x, rfl, rfl⟩ := hbc
    obtain ⟨y, rfl⟩ := (Diagram.sumEquiv V W L M).surjective x
    rcases y with y | y
    · rw [Diagram.sum_pair_inl, Diagram.vertexOf_sumEquiv_inl, Diagram.vertexOf_sumEquiv_inl]
      rcases Diagram.vertexOf y with v | l <;>
        rcases Diagram.vertexOf (G.pair y) with v' | l' <;> rfl
    · rw [Diagram.sum_pair_inr, Diagram.vertexOf_sumEquiv_inr, Diagram.vertexOf_sumEquiv_inr]
      rcases Diagram.vertexOf y with v | l <;>
        rcases Diagram.vertexOf (H.pair y) with v' | l' <;> rfl

/-- Two graphs side by side, each with a leg, are not connected. -/
theorem not_connected_sum_of_legs {V W L M : Type} (G : Diagram V L) (H : Diagram W M) (l : L)
    (m : M) : ¬ (G.sum H).Connected := fun h => by
  have := linked_sum_side G H (h.2 (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr m)))
  simp at this

end DiagramSpace

namespace JacobiSeries

variable {k : Type u} [CommRing k] {C : Type} {P : DiagramSpace.Condition C}

/-- A projection of series on the series of a homogeneous element. -/
theorem component_mapL_keep (hP : P.Stable) (n d : ℕ) (a : DiagramSpace.degreePart k C n) :
    GradedCompletion.component _ d
        (GradedCompletion.mapL (DiagramSpace.keep k hP) (DiagramSpace.keep_mem_degreePart hP)
          (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k C) n a)) =
      if d = n then DiagramSpace.keep k hP a else 0 := by
  rw [GradedCompletion.component_mapL, GradedCompletion.component_ofHomogeneous]
  split_ifs <;> simp

end JacobiSeries

end FiniteTypeFoundations

end
