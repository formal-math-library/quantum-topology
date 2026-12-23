import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.Iso

/-!
# Evaluating the arcs of a flyped code

Lemmas that evaluate `Diagram.PD.flypeEdge` when the curve of the flype crosses two different
arcs, and a criterion for two darts to lie on one face.
-/

namespace Diagram.PD

/-- To show that two darts lie on one face it is enough that every function that is constant round
the faces takes one value at them. -/
theorem sameCycle_face_of_forall (D : PD) {a b : D.Dart}
    (h : ∀ F : D.Dart → ZMod 2, (∀ z, F (D.rot (D.edge z)) = F z) → F a = F b) :
    (D.rotPerm * D.edgePerm).SameCycle a b := by
  classical
  set σ := D.rotPerm * D.edgePerm
  have hF : ∀ z, (if σ.SameCycle a (D.rot (D.edge z)) then (1 : ZMod 2) else 0) =
      if σ.SameCycle a z then 1 else 0 := fun z => by
    have e : σ.SameCycle a (D.rot (D.edge z)) ↔ σ.SameCycle a z :=
      Equiv.Perm.sameCycle_apply_right (f := σ) (x := a) (y := z)
    simp only [e]
  have := h (fun z => if σ.SameCycle a z then (1 : ZMod 2) else 0) hF
  rw [if_pos (Equiv.Perm.SameCycle.refl σ a)] at this
  by_contra hb
  rw [if_neg hb] at this
  exact absurd this (by decide)

section FlypeEval

variable {D : PD} {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart} {b : Bool}

/-- The arcs after a new crossing has been put on two points of two different arcs. -/
theorem flypeInsert_of_ne (h₁₂ : y₂ ≠ y₁) (h : y₂ ≠ D.edge y₁) :
    D.flypeInsert j y₁ y₂ b (.inl y₁) = .inr (j + 3) ∧
    D.flypeInsert j y₁ y₂ b (.inl (D.edge y₁)) = .inr (j + 1) ∧
    D.flypeInsert j y₁ y₂ b (.inl y₂) = .inr j ∧
    D.flypeInsert j y₁ y₂ b (.inl (D.edge y₂)) = .inr (j + 2) ∧
    (∀ d, d ≠ y₁ → d ≠ D.edge y₁ → d ≠ y₂ → d ≠ D.edge y₂ →
      D.flypeInsert j y₁ y₂ b (.inl d) = .inl (D.edge d)) ∧
    D.flypeInsert j y₁ y₂ b (.inr (j + 3)) = .inl y₁ ∧
    D.flypeInsert j y₁ y₂ b (.inr (j + 1)) = .inl (D.edge y₁) ∧
    D.flypeInsert j y₁ y₂ b (.inr j) = .inl y₂ ∧
    D.flypeInsert j y₁ y₂ b (.inr (j + 2)) = .inl (D.edge y₂) := by
  have e₁ : D.edge y₁ ≠ y₁ := D.edge_ne _
  have e₂ : D.edge y₂ ≠ y₁ := fun e => h (by rw [← e, D.edge_edge])
  have e₃ : D.edge y₂ ≠ D.edge y₁ := fun e => h₁₂ (by
    have := congrArg D.edge e
    rwa [D.edge_edge, D.edge_edge] at this)
  have e₄ : D.edge y₂ ≠ y₂ := D.edge_ne _
  have k : ∀ j : ZMod 4, j + 1 ≠ j + 3 ∧ j ≠ j + 3 ∧ j ≠ j + 1 ∧ j + 2 ≠ j + 3 ∧ j + 2 ≠ j + 1 ∧
      j + 2 ≠ j := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k j
  refine ⟨?_, ?_, ?_, ?_, fun d d1 d2 d3 d4 => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [flypeInsert, *]

/-- The flyped arc from a dart off the old crossing that does not run across it. -/
theorem flypeEdge_eq_of_insert {d : D.Dart} (hd : d.1 ≠ c) {r : D.Dart ⊕ ZMod 4}
    (h : D.flypeInsert j y₁ y₂ b (.inl d) = r) (hr : D.flypeThrough c j y₁ y₂ b r = r) :
    D.flypeEdge c j y₁ y₂ b d = Sum.elim id (fun a => (c, a)) r := by
  rw [flypeEdge, if_neg hd, h, hr, hr]

/-- The flyped arc from a dart off the old crossing that runs once across it. -/
theorem flypeEdge_eq_of_across {d : D.Dart} (hd : d.1 ≠ c) {a : ZMod 4} {r : D.Dart ⊕ ZMod 4}
    (h : D.flypeInsert j y₁ y₂ b (.inl d) = .inl (c, a))
    (h' : D.flypeInsert j y₁ y₂ b (.inl (c, a + 2)) = r)
    (hr : D.flypeThrough c j y₁ y₂ b r = r) :
    D.flypeEdge c j y₁ y₂ b d = Sum.elim id (fun a => (c, a)) r := by
  have e : D.flypeThrough c j y₁ y₂ b (.inl (c, a)) = r := (if_pos rfl).trans h'
  rw [flypeEdge, if_neg hd, h, e, hr]

/-- The flyped arc from a dart of the new crossing that does not run across the old one. -/
theorem flypeEdge_new_eq_of_insert {a : ZMod 4} {r : D.Dart ⊕ ZMod 4}
    (h : D.flypeInsert j y₁ y₂ b (.inr a) = r) (hr : D.flypeThrough c j y₁ y₂ b r = r) :
    D.flypeEdge c j y₁ y₂ b (c, a) = Sum.elim id (fun a => (c, a)) r := by
  rw [flypeEdge, if_pos rfl, h, hr, hr]

/-- The flyped arc from a dart of the new crossing that runs once across the old one. -/
theorem flypeEdge_new_eq_of_across {a a' : ZMod 4} {r : D.Dart ⊕ ZMod 4}
    (h : D.flypeInsert j y₁ y₂ b (.inr a) = .inl (c, a'))
    (h' : D.flypeInsert j y₁ y₂ b (.inl (c, a' + 2)) = r)
    (hr : D.flypeThrough c j y₁ y₂ b r = r) :
    D.flypeEdge c j y₁ y₂ b (c, a) = Sum.elim id (fun a => (c, a)) r := by
  have e : D.flypeThrough c j y₁ y₂ b (.inl (c, a')) = r := (if_pos rfl).trans h'
  rw [flypeEdge, if_pos rfl, h, e, hr]

/-- A path that is not at the old crossing is not moved. -/
theorem flypeThrough_inl {d : D.Dart} (hd : d.1 ≠ c) :
    D.flypeThrough c j y₁ y₂ b (.inl d) = .inl d :=
  if_neg hd

/-- A path at the new crossing is not moved. -/
theorem flypeThrough_inr (a : ZMod 4) : D.flypeThrough c j y₁ y₂ b (.inr a) = .inr a := rfl

end FlypeEval

end Diagram.PD
