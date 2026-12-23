/-
Tests for sign assignments of link diagrams.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.SignAssignment
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.SignAssignment
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for sign assignments

The constant assignment belongs to an alternating diagram and to no other; the assignments of a
connected diagram are two opposite ones, computed for the unknot with one crossing, the Hopf link,
two overlapping circles, two circles over a third component, the unknot with two crossings and
the trefoil; a diagram without crossings
has one assignment, and changing a crossing reverses the sign there.
-/

namespace Diagram

namespace PD

namespace SignAssignmentSanity

open Diagram.Example

/-- The constant function `1` is a sign assignment exactly on an alternating diagram. -/
theorem isSignAssignment_one_iff (D : PD) : D.IsSignAssignment (fun _ => 1) ↔ D.IsAlternating := by
  refine forall_congr' fun d => ?_
  cases h : D.isOver d <;> cases h' : D.isOver (D.edge d) <;> simp

/-- The opposite of a sign assignment is a sign assignment. -/
theorem isSignAssignment_neg (D : PD) (s : D.Crossing → ℤˣ) (h : D.IsSignAssignment s) :
    D.IsSignAssignment (-s) := fun d => by
  rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
  exact h d

/-- Every diagram has a sign assignment. -/
theorem exists_isSignAssignment (D : PD) : ∃ s, D.IsSignAssignment s :=
  D.isPlanar.exists_signs

/-- A connected diagram has two sign assignments, opposite to each other. -/
theorem eq_or_eq_neg_of_numPieces_eq_one (D : PD) (hD : D.numPieces = 1)
    (s s' : D.Crossing → ℤˣ) (hs : D.IsSignAssignment s) (hs' : D.IsSignAssignment s') :
    s' = s ∨ s' = -s := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : D.Crossing, ∀ c, c ∈ D.ball c₀ D.numCrossings := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hD
    have hne : (Finset.univ.image fun c => D.ball c D.numCrossings).Nonempty :=
      hB ▸ Finset.singleton_nonempty B
    obtain ⟨c₀, -⟩ := Finset.image_nonempty.1 hne
    have hself : ∀ (c : D.Crossing) (k : ℕ), c ∈ D.ball c k := fun c k => by
      induction k with
      | zero => simp [ball]
      | succ k ih => exact Finset.mem_union_left _ ih
    refine ⟨c₀, fun c => ?_⟩
    have h₁ := Finset.mem_image_of_mem (fun c => D.ball c D.numCrossings) (Finset.mem_univ c)
    have h₀ := Finset.mem_image_of_mem (fun c => D.ball c D.numCrossings) (Finset.mem_univ c₀)
    rw [hB, Finset.mem_singleton] at h₁ h₀
    rw [h₀, ← h₁]
    exact hself c _
  have hball : ∀ (k : ℕ) (c : D.Crossing), c ∈ D.ball c₀ k → s c * s' c = s c₀ * s' c₀ := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [ball, Finset.mem_singleton] at hc
      rw [hc]
    | succ k ih =>
      intro c hc
      rw [ball, Finset.mem_union] at hc
      rcases hc with hc | hc
      · exact ih c hc
      · obtain ⟨c', hc', hc⟩ := Finset.mem_biUnion.1 hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        exact (signs_mul_edge hs hs' (c', i)).trans (ih c' hc')
  rcases Int.units_eq_one_or (s c₀ * s' c₀) with h | h
  · refine Or.inl (funext fun c => ?_)
    have hc := (hball _ c (hc₀ c)).trans h
    rcases Int.units_eq_one_or (s c) with a | a <;> rcases Int.units_eq_one_or (s' c) with b | b <;>
      simp_all
  · refine Or.inr (funext fun c => ?_)
    have hc := (hball _ c (hc₀ c)).trans h
    rcases Int.units_eq_one_or (s c) with a | a <;> rcases Int.units_eq_one_or (s' c) with b | b <;>
      simp_all

/-- Changing a crossing and reversing the sign there gives a sign assignment of the changed
diagram. -/
theorem isSignAssignment_crossingChange (D : PD) (c : D.Crossing) (s : D.Crossing → ℤˣ)
    (h : D.IsSignAssignment s) :
    (D.crossingChange c).IsSignAssignment (Function.update s c (-s c)) := fun (d : D.Dart) => by
  have hd := h d
  change Function.update s c (-s c) d.1 * Function.update s c (-s c) (D.edge d).1 =
    if (if d.1 = c then !D.isOver d else D.isOver d) =
      (if (D.edge d).1 = c then !D.isOver (D.edge d) else D.isOver (D.edge d)) then -1 else 1
  by_cases h1 : d.1 = c <;> by_cases h2 : (D.edge d).1 = c <;>
    simp only [h1, h2, Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne,
      if_true, if_false] at hd ⊢
  · rw [neg_mul_neg, hd]
    cases D.isOver d <;> cases D.isOver (D.edge d) <;> rfl
  · rw [neg_mul, hd]
    cases D.isOver d <;> cases D.isOver (D.edge d) <;> rfl
  · rw [mul_neg, hd]
    cases D.isOver d <;> cases D.isOver (D.edge d) <;> rfl
  · exact hd

/-- A diagram without crossings has the empty assignment. -/
theorem isSignAssignment_unlink (k : ℕ) (s : (unlink k).Crossing → ℤˣ) :
    (unlink k).IsSignAssignment s := fun d => d.1.elim0

/-- Both signs at the crossing of the kink are assignments: its two loops run from over to
under. -/
theorem isSignAssignment_kink : ∀ s : kink.Crossing → ℤˣ, kink.IsSignAssignment s := by decide

/-- The assignments of the Hopf link give its two crossings equal signs. -/
theorem isSignAssignment_hopf :
    ∀ s : hopf.Crossing → ℤˣ, hopf.IsSignAssignment s ↔ s (0 : Fin 2) = s (1 : Fin 2) := by decide

/-- The unknot with two crossings, over at both, is not alternating: the assignments give its two
crossings opposite signs. -/
theorem isSignAssignment_twoCrossingUnknot :
    ∀ s : twoCrossingUnknot.Crossing → ℤˣ,
      twoCrossingUnknot.IsSignAssignment s ↔ s (0 : Fin 2) = -s (1 : Fin 2) := by decide

/-- On two overlapping circles, one above the other, the signs are opposite. -/
theorem isSignAssignment_hopf_crossingChange :
    ∀ s : (hopf.crossingChange (0 : Fin 2)).Crossing → ℤˣ,
      (hopf.crossingChange (0 : Fin 2)).IsSignAssignment s ↔ s (0 : Fin 2) = -s (1 : Fin 2) := by
  decide

/-- The trefoil is alternating: its assignments are the two constant ones. -/
theorem isSignAssignment_trefoil :
    ∀ s : trefoilLeft.Crossing → ℤˣ, trefoilLeft.IsSignAssignment s ↔
      s (0 : Fin 3) = s (1 : Fin 3) ∧ s (1 : Fin 3) = s (2 : Fin 3) := by decide

/-- The edge map of two circles lying over a third component. -/
def twoCirclesOverEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 1) => (1, 1) | (1, 1) => (0, 1) | (0, 3) => (1, 3) | (1, 3) => (0, 3)
  | (2, 1) => (3, 1) | (3, 1) => (2, 1) | (2, 3) => (3, 3) | (3, 3) => (2, 3)
  | (0, 0) => (1, 2) | (1, 2) => (0, 0) | (1, 0) => (2, 2) | (2, 2) => (1, 0)
  | (2, 0) => (3, 2) | (3, 2) => (2, 0) | (3, 0) => (0, 2) | (0, 2) => (3, 0)

instance : Fact (IsPlanarPairing twoCirclesOverEdge) := ⟨by decide⟩

/-- Two circles lying over a third component, with four crossings. -/
def twoCirclesOver : PD :=
  { numCrossings := 4
    edge := twoCirclesOverEdge
    isOver := PD.overOfOdd (fun _ => true)
    isOver_rot := PD.overOfOdd_rot _
    loops := 0 }

/-- Along the lowest component an arc that is under at both ends also changes the sign. -/
theorem isSignAssignment_twoCirclesOver :
    ∀ s : twoCirclesOver.Crossing → ℤˣ, twoCirclesOver.IsSignAssignment s ↔
      s (1 : Fin 4) = -s (0 : Fin 4) ∧ s (2 : Fin 4) = s (0 : Fin 4) ∧
        s (3 : Fin 4) = -s (0 : Fin 4) := by
  decide

end SignAssignmentSanity

end PD

end Diagram
