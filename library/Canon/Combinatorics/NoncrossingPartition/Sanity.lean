import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Bounds.Basic

/-!
# Tests for noncrossing partitions

The two examples of Brady and McCammond on eight points, the crossing partition of four points
as the only one, the extreme partitions, and meets.
-/

namespace NoncrossingPartitionSanity

/-- A partition given by a labelling of the points by blocks is noncrossing exactly when no two
labels interlace. -/
theorem isNoncrossing_ker_iff {n : ℕ} (f : Fin n → ℕ) :
    (Setoid.ker f).IsNoncrossing ↔
      ∀ a b c d : Fin n, a < b → b < c → c < d → f a = f c → f b = f d → f a = f b :=
  Iff.rfl

/-- The source's noncrossing example on eight points, blocks 145, 23, 68 and 7. -/
theorem isNoncrossing_example :
    (Setoid.ker (![0, 1, 1, 0, 0, 2, 3, 2] : Fin 8 → ℕ)).IsNoncrossing := by
  rw [isNoncrossing_ker_iff]
  decide

/-- The source's crossing example on eight points, blocks 146, 23, 58 and 7. -/
theorem not_isNoncrossing_example :
    ¬ (Setoid.ker (![0, 1, 1, 0, 2, 0, 3, 2] : Fin 8 → ℕ)).IsNoncrossing := by
  rw [isNoncrossing_ker_iff]
  decide

/-- The partition of four points into the two diagonals is crossing. -/
theorem not_isNoncrossing_diagonals :
    ¬ (Setoid.ker (![0, 1, 0, 1] : Fin 4 → ℕ)).IsNoncrossing := by
  rw [isNoncrossing_ker_iff]
  decide

/-- Nested blocks do not cross. -/
theorem isNoncrossing_nested :
    (Setoid.ker (![0, 1, 1, 0] : Fin 4 → ℕ)).IsNoncrossing := by
  rw [isNoncrossing_ker_iff]
  decide

/-- On at most three points every partition is noncrossing. -/
theorem isNoncrossing_of_le_three {n : ℕ} (hn : n ≤ 3) (r : Setoid (Fin n)) :
    r.IsNoncrossing := by
  intro a b c d hab hbc hcd
  omega

/-- On four points the partition into the two diagonals is the only crossing one. -/
theorem eq_diagonals_of_not_isNoncrossing (r : Setoid (Fin 4)) (h : ¬ r.IsNoncrossing) :
    r = Setoid.ker (![0, 1, 0, 1] : Fin 4 → ℕ) := by
  simp only [Setoid.IsNoncrossing, not_forall] at h
  obtain ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by omega
  have h20 := r.symm hac
  have h31 := r.symm hbd
  ext x y
  rw [Setoid.ker_def]
  fin_cases x <;> fin_cases y <;> simp <;>
    first
    | exact r.refl _
    | assumption
    | exact fun e => hne (by
        first
        | exact e
        | exact r.symm e
        | exact r.trans e h31
        | exact r.trans (r.symm e) h31
        | exact r.trans hac e
        | exact r.trans hac (r.symm e)
        | exact r.trans (r.trans hac e) h31
        | exact r.trans (r.trans hac (r.symm e)) h31)

/-- The crossing partition of four points is not among the noncrossing partitions. -/
theorem diagonals_not_mem :
    ¬ ∃ p : NoncrossingPartition 4, p.1 = Setoid.ker (![0, 1, 0, 1] : Fin 4 → ℕ) :=
  fun ⟨p, hp⟩ => not_isNoncrossing_diagonals (hp ▸ p.2)

/-- The partition into singletons and the partition with one block are noncrossing. -/
theorem isNoncrossing_bot_top (n : ℕ) :
    (⊥ : Setoid (Fin n)).IsNoncrossing ∧ (⊤ : Setoid (Fin n)).IsNoncrossing := by
  refine ⟨fun a b c d hab hbc hcd hac _ => absurd hac ?_, fun a b c d _ _ _ _ _ => trivial⟩
  intro h
  exact (hab.trans hbc).ne h

/-- The order is refinement: singletons refine everything and everything refines one block. -/
theorem bot_le_le_top {n : ℕ} (p : NoncrossingPartition n) :
    (⟨⊥, (isNoncrossing_bot_top n).1⟩ : NoncrossingPartition n) ≤ p ∧
      p ≤ ⟨⊤, (isNoncrossing_bot_top n).2⟩ :=
  ⟨show ⊥ ≤ p.1 from bot_le, show p.1 ≤ ⊤ from le_top⟩

/-- Two noncrossing partitions have a meet, their common refinement. -/
theorem exists_isGLB {n : ℕ} (p q : NoncrossingPartition n) : ∃ m, IsGLB {p, q} m := by
  have h : (p.1 ⊓ q.1).IsNoncrossing := fun a b c d hab hbc hcd hac hbd =>
    ⟨p.2 a b c d hab hbc hcd hac.1 hbd.1, q.2 a b c d hab hbc hcd hac.2 hbd.2⟩
  refine ⟨⟨_, h⟩, ?_, fun x hx => ?_⟩
  · rintro x (rfl | rfl)
    · exact Subtype.coe_le_coe.1 inf_le_left
    · exact Subtype.coe_le_coe.1 inf_le_right
  · exact show x.1 ≤ p.1 ⊓ q.1 from le_inf (hx (by simp)) (hx (by simp))

end NoncrossingPartitionSanity
