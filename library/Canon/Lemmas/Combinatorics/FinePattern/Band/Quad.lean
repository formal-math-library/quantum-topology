/-
The part of a strip between two rungs.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Ladder

/-!
# Between two rungs

Two rungs across the strip whose ends do not move back, and not both of which stay, are consecutive
rungs of a ladder, so the part strictly between them is open and connected, its closure is the
closed part, and no rung weakly to one side of both enters it.

## Main definitions and results

* `FinePattern.line`, `FinePattern.quad`: a rung and the part between two.
* `FinePattern.closure_quad`, `FinePattern.line_ne_of_mem_quad`.
-/

noncomputable section

open Set

namespace FinePattern

/-- The rung with the given ends, at a level. -/
def line (a : ℝ × ℝ) (s : ℝ) : ℝ := (1 - s) * a.1 + s * a.2

/-- The open part of the strip between two rungs. -/
def quad (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Ioo (0 : ℝ) 1 ∧ line a z.2 < z.1 ∧ z.1 < line b z.2}

/-- The closed part of the strip between two rungs. -/
def closedQuad (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ line a z.2 ≤ z.1 ∧ z.1 ≤ line b z.2}

theorem continuous_line (a : ℝ × ℝ) : Continuous (line a) := by
  unfold line
  fun_prop

@[simp] theorem line_zero (a : ℝ × ℝ) : line a 0 = a.1 := by simp [line]

@[simp] theorem line_one (a : ℝ × ℝ) : line a 1 = a.2 := by simp [line]

/-- Moving both ends moves the rung. -/
theorem line_add (a : ℝ × ℝ) (n s : ℝ) : line (a.1 + n, a.2 + n) s = line a s + n := by
  simp only [line]
  ring

/-- Ends further on give a rung further on. -/
theorem line_le {a b : ℝ × ℝ} (h : a.1 ≤ b.1 ∧ a.2 ≤ b.2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    line a s ≤ line b s :=
  add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.2 hs.2))
    (mul_le_mul_of_nonneg_left h.2 hs.1)

/-- A rung weakly to one side of both misses the part between. -/
theorem line_ne_of_mem_quad {a b e : ℝ × ℝ}
    (h : (e.1 ≤ a.1 ∧ e.2 ≤ a.2) ∨ (b.1 ≤ e.1 ∧ b.2 ≤ e.2)) {z : ℝ × ℝ} (hz : z ∈ quad a b) :
    line e z.2 ≠ z.1 := by
  obtain ⟨hs, h₁, h₂⟩ := hz
  rcases h with h | h
  · exact ((line_le h (Ioo_subset_Icc_self hs)).trans_lt h₁).ne
  · exact (h₂.trans_le (line_le h (Ioo_subset_Icc_self hs))).ne'

/-- The ladder of two rungs. -/
def Ladder.ofPair (a b : ℝ × ℝ) (h : a.1 ≤ b.1 ∧ a.2 ≤ b.2) (hlt : a.1 + a.2 < b.1 + b.2) :
    Ladder where
  lo k := if k ≤ 0 then a.1 + k else b.1 + (k - 1)
  hi k := if k ≤ 0 then a.2 + k else b.2 + (k - 1)
  lo_mono := monotone_int_of_le_succ fun k => by
    split_ifs with h₁ h₂ <;> push_cast
    · linarith
    · obtain rfl : k = 0 := by omega
      push_cast
      linarith [h.1]
    · omega
    · linarith
  hi_mono := monotone_int_of_le_succ fun k => by
    split_ifs with h₁ h₂ <;> push_cast
    · linarith
    · obtain rfl : k = 0 := by omega
      push_cast
      linarith [h.2]
    · omega
    · linarith
  lt_succ k := by
    split_ifs with h₁ h₂ <;> push_cast
    · linarith
    · obtain rfl : k = 0 := by omega
      push_cast
      linarith
    · omega
    · linarith

variable {a b : ℝ × ℝ} (h : a.1 ≤ b.1 ∧ a.2 ≤ b.2) (hlt : a.1 + a.2 < b.1 + b.2)

theorem Ladder.rung_ofPair (s : ℝ) :
    (Ladder.ofPair a b h hlt).rung 0 s = line a s ∧
      (Ladder.ofPair a b h hlt).rung (0 + 1) s = line b s := by
  simp [Ladder.rung, Ladder.ofPair, line]

/-- The part between is a zone. -/
theorem Ladder.zone_ofPair : (Ladder.ofPair a b h hlt).zone 0 = quad a b ∧
    (Ladder.ofPair a b h hlt).closedZone 0 = closedQuad a b := by
  refine ⟨?_, ?_⟩ <;> ext z <;>
    simp only [Ladder.zone, Ladder.closedZone, quad, closedQuad, mem_ofPred_eq,
      (Ladder.rung_ofPair h hlt z.2).1, (Ladder.rung_ofPair h hlt z.2).2]

theorem isOpen_quad : IsOpen (quad a b) := by
  simp only [quad, ofPred_and]
  exact (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt ((continuous_line a).comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst ((continuous_line b).comp continuous_snd)))

theorem quad_subset_strip : quad a b ⊆ univ ×ˢ Ioo (0 : ℝ) 1 := fun _ hz => ⟨trivial, hz.1⟩

include h hlt

theorem quad_nonempty : (quad a b).Nonempty :=
  (Ladder.zone_ofPair h hlt).1 ▸ (Ladder.ofPair a b h hlt).zone_nonempty 0

theorem isPreconnected_quad : IsPreconnected (quad a b) :=
  (Ladder.zone_ofPair h hlt).1 ▸ ((Ladder.ofPair a b h hlt).convex_zone 0).isPreconnected

theorem isCompact_closedQuad : IsCompact (closedQuad a b) :=
  (Ladder.zone_ofPair h hlt).2 ▸ (Ladder.ofPair a b h hlt).isCompact_closedZone 0

/-- **The closure of the part between.** -/
theorem closure_quad : closure (quad a b) = closedQuad a b :=
  (Ladder.zone_ofPair h hlt).1 ▸ (Ladder.zone_ofPair h hlt).2 ▸
    (Ladder.ofPair a b h hlt).closure_zone 0

/-- What the closed part has more: the rungs, the bottom and the top. -/
theorem closedQuad_diff_quad {z : ℝ × ℝ} (hz : z ∈ closedQuad a b \ quad a b) :
    z.2 ∈ Icc (0 : ℝ) 1 ∧ (z.1 = line a z.2 ∨ z.1 = line b z.2 ∨
      (z.2 = 0 ∧ z.1 ∈ Icc a.1 b.1) ∨ (z.2 = 1 ∧ z.1 ∈ Icc a.2 b.2)) := by
  rw [← (Ladder.zone_ofPair h hlt).1, ← (Ladder.zone_ofPair h hlt).2] at hz
  have := (Ladder.ofPair a b h hlt).closedZone_diff_zone 0 hz
  simp only [mem_ofPred_eq, (Ladder.rung_ofPair h hlt z.2).1,
    (Ladder.rung_ofPair h hlt z.2).2] at this
  simpa [Ladder.ofPair] using this

end FinePattern

end
