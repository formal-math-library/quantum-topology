/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc
import Mathlib.Analysis.Complex.Basic

/-!
# The layout of coupons and arcs in a drawn book

Coupons lie side by side on the page at the time `0` of a drawn closed braid, as rectangles of
half height `1 / 8`, and arcs follow the strands from coupon to coupon as square tubes of half
side `1 / 8`.  A point of the drawn book is a point of the picture plane at a time, counted in
turns.  The thin set replaces each box of a coupon by a chamfered one and each square by a round
disc of radius `1 / 20`; it is what is left out of the book cut along the rectangles once the
hole lines of the arcs are opened.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout`: coupons and arcs on the slots of a word.
* `FieldTheoryResults.CutExterior.strandAt`: the place of a drawn strand at a time.
* `FieldTheoryResults.CutExterior.Layout.fullSet`, `thinSet`: boxes and square tubes, and their thin form.
* `FieldTheoryResults.CutExterior.Layout.linkSqueeze`, `linkPage`: the page without discs about the link.

## Main results

* `FieldTheoryResults.CutExterior.one_le_norm_strandAt_sub`: the strands keep the distance `1`.
* `FieldTheoryResults.CutExterior.continuous_strandAt`, `strandAt_add_one`, `strandAt_of_still`.
-/

open Set Complex
open FieldTheoryResults.SurgeryHQFT (drawnPoint)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-! ### The drawn strands -/

/-- The point of the picture plane where the strand from the slot `k` is at the time `T`, counted
in turns. -/
def strandAt (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) : ℂ :=
  drawnPoint w k (2 * Real.pi * T)

theorem strandAt_eq (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) :
    strandAt w k T =
      Braid.strand w ((Braid.strandPerm w ^ ⌊T⌋) k) (w.length * (2 * Int.fract T - 1 / 2)) := by
  rw [strandAt, drawnPoint, mul_div_cancel_left₀ T (by positivity : (2 * Real.pi) ≠ 0)]

/-- During a turn, its ends included, one formula serves. -/
theorem strandAt_of_mem (w : List (Fin (n - 1) × Bool)) (k : Fin n) {j : ℤ} {T : ℝ}
    (hT : T ∈ Icc (j : ℝ) (j + 1)) :
    strandAt w k T =
      Braid.strand w ((Braid.strandPerm w ^ j) k) (w.length * (2 * (T - j) - 1 / 2)) := by
  have hL : (0 : ℝ) ≤ w.length := by positivity
  rcases hT.2.lt_or_eq with h | rfl
  · rw [strandAt_eq, Int.floor_eq_iff.2 ⟨hT.1, h⟩, ← Int.self_sub_floor,
      Int.floor_eq_iff.2 ⟨hT.1, h⟩]
  · rw [strandAt_eq, show ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast,
      Int.fract_intCast, Braid.strand_of_nonpos w _ (by linarith),
      Braid.strand_of_length_le w _ (by push_cast; linarith), add_comm j 1, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]

theorem strandAt_add_one (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) :
    strandAt w k (T + 1) = strandAt w (Braid.strandPerm w k) T := by
  rw [strandAt_eq, strandAt_eq, Int.floor_add_one, Int.fract_add_one, zpow_add, zpow_one,
    Equiv.Perm.mul_apply]

theorem strandAt_add_int (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) (j : ℤ) :
    strandAt w k (T + j) = strandAt w ((Braid.strandPerm w ^ j) k) T := by
  rw [strandAt_eq, strandAt_eq, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add,
    Equiv.Perm.mul_apply]

/-- About the time of the coupons the strands stand still. -/
theorem strandAt_of_still (w : List (Fin (n - 1) × Bool)) (k : Fin n) {j : ℤ} {T : ℝ}
    (hT : |T - j| ≤ 1 / 4) : strandAt w k T = ((Braid.strandPerm w ^ j) k : ℕ) := by
  have hL : (0 : ℝ) ≤ w.length := by positivity
  obtain ⟨h₁, h₂⟩ := abs_le.1 hT
  rcases le_total (j : ℝ) T with h | h
  · rw [strandAt_of_mem w k ⟨h, by linarith⟩, Braid.strand_of_nonpos]
    nlinarith
  · have hmem : T ∈ Icc ((j - 1 : ℤ) : ℝ) ((j - 1 : ℤ) + 1) := by
      constructor <;> push_cast <;> linarith
    rw [strandAt_of_mem w k hmem, Braid.strand_of_length_le, ← Equiv.Perm.mul_apply,
      mul_zpow_sub_one]
    · push_cast
      nlinarith
where
  mul_zpow_sub_one {j : ℤ} : Braid.strandPerm w * Braid.strandPerm w ^ (j - 1) =
      Braid.strandPerm w ^ j := by
    rw [← zpow_one_add, add_sub_cancel]

theorem continuous_strandAt (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Continuous (strandAt w k) := by
  have hlf : LocallyFinite fun j : ℤ => Icc (j : ℝ) (j + 1) := by
    intro T
    refine ⟨Ioo (T - 1) (T + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊T⌋ - 2) (⌊T⌋ + 2)).subset fun j ⟨U, ⟨hU₁, hU₂⟩, hU₃, hU₄⟩ => ⟨?_, ?_⟩⟩
    · have h := Int.floor_le T
      exact_mod_cast show ((⌊T⌋ : ℝ) - 2) ≤ j by linarith
    · have h := Int.lt_floor_add_one T
      exact_mod_cast show (j : ℝ) ≤ (⌊T⌋ : ℝ) + 2 by linarith
  refine hlf.continuous ?_ (fun j => isClosed_Icc) fun j => ?_
  · exact eq_univ_of_forall fun T => mem_iUnion.2
      ⟨⌊T⌋, Int.floor_le T, (Int.lt_floor_add_one T).le⟩
  · refine ContinuousOn.congr ?_ fun T hT => strandAt_of_mem w k hT
    exact ((Braid.contDiff_strand w _).continuous.comp (by fun_prop)).continuousOn

/-- **The drawn strands keep the distance `1`.** -/
theorem one_le_norm_strandAt_sub (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} (h : k ≠ k')
    (T : ℝ) : 1 ≤ ‖strandAt w k T - strandAt w k' T‖ := by
  rw [strandAt_eq, strandAt_eq]
  exact FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_strand_sub w
    (fun e => h ((Braid.strandPerm w ^ ⌊T⌋).injective e)) _

theorem strandAt_re_mem (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) :
    0 ≤ (strandAt w k T).re ∧ (strandAt w k T).re ≤ (n : ℝ) - 1 :=
  Braid.strand_re_mem w _ _

theorem abs_im_strandAt_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) (T : ℝ) :
    |(strandAt w k T).im| ≤ 1 / 2 :=
  Braid.strand_abs_im_le w _ _

/-- The distance of a time from the times of the coupons. -/
def timeDist (T : ℝ) : ℝ :=
  |T - round T|

theorem timeDist_le_abs (T : ℝ) (j : ℤ) : timeDist T ≤ |T - j| :=
  round_le T j

theorem timeDist_add_one (T : ℝ) : timeDist (T + 1) = timeDist T := by
  rw [timeDist, timeDist, round_add_one]
  push_cast
  ring_nf

theorem timeDist_le_iff {T δ : ℝ} : timeDist T ≤ δ ↔ ∃ j : ℤ, |T - j| ≤ δ :=
  ⟨fun h => ⟨round T, h⟩, fun ⟨j, hj⟩ => (timeDist_le_abs T j).trans hj⟩

/-! ### Layouts -/

/-- Coupons side by side on the slots of a word, with an arc from each input that follows the
strand for a number of turns until it comes back to an input. -/
structure Layout (w : List (Fin (n - 1) × Bool)) where
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The first slot of a coupon. -/
  first : Fin coupons → ℕ
  /-- The number of inputs of a coupon. -/
  size : Fin coupons → ℕ
  size_pos : ∀ c, 0 < size c
  first_add_le : ∀ c, first c + size c ≤ n
  apart : ∀ c c', c ≠ c' → first c + size c ≤ first c' ∨ first c' + size c' ≤ first c
  /-- The input at which the arc from an input ends. -/
  next : Equiv.Perm ((c : Fin coupons) × Fin (size c))
  /-- The number of turns of an arc. -/
  turns : (c : Fin coupons) × Fin (size c) → ℕ
  turns_pos : ∀ a, 0 < turns a
  turns_end : ∀ a : (c : Fin coupons) × Fin (size c), ((Braid.strandPerm w ^ turns a)
    ⟨first a.1 + a.2, (Nat.add_lt_add_left a.2.isLt _).trans_le (first_add_le a.1)⟩ : ℕ) =
      first (next a).1 + (next a).2
  turns_between : ∀ (a : (c : Fin coupons) × Fin (size c)) i, 0 < i → i < turns a →
    ∀ a' : (c : Fin coupons) × Fin (size c), ((Braid.strandPerm w ^ i)
      ⟨first a.1 + a.2, (Nat.add_lt_add_left a.2.isLt _).trans_le (first_add_le a.1)⟩ : ℕ) ≠
        first a'.1 + a'.2

/-- The square of half side `δ` about `0`. -/
def square (δ : ℝ) : Set ℂ :=
  Icc (-δ) δ ×ℂ Icc (-δ) δ

/-- The point of the boundary of the square of half side `1 / 8` in the direction of `o`. -/
def squared (o : ℂ) : ℂ :=
  (1 / (8 * max |o.re| |o.im|)) • o

namespace Layout

variable (L : Layout w)

/-- An arc, named by the input at which it starts. -/
abbrev Arc : Type :=
  (c : Fin L.coupons) × Fin (L.size c)

/-- The slot at which an arc starts. -/
def slot (a : L.Arc) : Fin n :=
  ⟨L.first a.1 + a.2, (Nat.add_lt_add_left a.2.isLt _).trans_le (L.first_add_le a.1)⟩

theorem slot_injective : Function.Injective L.slot := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ e
  have e' : L.first c + i = L.first c' + i' := congrArg Fin.val e
  rcases eq_or_ne c c' with rfl | hc
  · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext (by omega)
  · have := i.isLt
    have := i'.isLt
    rcases L.apart c c' hc with h | h <;> omega

theorem slot_turns (a : L.Arc) :
    (Braid.strandPerm w ^ L.turns a) (L.slot a) = L.slot (L.next a) :=
  Fin.ext (L.turns_end a)

theorem slot_between (a : L.Arc) {i : ℕ} (h₀ : 0 < i) (h₁ : i < L.turns a) (a' : L.Arc) :
    (Braid.strandPerm w ^ i) (L.slot a) ≠ L.slot a' :=
  fun e => L.turns_between a i h₀ h₁ a' (congrArg Fin.val e)

/-- The slots through which arcs pass. -/
def arcSlots : Set (Fin n) :=
  {k | ∃ a, ∃ i < L.turns a, (Braid.strandPerm w ^ i) (L.slot a) = k}

theorem slot_mem_arcSlots (a : L.Arc) : L.slot a ∈ L.arcSlots :=
  ⟨a, 0, L.turns_pos a, rfl⟩

/-- A slot is passed by one arc, in one turn. -/
theorem chain_unique {a a' : L.Arc} {i i' : ℕ} (hi : i < L.turns a) (hi' : i' < L.turns a')
    (e : (Braid.strandPerm w ^ i) (L.slot a) = (Braid.strandPerm w ^ i') (L.slot a')) :
    a = a' ∧ i = i' := by
  wlog h : i ≤ i' generalizing a a' i i'
  · exact (this hi' hi e.symm (le_of_not_ge h)).imp Eq.symm Eq.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Equiv.Perm.mul_apply] at e
  have e' := (Braid.strandPerm w ^ i).injective e
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨L.slot_injective e', rfl⟩
  · exact absurd e'.symm (L.slot_between a' hd (by omega) a)

/-- The arcs pass on to slots of arcs. -/
theorem strandPerm_mem_arcSlots_iff (k : Fin n) :
    Braid.strandPerm w k ∈ L.arcSlots ↔ k ∈ L.arcSlots := by
  constructor
  · rintro ⟨a, i, hi, e⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · obtain ⟨b, rfl⟩ : ∃ b, L.next b = a := L.next.surjective a
      have h := L.slot_turns b
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (L.turns_pos b)
      rw [hm, pow_succ', Equiv.Perm.mul_apply] at h
      exact ⟨b, m, by omega, (Braid.strandPerm w).injective (h.trans e)⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi₀
      rw [pow_succ', Equiv.Perm.mul_apply] at e
      exact ⟨a, m, by omega, (Braid.strandPerm w).injective e⟩
  · rintro ⟨a, i, hi, rfl⟩
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
    · exact ⟨a, i + 1, h, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · refine ⟨L.next a, 0, L.turns_pos _, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show i + 1 = L.turns a from h, L.slot_turns]
      rfl

theorem zpow_mem_arcSlots_iff (j : ℤ) (k : Fin n) :
    (Braid.strandPerm w ^ j) k ∈ L.arcSlots ↔ k ∈ L.arcSlots := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      L.strandPerm_mem_arcSlots_iff, ih]
  | pred i ih =>
    rw [← L.strandPerm_mem_arcSlots_iff, ← Equiv.Perm.mul_apply, ← zpow_one_add,
      add_sub_cancel, ih]

/-- The rectangle of a coupon. -/
def rect (c : Fin L.coupons) : Set ℂ :=
  Icc ((L.first c : ℝ) - 3 / 8) ((L.first c : ℝ) + L.size c - 5 / 8) ×ℂ Icc (-(1 / 8)) (1 / 8)

/-- The open rectangle of a coupon. -/
def openRect (c : Fin L.coupons) : Set ℂ :=
  Ioo ((L.first c : ℝ) - 3 / 8) ((L.first c : ℝ) + L.size c - 5 / 8) ×ℂ Ioo (-(1 / 8)) (1 / 8)

/-- The height of the chamfered box of a coupon over a point, as a part of `1 / 8`: it rises from
`0` on the sides of the rectangle to `1` at the distance `1 / 32` from them. -/
def ramp (c : Fin L.coupons) (q : ℂ) : ℝ :=
  max 0 (min 1 (32 * min (min (q.re - ((L.first c : ℝ) - 3 / 8))
    ((L.first c : ℝ) + L.size c - 5 / 8 - q.re)) (min (1 / 8 - q.im) (1 / 8 + q.im))))

/-- The boxes of the coupons and the square tubes of the arcs. -/
def fullSet : Set (ℂ × ℝ) :=
  {x | (∃ c, x.1 ∈ L.rect c ∧ timeDist x.2 ≤ 1 / 8) ∨
    ∃ k ∈ L.arcSlots, x.1 - strandAt w k x.2 ∈ square (1 / 8)}

/-- The chamfered boxes of the coupons and the round tubes of the arcs. -/
def thinSet : Set (ℂ × ℝ) :=
  {x | (∃ c, x.1 ∈ L.rect c ∧ timeDist x.2 ≤ 1 / 8 * L.ramp c x.1) ∨
    ∃ k ∈ L.arcSlots, ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20}

open scoped Classical in
/-- The squeeze of the discs of radius `1 / 20` about the strands of no arc to these strands, at
the time `T`; it fixes the points at the distance `1 / 10` from them at least. -/
def linkSqueeze (T : ℝ) (q : ℂ) : ℂ :=
  q + ∑ k : Fin n, if k ∈ L.arcSlots then 0 else
    ((DefectTQFT.SurgeryHQFT.OpenBook.holeScale ‖q - strandAt w k T‖ - 1 : ℝ) : ℂ) *
      (q - strandAt w k T)

/-- The drawn book without the open discs of radius `1 / 20` about the strands of no arc. -/
def linkPage : Set (ℂ × ℝ) :=
  {x | ‖x.1 + 9‖ ≤ n + 9 ∧ ∀ k ∉ L.arcSlots, 1 / 20 ≤ ‖x.1 - strandAt w k x.2‖}

end Layout

end FieldTheoryResults.CutExterior
