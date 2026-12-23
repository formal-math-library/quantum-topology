/-
Layers of words which gather one colour of strands.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# Layers of sorting words

A word sorts one colouring of positions into another when each letter exchanges two strands of
different colours and has the sign that keeps the coloured strand on one side.  Strands of one
colour then keep their order in the plane and the coloured strands stay on one side of it.

## Main definitions

* `FiniteTypeFoundations.LineCap.Sorts`.

## Main results

* `FiniteTypeFoundations.LineCap.Sorts.x_lt`, `Sorts.side`, `Sorts.bottom_spec`.
-/

open Set
open Real (smoothTransition)
open Canon (BraidWord BraidGroup.left BraidGroup.right)
open Canon.BraidWord (Layer)

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {n : ℕ}

/-- The colouring of positions after the exchange of two neighbouring ones. -/
def swapColours (i : ℕ) (col : ℕ → Bool) (p : ℕ) : Bool := col (Equiv.swap i (i + 1) p)

/-- The word sorts the colouring `col` at the top into `col'` at the bottom: each letter exchanges
different colours, and its sign is the colour on the left above it. -/
def Sorts : BraidWord n → (ℕ → Bool) → (ℕ → Bool) → Prop
  | [], col, col' => ∀ p < n, col p = col' p
  | c :: w, col, col' =>
    col (c.1 : ℕ) = c.2 ∧ col ((c.1 : ℕ) + 1) = !c.2 ∧ Sorts w (swapColours c.1 col) col'

theorem coe_swap (i : Fin (n - 1)) (p : Fin n) :
    ((Equiv.swap (BraidGroup.left i) (BraidGroup.right i) p : Fin n) : ℕ) =
      Equiv.swap (i : ℕ) ((i : ℕ) + 1) (p : ℕ) := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff, BraidGroup.left, BraidGroup.right]
  split_ifs <;> rfl

theorem coe_perm (c : Fin (n - 1) × Bool) (p : Fin n) :
    ((Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p : Fin n) : ℕ) =
      Equiv.swap (c.1 : ℕ) ((c.1 : ℕ) + 1) (p : ℕ) :=
  coe_swap c.1 p

/-- A word and its inverse after it carry every position to itself. -/
theorem bottom_undo (w : BraidWord n) :
    Layer.bottom (Layer.ofWord (w.reverse.map fun c => (c.1, !c.2))) *
      Layer.bottom (Layer.ofWord w) = 1 := by
  induction w with
  | nil => simp [Layer.ofWord, Layer.bottom]
  | cons c w ih =>
    simp only [Layer.ofWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Layer.bottom_append, Layer.bottom, Layer.perm, one_mul] at ih ⊢
    rw [mul_assoc, ← mul_assoc (Layer.bottom _) (Layer.bottom _), ih, one_mul, Equiv.swap_mul_self]

/-- The exchange of different colours keeps the order within a colour. -/
theorem swap_lt_swap {i p q : ℕ} {col : ℕ → Bool} (hc : col i ≠ col (i + 1))
    (he : col p = col q) (hlt : p < q) : Equiv.swap i (i + 1) p < Equiv.swap i (i + 1) q := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> try omega
  subst_vars
  exact absurd he hc

variable {w v : BraidWord n} {col col' col'' : ℕ → Bool}

namespace Sorts

theorem append (h : Sorts w col col') (h' : Sorts v col' col'') : Sorts (w ++ v) col col'' := by
  induction w generalizing col with
  | nil =>
    induction v generalizing col col' with
    | nil => exact fun p hp => (h p hp).trans (h' p hp)
    | cons c v ih =>
      obtain ⟨h1, h2, h3⟩ := h'
      have hi := c.1.isLt
      have hs : ∀ p < n, swapColours c.1 col p = swapColours c.1 col' p := fun p hp =>
        h _ (by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
      exact ⟨(h _ (by omega)).trans h1, (h _ (by omega)).trans h2, ih h3 hs⟩
  | cons c w ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem congr (h : Sorts w col col') (h' : ∀ p < n, col' p = col'' p) : Sorts w col col'' := by
  simpa using h.append (v := []) h'

/-- A word which sorts is undone by the inverse one. -/
theorem undo (h : Sorts w col col') :
    Sorts (w.reverse.map fun c => (c.1, !c.2)) col' col := by
  induction w generalizing col with
  | nil => exact fun p hp => (h p hp).symm
  | cons c w ih =>
    rw [List.reverse_cons, List.map_append]
    refine (ih h.2.2).append ?_
    refine ⟨?_, ?_, fun p _ => ?_⟩
    · simp [swapColours, h.2.1]
    · simp [swapColours, h.1]
    · simp [swapColours]

/-- Strands of one colour do not cross in the plane. -/
theorem x_lt (h : Sorts w col col') {p q : Fin n} (he : col p = col q) (hlt : p < q) (u : ℝ) :
    Layer.x (Layer.ofWord w) p u < Layer.x (Layer.ofWord w) q u := by
  induction w generalizing col p q u with
  | nil => simpa [Layer.ofWord, Layer.x] using hlt
  | cons c w ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have hsw : ((Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p : Fin n) : ℕ) <
        (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) q : Fin n) := by
      rw [coe_perm, coe_perm]
      exact swap_lt_swap (by rw [h1, h2]; cases c.2 <;> decide) he hlt
    have he' : swapColours c.1 col (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p : Fin n) =
        swapColours c.1 col (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) q : Fin n) := by
      rw [swapColours, swapColours, coe_perm, coe_perm, Equiv.swap_apply_self,
        Equiv.swap_apply_self]
      exact he
    simp only [Layer.ofWord, List.map_cons, Layer.x] at ih ⊢
    rcases le_total 1 u with hu | hu
    · simpa [smoothTransition.one_of_one_le hu] using ih h3 he' hsw (u - 1)
    · rw [Layer.x_above _ _ (by linarith : u - 1 ≤ 0), Layer.x_above _ _ (by linarith : u - 1 ≤ 0)]
      have k1 : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      have k2 : ((Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p : Fin n) : ℝ) + 1 ≤
          (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) q : Fin n) := by exact_mod_cast hsw
      nlinarith [smoothTransition.nonneg u, smoothTransition.le_one u]

/-- The coloured strands stay on one side of the plane and the others on the other. -/
theorem side (h : Sorts w col col') (p : Fin n) (u : ℝ) :
    (col p = true → 0 ≤ Layer.y (Layer.ofWord w) p u) ∧
      (col p = false → Layer.y (Layer.ofWord w) p u ≤ 0) := by
  induction w generalizing col p u with
  | nil => simp [Layer.ofWord, Layer.y]
  | cons c w ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have hcol : swapColours c.1 col
        (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p : Fin n) = col p := by
      rw [swapColours, coe_perm, Equiv.swap_apply_self]
    have ih' := ih h3 (Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) p) (u - 1)
    rw [hcol] at ih'
    simp only [Layer.ofWord, List.map_cons, Layer.y, Layer.push] at ih' ⊢
    generalize Layer.y (List.map (fun l => some (l.1, if l.2 = true then (1 : ℝ) else -1)) w)
      (Layer.perm (some (c.1, if c.2 = true then (1 : ℝ) else -1)) p) (u - 1) = Y at ih' ⊢
    have hB := (Canon.BraidWord.layerBump_mem u).1
    by_cases hl : p = BraidGroup.left c.1
    · have : col p = c.2 := by rw [hl]; exact h1
      rw [if_pos hl]
      rcases Bool.eq_false_or_eq_true c.2 with hc | hc <;> rw [hc] at this ⊢ <;>
        simp only [this, forall_const, reduceCtorEq, IsEmpty.forall_iff, and_true, true_and,
          if_true, Bool.false_eq_true, if_false] at ih' ⊢ <;> nlinarith
    by_cases hr : p = BraidGroup.right c.1
    · have : col p = !c.2 := by rw [hr]; exact h2
      rw [if_neg hl, if_pos hr]
      rcases Bool.eq_false_or_eq_true c.2 with hc | hc <;>
        simp only [hc, Bool.not_true, Bool.not_false] at this ⊢ <;>
        simp only [this, forall_const, reduceCtorEq, IsEmpty.forall_iff, and_true, true_and,
          if_true, Bool.false_eq_true, if_false] at ih' ⊢ <;> nlinarith
    · simpa [if_neg hl, if_neg hr] using ih'

/-- The bottom positions: colours are kept, and so is the order within a colour. -/
theorem bottom_spec (h : Sorts w col col') (p : Fin n) :
    col' (Layer.bottom (Layer.ofWord w) p : Fin n) = col p ∧
      ∀ q : Fin n, col p = col q → p < q →
        Layer.bottom (Layer.ofWord w) p < Layer.bottom (Layer.ofWord w) q := by
  refine ⟨?_, fun q he hlt => ?_⟩
  · induction w generalizing col p with
    | nil => simpa [Layer.ofWord, Layer.bottom] using (h p p.isLt).symm
    | cons c w ih =>
      simp only [Layer.ofWord, List.map_cons, Layer.bottom, Equiv.Perm.mul_apply] at ih ⊢
      rw [ih h.2.2, swapColours, coe_perm, Equiv.swap_apply_self]
  · have := h.x_lt he hlt w.length
    rw [Layer.x_below _ _ (by simp [Layer.ofWord]),
      Layer.x_below _ _ (by simp [Layer.ofWord])] at this
    exact_mod_cast lt_of_add_lt_add_right this

end Sorts

end FiniteTypeFoundations.LineCap

end
