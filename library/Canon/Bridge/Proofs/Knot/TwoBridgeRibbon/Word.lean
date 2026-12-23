import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Halves
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Lines
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The word of a symmetric union in the two half planes

In the upper half plane the turned arc of a braid word of six strands passes the letters of the
word, and in the lower one those of its inverse, at the levels between the letters through no
double point.  So it traces both words.

## Main results

* `Canon.TwoBridgeRibbon.traced_upper`, `Canon.TwoBridgeRibbon.traced_lower`
-/

noncomputable section

open Real Set
open scoped Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord SurgeryDiagram BridgePlat SlicedTangle
open BraidGroup (left right)

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {b₁ b₃ σ : Bool} {K : Knot}
variable (ho : IsPathOrder w j)

/-- The run through each place above a letter, or below the last one. -/
def levelRun (k : ℕ) : Fin 6 ≃ Fin 6 :=
  (Equiv.ofBijective (fun i => placeBefore w k (j i))
    ((placeBefore w k).bijective.comp ho.bijective)).symm

/-- The directions at the places above a letter. -/
def levelUp (k : ℕ) (q : Fin 6) : Bool := runUp (levelRun ho k q)

/-- The points at the places above a letter, in one half plane. -/
def levelPoint (σ : Bool) (k : ℕ) (q : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  sheetPoint w σ (j (levelRun ho k q)) k

/-- The two points in the middle of a letter in one half plane, the front one first. -/
def letterPair (σ : Bool) (k : Fin w.length) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (sheetPoint w σ (j (levelRun ho k (frontPos (w.get k)))) ((k : ℝ) + 1 / 2),
    sheetPoint w σ (j (levelRun ho k (Equiv.swap (left (w.get k).1) (right (w.get k).1)
      (frontPos (w.get k))))) ((k : ℝ) + 1 / 2))

/-- The run through a place. -/
theorem placeBefore_levelRun (k : ℕ) (q : Fin 6) :
    placeBefore w k (j (levelRun ho k q)) = q :=
  (Equiv.ofBijective (fun i => placeBefore w k (j i))
    ((placeBefore w k).bijective.comp ho.bijective)).apply_symm_apply q

/-- The place of a run determines it. -/
theorem levelRun_eq {k : ℕ} {q : Fin 6} {i : Fin 6} (h : placeBefore w k (j i) = q) :
    levelRun ho k q = i :=
  ho.bijective.1 ((placeBefore w k).injective ((placeBefore_levelRun ho k q).trans h.symm))

/-- A letter moves a strand by its transposition. -/
theorem placeBefore_succ (k : Fin w.length) (p : Fin 6) :
    placeBefore w ((k : ℕ) + 1) p =
      Equiv.swap (left (w.get k).1) (right (w.get k).1) (placeBefore w k p) := by
  have h : w.take ((k : ℕ) + 1) = w.take k ++ [w.get k] := by simp
  rw [placeBefore, placeBefore, Layer.bottom_ofWord, Layer.bottom_ofWord, h,
    BraidGroup.ofWord_append, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  congr 1
  generalize w.get k = l
  obtain ⟨i, b⟩ := l
  cases b <;> simp [BraidGroup.ofWord]

/-- A letter moves the runs by its transposition. -/
theorem levelRun_succ (k : Fin w.length) (q : Fin 6) :
    levelRun ho ((k : ℕ) + 1) q =
      levelRun ho k (Equiv.swap (left (w.get k).1) (right (w.get k).1) q) :=
  levelRun_eq ho (by rw [placeBefore_succ, placeBefore_levelRun, Equiv.swap_apply_self])

/-- At the bottom the place of a strand is its foot. -/
theorem placeBefore_length (p : Fin 6) : placeBefore w w.length p = foot₀ w p := by
  simp [placeBefore, foot₀]

/-- The left end of a letter is not its right end. -/
theorem left_ne_right (i : Fin (6 - 1)) : (left i : Fin 6) ≠ right i := by
  simp [left, right, Fin.ext_iff]

/-- In the middle of a letter its two strands are over one place. -/
theorem groundPoint_letterPair (σ : Bool) (k : Fin w.length) :
    groundPoint (letterPair ho σ k).1 =
      (((left (w.get k).1 : Fin 6) : ℝ) + 3 / 2,
        handed σ * (2 + depthLength w - ((k : ℝ) + 1 / 2))) ∧
      groundPoint (letterPair ho σ k).2 = groundPoint (letterPair ho σ k).1 ∧
      (letterPair ho σ k).2 2 < (letterPair ho σ k).1 2 := by
  have hm : (k : ℝ) + 1 / 2 ∈ Icc (k : ℝ) ((k : ℕ) + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨l, hl⟩ : ∃ l, w.get k = l := ⟨_, rfl⟩
  have hx : ∀ q, q = left l.1 ∨ q = right l.1 →
      drawnX w (j (levelRun ho k q)) ((k : ℝ) + 1 / 2) = ((left l.1 : Fin 6) : ℝ) + 3 / 2 := by
    intro q hq
    rw [drawnX_layer w k _ hm, placeBefore_levelRun, hl, add_sub_cancel_left, diagStep_half]
    rcases hq with rfl | rfl <;> simp [left, right] <;> ring
  have hz : ∀ q, drawnZ stepWindow w (j (levelRun ho k q)) ((k : ℝ) + 1 / 2) =
      if q = frontPos l then stepWindow (1 / 2) else 0 := fun q => by
    rw [drawnZ_layer isLift_stepWindow w k _ hm, placeBefore_levelRun, hl, add_sub_cancel_left]
  have hf : frontPos l = left l.1 ∨ frontPos l = right l.1 := by
    unfold frontPos; split_ifs <;> simp
  have hb : Equiv.swap (left l.1) (right l.1) (frontPos l) = left l.1 ∨
      Equiv.swap (left l.1) (right l.1) (frontPos l) = right l.1 := by
    rcases hf with h | h <;> simp [h]
  have hfb : Equiv.swap (left l.1) (right l.1) (frontPos l) ≠ frontPos l := by
    rcases hf with h | h <;> simp [h, left_ne_right, (left_ne_right l.1).symm]
  simp only [letterPair, groundPoint, sheetPoint, hl, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hx _ hf, hx _ hb, hz, hfb, if_true, if_false, true_and]
  exact isLift_stepWindow.pos_half

section Traced

variable (hK : IsTurnedKnot w j b₁ b₃ K)
include hK

/-- The points of a level are simple. -/
theorem isSimplePoint_levelPoint (σ : Bool) {k : ℕ} (hk : k ≤ w.length) (q : Fin 6) :
    K.1.IsSimplePoint (levelPoint ho σ k q) :=
  hK.isSimplePoint_level ho σ _ hk

/-- Beside a letter the strands move. -/
theorem dirLeads_beside (σ : Bool) (k : Fin w.length) {q : Fin 6}
    (h₁ : q ≠ left (w.get k).1) (h₂ : q ≠ right (w.get k).1) :
    K.1.DirLeads (σ == levelUp ho k q) (levelPoint ho σ ((k : ℕ) + 1) q)
      (levelPoint ho σ k q) := by
  have hq : levelRun ho ((k : ℕ) + 1) q = levelRun ho k q := by
    rw [levelRun_succ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp only [levelPoint, levelUp, hq, Nat.cast_add, Nat.cast_one]
  refine hK.dirLeads_step ho σ _ k (by linarith) le_rfl le_rfl fun _ h => ?_
  rw [placeBefore_levelRun] at h
  exact h.elim h₁ h₂

/-- The strands of a letter pass through its middle. -/
theorem dirLeads_letter (σ : Bool) (k : Fin w.length) (q : Fin 6) :
    K.1.DirLeads (σ == levelUp ho k q)
        (levelPoint ho σ ((k : ℕ) + 1) (Equiv.swap (left (w.get k).1) (right (w.get k).1) q))
        (sheetPoint w σ (j (levelRun ho k q)) ((k : ℝ) + 1 / 2)) ∧
      K.1.DirLeads (σ == levelUp ho k q)
        (sheetPoint w σ (j (levelRun ho k q)) ((k : ℝ) + 1 / 2)) (levelPoint ho σ k q) := by
  simp only [levelPoint, levelUp, levelRun_succ, Equiv.swap_apply_self, Nat.cast_add, Nat.cast_one]
  constructor
  · exact hK.dirLeads_step ho σ _ k (by linarith) (by linarith) le_rfl
      fun h => absurd h.1 (lt_irrefl _)
  · exact hK.dirLeads_step ho σ _ k (by linarith) le_rfl (by linarith)
      fun h => absurd h.2 (lt_irrefl _)

/-- The sign of the crossing of a letter. -/
theorem turnsLeft_letter (σ : Bool) (k : Fin w.length) :
    K.1.TurnsLeft (levelUp ho k (if σ then right (w.get k).1 else left (w.get k).1))
      (levelUp ho k (if σ then left (w.get k).1 else right (w.get k).1))
      (sheetPoint w σ (j (levelRun ho k (if σ then right (w.get k).1 else left (w.get k).1)))
        ((k : ℝ) + 1 / 2))
      (sheetPoint w σ (j (levelRun ho k (if σ then left (w.get k).1 else right (w.get k).1)))
        ((k : ℝ) + 1 / 2)) := by
  rw [← hK.curve_runParam σ _ (letter_mem k), ← hK.curve_runParam σ _ (letter_mem k)]
  refine turnsLeft_of_slopes (c := 2 * totalTime (depthLength w)) (xa := 1) (xb := -1) (y := 1)
    (by linarith [totalTime_pos w]) one_pos (by norm_num) ?_ ?_ <;>
    rw [hK.deriv_shadowAt_letter, placeBefore_levelRun] <;>
    cases σ <;> simp [levelUp, handed, left, right]

/-- A letter in the upper half plane. -/
theorem traced_upper_letter (k : Fin w.length) :
    Traced K.1 (crossingAt (endsLine (levelUp ho ((k : ℕ) + 1))) (w.get k).1 (w.get k).2)
      (List.ofFn (levelPoint ho true ((k : ℕ) + 1))) (List.ofFn (levelPoint ho true k))
      [letterPair ho true k] := by
  set l := w.get k with hl
  have up : ∀ q, levelUp ho ((k : ℕ) + 1) q =
      levelUp ho k (Equiv.swap (left l.1) (right l.1) q) := fun q => by
    simp [levelUp, levelRun_succ, hl]
  have ha := dirLeads_letter ho hK true k (right l.1)
  have hb := dirLeads_letter ho hK true k (left l.1)
  simp only [← hl, Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.true_beq] at ha hb
  have hg := groundPoint_letterPair ho true k
  have ht := turnsLeft_letter ho hK true k
  simp only [if_true, ← hl] at ht
  have := traced_crossingAt_six (L := K.1) (d := levelUp ho ((k : ℕ) + 1)) l.1 l.2
    (isSimplePoint_levelPoint ho hK true k.2) (isSimplePoint_levelPoint ho hK true k.2.le)
    (fun q h₁ h₂ => .inr (by
      simpa [up, Equiv.swap_apply_of_ne_of_ne h₁ h₂] using dirLeads_beside ho hK true k h₁ h₂))
    (xa := sheetPoint w true (j (levelRun ho k (right l.1))) ((k : ℝ) + 1 / 2))
    (xb := sheetPoint w true (j (levelRun ho k (left l.1))) ((k : ℝ) + 1 / 2))
    (by simpa [up] using ha) (by simpa [up] using hb)
  rcases h2 : l.2 <;> simp only [letterPair, frontPos, ← hl, h2] at hg this ⊢ <;>
    simp only [if_true, if_false, Bool.false_eq_true, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at hg this ⊢
  · exact this hg.2.1 hg.2.2 (by simpa [up] using ht)
  · exact this hg.2.1.symm hg.2.2 (by simpa [up] using ht)

/-- A letter in the lower half plane. -/
theorem traced_lower_letter (k : Fin w.length) :
    Traced K.1 (crossingAt (endsLine (levelUp ho k)) (w.get k).1 !(w.get k).2)
      (List.ofFn (levelPoint ho false k)) (List.ofFn (levelPoint ho false ((k : ℕ) + 1)))
      [letterPair ho false k] := by
  set l := w.get k with hl
  have ha := dirLeads_letter ho hK false k (left l.1)
  have hb := dirLeads_letter ho hK false k (right l.1)
  simp only [← hl, Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.false_beq] at ha hb
  have hg := groundPoint_letterPair ho false k
  have ht := turnsLeft_letter ho hK false k
  simp only [Bool.false_eq_true, if_false, ← hl] at ht
  have := traced_crossingAt_six (L := K.1) (d := levelUp ho k) l.1 (!l.2)
    (isSimplePoint_levelPoint ho hK false k.2.le) (isSimplePoint_levelPoint ho hK false k.2)
    (fun q h₁ h₂ => .inr (by simpa using (dirLeads_beside ho hK false k h₁ h₂).symm))
    (xa := sheetPoint w false (j (levelRun ho k (left l.1))) ((k : ℝ) + 1 / 2))
    (xb := sheetPoint w false (j (levelRun ho k (right l.1))) ((k : ℝ) + 1 / 2))
    ⟨by simpa using ha.2.symm, by simpa using ha.1.symm⟩
    ⟨by simpa using hb.2.symm, by simpa using hb.1.symm⟩
  rcases h2 : l.2 <;> simp only [letterPair, frontPos, ← hl, h2] at hg this ⊢ <;>
    simp only [if_true, if_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hg this ⊢
  · exact this hg.2.1.symm hg.2.2 ht
  · exact this hg.2.1 hg.2.2 ht

/-- The word in the upper half plane. -/
theorem traced_upper (k : ℕ) (hk : k ≤ w.length) :
    braidEnds (endsLine (levelUp ho w.length)) (w.drop k) = endsLine (levelUp ho k) ∧
      Traced K.1 (braidSlices (endsLine (levelUp ho w.length)) (w.drop k))
        (List.ofFn (levelPoint ho true w.length)) (List.ofFn (levelPoint ho true k))
        (((List.finRange w.length).drop k).reverse.map (letterPair ho true)) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le (by simp)]
    exact ⟨rfl, Traced.nil _⟩
  | of_succ k hk ih =>
    rw [List.drop_eq_getElem_cons hk,
      List.drop_eq_getElem_cons (show k < (List.finRange w.length).length by simpa using hk)]
    refine ⟨?_, ?_⟩
    · rw [braidEnds, ih.1, swapAt_endsLine]
      congr 1
      funext q
      simp [levelUp, levelRun_succ ho ⟨k, hk⟩]
    · rw [braidSlices, ih.1]
      simpa using ih.2.append (traced_upper_letter ho hK ⟨k, hk⟩)

/-- The inverse word in the lower half plane. -/
theorem traced_lower : ∀ k, k ≤ w.length →
    braidEnds (endsLine (levelUp ho 0)) (FreeGroup.invRev (w.take k) : BraidWord 6) =
        endsLine (levelUp ho k) ∧
      Traced K.1 (braidSlices (endsLine (levelUp ho 0)) (FreeGroup.invRev (w.take k) : BraidWord 6))
        (List.ofFn (levelPoint ho false 0)) (List.ofFn (levelPoint ho false k))
        (((List.finRange w.length).take k).map (letterPair ho false))
  | 0, _ => ⟨rfl, Traced.nil _⟩
  | k + 1, hk => by
    obtain ⟨h₁, h₂⟩ := traced_lower k (Nat.le_of_succ_le hk)
    have e : (FreeGroup.invRev (w.take (k + 1)) : BraidWord 6) =
        ((w.get ⟨k, hk⟩).1, !(w.get ⟨k, hk⟩).2) :: FreeGroup.invRev (w.take k) := by
      rw [List.take_succ_eq_append_getElem hk, FreeGroup.invRev, FreeGroup.invRev, List.map_append,
        List.reverse_append]
      rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [braidEnds, h₁, swapAt_endsLine]
      congr 1
      funext q
      simp [levelUp, levelRun_succ ho ⟨k, hk⟩]
    · rw [braidSlices, h₁,
        List.take_succ_eq_append_getElem (show k < (List.finRange w.length).length by simpa using hk),
        List.map_append]
      simpa using h₂.append (traced_lower_letter ho hK ⟨k, hk⟩)

end Traced

end Canon.TwoBridgeRibbon

end
