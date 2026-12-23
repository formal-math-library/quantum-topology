/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Lift
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Triangles

/-!
# The triangulations of a crossing

A crossing whose slit from the left passes below takes a quarter, a half and a quarter of its half
turn with three triangulations; four flips are made at the first quarter and five at the third.  A
crossing with that slit above is the same one run backwards, with the names of the slits exchanged.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.rowStage`, `letterStage`: the triangulations, numbered.

## Main results

* `triangulates_rowStage`, `triangulates_letterStage`: they triangulate the straight model.
* `centres_letter`: the centres of a half turn.
* `allowed_of_mem`: the times at which the stages are allowed.
-/

open Function
open Complex (I)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex IsCentres Triangulates position area cross)

variable {n : ℕ}

/-- The numbering of the triangles. -/
def number (n : ℕ) : Index n ≃ Fin (4 * (n + 1)) :=
  Fintype.equivFinOfCardEq (card_index n)

/-- The row, numbered. -/
def rowStage (n : ℕ) (x : Fin (4 * (n + 1))) : Fin 3 → Vertex n :=
  row ((number n).symm x)

/-- The triangles after `k` flips of a crossing, numbered. -/
def letterStage (i : Fin (n - 1)) (k : ℕ) (x : Fin (4 * (n + 1))) : Fin 3 → Vertex n :=
  letterTri i k ((number n).symm x)

theorem slit_window : ∀ k : Fin 10,
    (∃ j, ∃ l : Fin 3, window k j (l + 1) = .a ∧ window k j (l + 2) = .b) ∧
      ∃ j, ∃ l : Fin 3, window k j (l + 1) = .c ∧ window k j (l + 2) = .e := by
  decide +kernel

/-- Every slit is an edge after any number of flips. -/
theorem slit_letterTri (i : Fin (n - 1)) (k : Fin 10) (m : Fin n) :
    ∃ x l, letterTri i k x (l + 1) = .leftEnd m ∧ letterTri i k x (l + 2) = .rightEnd m := by
  obtain ⟨⟨j, l, h₁, h₂⟩, j', l', h₁', h₂'⟩ := slit_window k
  by_cases ha : m.val = i.val
  · refine ⟨windowIndex i j, l, ?_, ?_⟩ <;>
      simp only [letterTri_windowIndex, comp_apply, h₁, h₂, embed] <;>
      exact congrArg _ (Fin.ext ha.symm)
  by_cases hb : m.val = i.val + 1
  · refine ⟨windowIndex i j', l', ?_, ?_⟩ <;>
      simp only [letterTri_windowIndex, comp_apply, h₁', h₂', embed] <;>
      exact congrArg _ (Fin.ext hb.symm)
  refine ⟨.inl (m, true), 2, ?_, ?_⟩ <;> rw [letterTri_of_outside] <;> try rfl
  all_goals
    intro p hp
    have := congrArg column hp
    rw [column_windowIndex] at this
    simp [column] at this
    omega

/-- The centres of a crossing are allowed. -/
theorem isCentres_crossingCentres (i : Fin (n - 1)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsCentres (crossingCentres (n := n) i ζ) := by
  have hx := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ.le)
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ.le)
  have hi : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.val + 2 ≤ n)
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hother : ∀ m : ℕ, m ≠ i.val → m ≠ i.val + 1 →
      (m : ℝ) + 1 ≤ i.val ∨ (i.val : ℝ) + 2 ≤ m := fun m h₁ h₂ => by
    rcases Nat.lt_or_ge m i.val with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (by omega : i.val + 2 ≤ m))
  constructor
  · intro k
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := by positivity
    unfold crossingCentres
    split_ifs <;> simp [crossingMid] <;> first | (constructor <;> linarith) | linarith
  · intro k
    unfold crossingCentres
    split_ifs <;> simp [crossingMid, abs_le] <;> constructor <;> linarith
  · intro j k hjk
    have hjk' : j.val ≠ k.val := fun e => hjk (Fin.ext e)
    have far : ∀ (m : ℕ) (z : ℂ), m ≠ i.val → m ≠ i.val + 1 → (i.val : ℝ) ≤ z.re →
        z.re ≤ i.val + 1 → 1 / 5 < ‖z - m‖ := fun m z h₁ h₂ h₃ h₄ => by
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.natCast_re, lt_abs]
      rcases hother m h₁ h₂ with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    unfold crossingCentres
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
    all_goals first
      | (exfalso; omega)
      | (refine far _ _ (by omega) (by omega) ?_ ?_ <;> simp [crossingMid] <;> linarith)
      | (rw [norm_sub_rev]
         refine far _ _ (by omega) (by omega) ?_ ?_ <;> simp [crossingMid] <;> linarith)
      | (refine lt_of_lt_of_le (by norm_num : (1 : ℝ) / 5 < 1) ?_
         rw [show crossingMid i - (1 / 2 : ℝ) • ζ - (crossingMid i + (1 / 2 : ℝ) • ζ) = -ζ by
           simp [Complex.real_smul]; ring, norm_neg, hζ])
      | (refine lt_of_lt_of_le (by norm_num : (1 : ℝ) / 5 < 1) ?_
         rw [show crossingMid i + (1 / 2 : ℝ) • ζ - (crossingMid i - (1 / 2 : ℝ) • ζ) = ζ by
           simp [Complex.real_smul]; ring, hζ])
      | exact lt_of_lt_of_le (by norm_num) (one_le_norm_natCast_sub hjk')

theorem isCentres_slots : IsCentres (slots n) := by
  constructor
  · intro k
    have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    simp [slots]
    linarith
  · intro k
    simp [slots]
  · intro j k hjk
    exact lt_of_lt_of_le (by norm_num) (one_le_norm_natCast_sub fun e => hjk (Fin.ext e))

/-- **The row triangulates.** -/
theorem triangulates_rowStage (n : ℕ) : Triangulates (slots n) (rowStage n) where
  isCentres := isCentres_slots
  area_pos x := row_pos _ fun _ _ => rfl
  chain f hf := ((number n).symm.sum_comp fun x => circuit f (row x)).trans (chain_row f hf)
  slit k := ⟨number n (.inl (k, true)), 2, by simp [rowStage, row], by simp [rowStage, row]⟩

/-- **The stages of a crossing triangulate** at the directions that are allowed. -/
theorem triangulates_letterStage (i : Fin (n - 1)) {k : Fin 10} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hk : Corners.Allowed k ζ) :
    Triangulates (crossingCentres i ζ) (letterStage (n := n) i k) where
  isCentres := isCentres_crossingCentres i hζ
  area_pos x := letterTri_pos i hζ.le hk _
  chain f hf := ((number n).symm.sum_comp fun x => circuit f (letterTri i k x)).trans
    (chain_letterTri i k f hf)
  slit m := by
    obtain ⟨x, l, h⟩ := slit_letterTri i k m
    exact ⟨number n x, l, by simpa [letterStage] using h⟩

/-! ### Times -/

/-- The direction after the share `t` of a half turn. -/
def direction (t : ℝ) : ℂ :=
  ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩

theorem norm_direction (t : ℝ) : ‖direction t‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simp only [direction]
  linear_combination Real.cos_sq_add_sin_sq (Real.pi * t)

theorem exp_mul_I (t : ℝ) : Complex.exp ((Real.pi * t : ℝ) * I) = direction t := by
  apply Complex.ext <;> simp only [direction, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem direction_one_sub (t : ℝ) : direction (1 - t) = -(starRingEnd ℂ) (direction t) := by
  apply Complex.ext <;> simp [direction, mul_sub, Real.cos_pi_sub, Real.sin_pi_sub]

/-- The intervals of the shares of the half turn for the stages with the slit below. -/
def interval (k : Fin 10) : Set ℝ :=
  Set.Icc (if k.val = 0 then 0 else if k.val < 5 then 1 / 4 else 3 / 4)
    (if k.val < 4 then 1 / 4 else if k.val < 9 then 3 / 4 else 1)

/-- **The stages are allowed in their intervals.** -/
theorem allowed_of_mem {k : Fin 10} {t : ℝ} (ht : t ∈ interval k) :
    Corners.Allowed k (direction t) := by
  have hpi := Real.pi_pos
  have hq : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hq' : Real.sqrt 2 / 2 ≤ (71 / 100 : ℝ) := by
    have : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have c4 := Real.cos_pi_div_four
  have s4 := Real.sin_pi_div_four
  have c34 : Real.cos (Real.pi * (3 / 4)) = -(Real.sqrt 2 / 2) := by
    rw [show Real.pi * (3 / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, c4]
  obtain ⟨hlo, hhi⟩ := ht
  have h0 : 0 ≤ t := le_trans (by split_ifs <;> norm_num) hlo
  have h1 : t ≤ 1 := hhi.trans (by split_ifs <;> norm_num)
  have ha : 0 ≤ Real.pi * t := by positivity
  have hb : Real.pi * t ≤ Real.pi := mul_le_of_le_one_right hpi.le h1
  have anti : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 1 → u ≤ v →
      Real.cos (Real.pi * v) ≤ Real.cos (Real.pi * u) := fun hu hv huv =>
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right hpi.le hv)
      (mul_le_mul_of_nonneg_left huv hpi.le)
  have c14 : Real.cos (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [mul_one_div]; exact c4
  have hsin : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi ha hb
  refine ⟨fun h => ⟨?_, hsin⟩, fun h h' => ?_, fun h => ⟨?_, hsin⟩⟩
  · have := anti h0 (by norm_num : (1 / 4 : ℝ) ≤ 1) (hhi.trans_eq (if_pos h))
    simp only [direction]
    linarith
  · have g₁ : 1 / 4 ≤ t := le_trans (by rw [if_neg h.ne']; split_ifs <;> norm_num) hlo
    have g₂ : t ≤ 3 / 4 := hhi.trans (by split_ifs <;> norm_num)
    have e₁ := anti (by norm_num : (0 : ℝ) ≤ 1 / 4) h1 g₁
    have e₂ := anti h0 (by norm_num : (3 / 4 : ℝ) ≤ 1) g₂
    have hc : |Real.cos (Real.pi * t)| ≤ Real.sqrt 2 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨?_, (hc.trans hq')⟩
    simp only [direction]
    have hs := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 : Real.cos (Real.pi * t) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
    have h22 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  · have h' : ¬ k.val < 5 := by omega
    have h'' : k.val ≠ 0 := by omega
    have := anti (by norm_num : (0 : ℝ) ≤ 3 / 4) h1
      ((by rw [if_neg h'', if_neg h'] : (3 / 4 : ℝ) = _).trans_le hlo)
    simp only [direction]
    linarith

/-- The strands at the share `s` of the time of a letter. -/
theorem centres_letter (i : Fin (n - 1)) (b : Bool) (s : ℝ) :
    (fun k : Fin n => Braid.halfTurn (i, b) k s) =
      crossingCentres i (bif b then -direction (1 - Real.smoothTransition s)
        else direction (Real.smoothTransition s)) := by
  funext k
  have h : Complex.exp (Braid.turnAngle b s * I) =
      bif b then -direction (1 - Real.smoothTransition s)
        else direction (Real.smoothTransition s) := by
    cases b
    · rw [Braid.turnAngle, cond_false, cond_false, exp_mul_I]
    · rw [Braid.turnAngle, cond_true, cond_true, direction_one_sub, neg_neg, ← exp_mul_I,
        ← Complex.exp_conj]
      congr 1
      simp
  unfold Braid.halfTurn crossingCentres crossingMid
  rw [h]
  simp only [Complex.real_smul]
  push_cast
  ring_nf

/-- The exchange of two neighbouring slots turns the direction about. -/
theorem crossingCentres_swap (i : Fin (n - 1)) (ζ : ℂ) :
    crossingCentres i ζ ∘ Braid.BraidGroup.adjSwap n i = crossingCentres i (-ζ) := by
  funext k
  have key : (Braid.BraidGroup.adjSwap n i k).val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
    simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all
  simp only [comp_apply, crossingCentres, key, crossingMid]
  split_ifs <;> first | omega | simp [sub_eq_add_neg]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
