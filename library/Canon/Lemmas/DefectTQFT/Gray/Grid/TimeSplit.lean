import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse
import Canon.Lemmas.DefectTQFT.Gray.Grid.Profile

/-!
# Two sequences of times in two windows

Diagrams with `a` and `b` steps, drawn one after the other with equal windows for all steps, are
carried by an increasing map of the middle coordinate to the two diagrams in windows of equal
width around `3/2` and `1/2`, provided each of them is straight in the first and in the last
quarter of its time.

## Main results

* `DefectTQFT.exists_timeSplit`.
-/

noncomputable section

open Finset

namespace DefectTQFT

/-- A function of time that is straight in the first and in the last quarter unit before `n`. -/
def IsQuarterStraight {α : Type*} (n : ℕ) (φ : ℝ → α) : Prop :=
  (∀ t ≤ 1 / 4, φ t = φ 0) ∧ ∀ t, (n : ℝ) - 1 / 4 ≤ t → φ t = φ n

/-- A function that is straight around a time of no length is constant. -/
theorem IsQuarterStraight.eq_zero {α : Type*} {φ : ℝ → α} (h : IsQuarterStraight 0 φ) (t : ℝ) :
    φ t = φ 0 := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · exact h.1 t ht
  · rw [h.2 t (by push_cast; linarith), Nat.cast_zero]

/-- The middle coordinates at which the windows of two sequences begin and end. -/
theorem exists_windowEnds (a b : ℕ) : ∃ p₁ p₂ p₃ p₄ : ℝ,
    0 < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ p₄ < 1 ∧
      (1 ≤ b → p₁ * (a + b) = 1 / 4 ∧ p₂ * (a + b) = b - 1 / 4) ∧
      (1 ≤ a → p₃ * (a + b) = b + 1 / 4 ∧ p₄ * (a + b) = a + b - 1 / 4) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨1 / 5, 2 / 5, 3 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, fun h => absurd h (by lia), fun h => absurd h (by lia)⟩
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    refine ⟨1 / (4 * b), 1 - 1 / (4 * b), 1 - 1 / (6 * b), 1 - 1 / (12 * b), by positivity,
      ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by lia)⟩
    all_goals push_cast
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; ring
    · field_simp; ring
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    refine ⟨1 / (12 * a), 1 / (6 * a), 1 / (4 * a), 1 - 1 / (4 * a), by positivity,
      ?_, ?_, ?_, ?_, fun h => absurd h (by lia), fun _ => ⟨?_, ?_⟩⟩
    all_goals push_cast
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; ring
    · field_simp; ring
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hn : (0 : ℝ) < a + b := by linarith
    refine ⟨1 / 4 / (a + b), ((b : ℝ) - 1 / 4) / (a + b), ((b : ℝ) + 1 / 4) / (a + b),
      ((a : ℝ) + b - 1 / 4) / (a + b), by positivity, ?_, ?_, ?_, ?_,
      fun _ => ⟨div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'⟩,
      fun _ => ⟨div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'⟩⟩
    · exact div_lt_div_of_pos_right (by linarith) hn
    · exact div_lt_div_of_pos_right (by linarith) hn
    · exact div_lt_div_of_pos_right (by linarith) hn
    · rw [div_lt_one hn]; linarith

/-- Two sequences drawn one after the other are carried into two windows. -/
theorem exists_timeSplit (a b : ℕ) : ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧
    (∀ y ≤ 0, V y = y) ∧ (∀ y, 1 ≤ y → V y = y + 1) ∧
    ∀ {α : Type*} (φ ψ : ℝ → α), IsQuarterStraight a φ → IsQuarterStraight b ψ → φ a = ψ 0 → ∀ y,
      (if (1 - y) * (a + b) ≤ (a : ℝ) then φ ((1 - y) * (a + b))
        else ψ ((1 - y) * (a + b) - a)) =
      if 1 ≤ V y then φ ((1 - (2 * (V y - 1) - 1 / 2)) * a)
      else ψ ((1 - (2 * V y - 1 / 2)) * b) := by
  obtain ⟨p₁, p₂, p₃, p₄, h₀, h₁, h₂, h₃, h₄, hb, ha⟩ := exists_windowEnds a b
  set A : ℝ := max (a : ℝ) 1
  set B : ℝ := max (b : ℝ) 1
  have hA : 1 ≤ A := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  have iA : 1 / (8 * A) ≤ 1 / 8 := by field_simp; linarith
  have iB : 1 / (8 * B) ≤ 1 / 8 := by field_simp; linarith
  have iA' : 0 < 1 / (8 * A) := by positivity
  have iB' : 0 < 1 / (8 * B) := by positivity
  let c : ℕ → ℝ
    | 0 => 0 | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | _ => 1
  let c' : ℕ → ℝ
    | 0 => 0 | 1 => 1 / 4 + 1 / (8 * B) | 2 => 3 / 4 - 1 / (8 * B)
    | 3 => 5 / 4 + 1 / (8 * A) | 4 => 7 / 4 - 1 / (8 * A) | _ => 2
  have hc : ∀ j < 5, c j < c (j + 1) := fun j hj => by
    interval_cases j <;> simp only [c] <;> linarith
  have hc' : ∀ j < 5, c' j < c' (j + 1) := fun j hj => by
    interval_cases j <;> simp only [c'] <;> linarith
  have hmono := strictMono_nodeMap hc hc'
  have hseg : ∀ i < 5, ∀ y, c i ≤ y → y ≤ c (i + 1) →
      nodeMap 5 c c' y = c' i + (c' (i + 1) - c' i) / (c (i + 1) - c i) * (y - c i) :=
    fun i hi y hy hy' => nodeMap_segment (c' := c') hc rfl hi hy hy'
  have hnd : ∀ i < 5, nodeMap 5 c c' (c i) = c' i := fun i hi => by
    rw [hseg i hi _ le_rfl (hc i hi).le, sub_self, mul_zero, add_zero]
  have hlow : ∀ y ≤ 0, nodeMap 5 c c' y = y := fun y hy => by
    rw [nodeMap, add_eq_left]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.1 hj
    have h0j : (0 : ℝ) ≤ c j := node_mono hc (Nat.zero_le j) hj'.le
    rw [max_eq_right (hy.trans h0j), min_eq_left (hc j hj').le, sub_self, mul_zero]
  have hhigh : ∀ y, 1 ≤ y → nodeMap 5 c c' y = y + 1 := fun y hy => by
    have e : ∀ j < 5, ((c' (j + 1) - c' j) / (c (j + 1) - c j) - 1) *
        (min (max y (c j)) (c (j + 1)) - c j) = (c' (j + 1) - c' j) - (c (j + 1) - c j) := by
      intro j hj
      have hj1 : c (j + 1) ≤ y := (node_mono hc hj (le_refl 5)).trans hy
      rw [max_eq_left ((hc j hj).le.trans hj1), min_eq_right hj1]
      field_simp [(sub_pos.2 (hc j hj)).ne']
    rw [nodeMap, sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp only [sum_range_succ, sum_range_zero, c, c']
    ring
  refine ⟨_, isPiecewiseAffine_nodeMap 5 c c', hmono, hlow, hhigh, fun {α} φ ψ hφ hψ hφψ y => ?_⟩
  set V := nodeMap 5 c c' y
  set σ := (1 - y) * ((a : ℝ) + b) with hσ
  have hn : (0 : ℝ) ≤ (a : ℝ) + b := by positivity
  -- below the first window of the front diagram
  have lowφ : y ≤ p₃ → φ σ = φ a := fun hy => by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [Nat.cast_zero, hφ.eq_zero]
    · exact hφ.2 σ (by rw [hσ]; nlinarith [(ha h).1, mul_le_mul_of_nonneg_right hy hn])
  have highψ : p₂ ≤ y → ψ (σ - a) = φ a := fun hy => by
    rw [hφψ]
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [hψ.eq_zero]
    · exact hψ.1 _ (by rw [hσ]; nlinarith [(hb h).2, mul_le_mul_of_nonneg_right hy hn])
  have midφ : V ≤ 5 / 4 + 1 / (8 * A) → φ ((1 - (2 * (V - 1) - 1 / 2)) * a) = φ a := fun hV => by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [Nat.cast_zero, hφ.eq_zero]
    · have h' : (1 : ℝ) ≤ a := by exact_mod_cast h
      refine hφ.2 _ ?_
      have : (2 * (V - 1) - 1 / 2) ≤ 1 / (4 * a) := by
        simp only [A, max_eq_left h'] at hV
        have e : 2 * (1 / (8 * (a : ℝ))) = 1 / (4 * a) := by field_simp; ring
        linarith
      calc (a : ℝ) - 1 / 4 = (1 - 1 / (4 * a)) * a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have midψ : 3 / 4 - 1 / (8 * B) ≤ V → ψ ((1 - (2 * V - 1 / 2)) * b) = φ a := fun hV => by
    rw [hφψ]
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [hψ.eq_zero]
    · have h' : (1 : ℝ) ≤ b := by exact_mod_cast h
      refine hψ.1 _ ?_
      have : 1 - (2 * V - 1 / 2) ≤ 1 / (4 * b) := by
        simp only [B, max_eq_left h'] at hV
        have e : 2 * (1 / (8 * (b : ℝ))) = 1 / (4 * b) := by field_simp; ring
        linarith
      calc _ ≤ 1 / (4 * (b : ℝ)) * b := mul_le_mul_of_nonneg_right this (by linarith)
        _ = 1 / 4 := by field_simp
  rcases le_or_gt y p₂ with hy₂ | hy₂
  · have hV : V ≤ 3 / 4 - 1 / (8 * B) := (hmono.monotone hy₂).trans_eq (hnd 2 (by norm_num))
    rw [if_neg (show ¬1 ≤ V by linarith)]
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [hψ.eq_zero ((1 - _) * _), ← hφψ]
      split_ifs
      · exact lowφ (by linarith)
      · rw [hψ.eq_zero, hφψ]
    · have h' : (1 : ℝ) ≤ b := by exact_mod_cast h
      obtain ⟨e₁, e₂⟩ := hb h
      rw [if_neg (show ¬σ ≤ (a : ℝ) by rw [hσ]; nlinarith [mul_le_mul_of_nonneg_right hy₂ hn])]
      rcases le_or_gt y p₁ with hy₁ | hy₁
      · have hV' : V ≤ 1 / 4 + 1 / (8 * b) :=
          ((hmono.monotone hy₁).trans_eq (hnd 1 (by norm_num))).trans_eq
            (by simp only [c', B, max_eq_left h'])
        have e : 2 * (1 / (8 * (b : ℝ))) = 1 / (4 * b) := by field_simp; ring
        have hlast : (b : ℝ) - 1 / 4 ≤ (1 - (2 * V - 1 / 2)) * b :=
          calc (b : ℝ) - 1 / 4 = (1 - 1 / (4 * b)) * b := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        rw [hψ.2 _ (by rw [hσ]; nlinarith [mul_le_mul_of_nonneg_right hy₁ hn]), hψ.2 _ hlast]
      · congr 1
        have hslope : (3 / 4 - 1 / (8 * (b : ℝ)) - (1 / 4 + 1 / (8 * (b : ℝ)))) / (p₂ - p₁) =
            ((a : ℝ) + b) / (2 * b) := by
          rw [div_eq_div_iff (sub_pos.2 h₁).ne' (by positivity)]
          field_simp
          linear_combination 32 * e₁ - 32 * e₂
        have hV2 : V = 1 / 4 + 1 / (8 * (b : ℝ)) + ((a : ℝ) + b) / (2 * b) * (y - p₁) := by
          rw [← hslope]
          simp only [V, hseg 1 (by norm_num) y hy₁.le hy₂, c, c', B, max_eq_left h']
        rw [hσ, hV2]
        field_simp
        linear_combination (-64 : ℝ) * e₁
  rcases lt_or_ge y p₃ with hy₃ | hy₃
  · have hlt : V < 5 / 4 + 1 / (8 * A) := (hmono hy₃).trans_eq (hnd 3 (by norm_num))
    have hgt : 3 / 4 - 1 / (8 * B) < V := (hnd 2 (by norm_num)).symm.trans_lt (hmono hy₂)
    split_ifs
    exacts [(lowφ hy₃.le).trans (midφ hlt.le).symm, (lowφ hy₃.le).trans (midψ hgt.le).symm,
      (highψ hy₂.le).trans (midφ hlt.le).symm, (highψ hy₂.le).trans (midψ hgt.le).symm]
  have hV : 5 / 4 + 1 / (8 * A) ≤ V := (hnd 3 (by norm_num)).symm.trans_le (hmono.monotone hy₃)
  rw [if_pos (show 1 ≤ V by linarith)]
  rcases Nat.eq_zero_or_pos a with rfl | h
  · have e := highψ hy₂.le
    split_ifs
    · rw [hφ.eq_zero, hφ.eq_zero ((1 - _) * _)]
    · rw [e, hφ.eq_zero, hφ.eq_zero ((1 - _) * _)]
  · have h' : (1 : ℝ) ≤ a := by exact_mod_cast h
    obtain ⟨e₃, e₄⟩ := ha h
    rw [if_pos (show σ ≤ (a : ℝ) by rw [hσ]; nlinarith [mul_le_mul_of_nonneg_right hy₃ hn])]
    rcases le_or_gt p₄ y with hy₄ | hy₄
    · have hV' : 7 / 4 - 1 / (8 * (a : ℝ)) ≤ V :=
        (Eq.trans (by simp only [c', A, max_eq_left h']) (hnd 4 (by norm_num)).symm).trans_le
          (hmono.monotone hy₄)
      have e : 2 * (1 / (8 * (a : ℝ))) = 1 / (4 * a) := by field_simp; ring
      have hfirst : (1 - (2 * (V - 1) - 1 / 2)) * (a : ℝ) ≤ 1 / 4 :=
        calc _ ≤ 1 / (4 * (a : ℝ)) * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = 1 / 4 := by field_simp
      rw [hφ.1 _ (by rw [hσ]; nlinarith [mul_le_mul_of_nonneg_right hy₄ hn]), hφ.1 _ hfirst]
    · congr 1
      have hslope : (7 / 4 - 1 / (8 * (a : ℝ)) - (5 / 4 + 1 / (8 * (a : ℝ)))) / (p₄ - p₃) =
          ((a : ℝ) + b) / (2 * a) := by
        rw [div_eq_div_iff (sub_pos.2 h₃).ne' (by positivity)]
        field_simp
        linear_combination 32 * e₃ - 32 * e₄
      have hV2 : V = 5 / 4 + 1 / (8 * (a : ℝ)) + ((a : ℝ) + b) / (2 * a) * (y - p₃) := by
        rw [← hslope]
        simp only [V, hseg 3 (by norm_num) y hy₃ hy₄.le, c, c', A, max_eq_left h']
      rw [hσ, hV2]
      field_simp
      linear_combination (-64 : ℝ) * e₃

end DefectTQFT

end
