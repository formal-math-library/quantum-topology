/-
Where a point lies in the sheet of the pair, from inequalities on its coordinates.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetInstance

/-!
# Points and the sheet of the pair

A point is in the outer column if it is two units across from the sheet, beyond twice the domain
or well inside one of the first two holes, and it is in the outer slab under similar conditions
for the thin sheet.  The rise of a window is near zero in its first and near one in its last part,
which gives the sheet of the pair on intervals of `y`.

## Main results

* `FarFloer.HaydenSundberg.SheetData.IsGood.colFun_lt_one_of`,
  `FarFloer.HaydenSundberg.SheetData.IsGood.slabFun_eq_half_of`,
  `FarFloer.HaydenSundberg.SheetData.IsGood.slabFun_lt_two_of`;
* `FarFloer.HaydenSundberg.rise_le_of_le`, `FarFloer.HaydenSundberg.le_rise_of_le`;
* `FarFloer.HaydenSundberg.four_le_outerQ_of_far`.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A domain with holes vanishes beyond its hump. -/
theorem holed_eq_zero_of_le {ι X : Type*} [Fintype ι] {a b : ℝ} {E : X → ℝ} {α β : ι → ℝ}
    {q : ι → X → ℝ} {x : X} (hab : a < b) (hαβ : ∀ i, α i < β i)
    (hin : ∀ i y, q i y < β i → E y ≤ a) (h : b ≤ E x) : holed a b E α β q x = 0 := by
  rw [holed, hump_eq_zero hab h, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun i _ => hump_eq_zero (hαβ i)
    (le_of_not_gt fun hi => by linarith [hin i x hi])

/-- A domain with holes vanishes at the middle of a hole. -/
theorem holed_eq_zero_of_hole {ι X : Type*} [Fintype ι] {a b : ℝ} {E : X → ℝ} {α β : ι → ℝ}
    {q : ι → X → ℝ} {x : X} (hab : a < b) (hαβ : ∀ i, α i < β i)
    (hin : ∀ i y, q i y < β i → E y ≤ a)
    (hdisj : ∀ i j y, q i y < β i → q j y < β j → i = j) {i : ι} (h : q i x ≤ α i) :
    holed a b E α β q x = 0 := by
  refine le_antisymm ?_ (holed_mem_Icc hab hαβ hin hdisj x).1
  have hs := Finset.single_le_sum (f := fun j => hump (α j) (β j) (q j x))
    (fun j _ => hump_nonneg _ _ _) (Finset.mem_univ i)
  rw [hump_eq_one (hαβ i) h] at hs
  rw [holed]
  linarith [hump_le_one a b (E x)]

namespace SheetData.IsGood

variable {S : SheetData} (H : S.IsGood)

include H in
/-- **Points of the outer column.** -/
theorem colFun_lt_one_of {p : E3} (h : 4 ≤ S.across p ^ 2 ∨ 4 ≤ S.outerQ (sheetPlane p) ∨
    ∃ i : Fin 2, S.holeQ (Fin.castLE (by omega) i) (sheetPlane p) ≤ 1) : S.colFun p < 1 := by
  have h0 : sheetBump 3 4 (S.colPlanar ∘ sheetPlane) S.across p = 0 := by
    rcases h with h | h | ⟨i, h⟩
    · rw [sheetBump, hump_eq_zero (by norm_num) h, mul_zero]
    · rw [sheetBump, Function.comp_apply, colPlanar,
        holed_eq_zero_of_le (by norm_num) (fun _ => by norm_num) H.inside_col h, zero_mul]
    · rw [sheetBump, Function.comp_apply, colPlanar,
        holed_eq_zero_of_hole (by norm_num) (fun _ => by norm_num) H.inside_col H.apart_col h,
        zero_mul]
  rw [colFun, h0]
  norm_num

include H in
/-- **Points clear of the thin sheet**: the outer slab has its least value there. -/
theorem slabFun_eq_half_of {p : E3} (h : 2 ≤ S.across p ^ 2 ∨ 2 ≤ S.outerQ (sheetPlane p) ∨
    ∃ i, S.holeQ i (sheetPlane p) ≤ 3) : S.slabFun p = 1/2 := by
  have h0 : sheetBump 1 2 (S.slabPlanar ∘ sheetPlane) S.across p = 0 := by
    rcases h with h | h | ⟨i, h⟩
    · rw [sheetBump, hump_eq_zero (by norm_num) h, mul_zero]
    · rw [sheetBump, Function.comp_apply, slabPlanar,
        holed_eq_zero_of_le (by norm_num) (fun _ => by norm_num) H.inside h, zero_mul]
    · rw [sheetBump, Function.comp_apply, slabPlanar,
        holed_eq_zero_of_hole (by norm_num) (fun _ => by norm_num) H.inside H.apart h, zero_mul]
  rw [slabFun, h0]
  norm_num

include H in
/-- **Points of the outer slab.** -/
theorem slabFun_lt_two_of {p : E3} (h : 2 ≤ S.across p ^ 2 ∨ 2 ≤ S.outerQ (sheetPlane p) ∨
    ∃ i, S.holeQ i (sheetPlane p) ≤ 3) : S.slabFun p < 2 := by
  rw [H.slabFun_eq_half_of h]
  norm_num

end SheetData.IsGood

/-! ### The rise of a window -/

/-- The rise is between zero and one. -/
theorem rise_mem (a b t : ℝ) : 0 ≤ rise a b t ∧ rise a b t ≤ 1 :=
  ⟨sub_nonneg.2 (hump_le_one a b t), sub_le_self 1 (hump_nonneg a b t)⟩

/-- Before its window the rise is zero. -/
theorem rise_eq_zero {a b t : ℝ} (hab : a < b) (h : t ≤ a) : rise a b t = 0 := by
  rw [rise, hump_eq_one hab h, sub_self]

/-- After its window the rise is one. -/
theorem rise_eq_one {a b t : ℝ} (hab : a < b) (h : b ≤ t) : rise a b t = 1 := by
  rw [rise, hump_eq_zero hab h, sub_zero]

/-- The rise ascends. -/
theorem rise_mono {a b s t : ℝ} (hab : a < b) (h : s ≤ t) : rise a b s ≤ rise a b t :=
  sub_le_sub_left (hump_anti hab h) 1

/-- The rise at a share of its window. -/
theorem rise_share {a b : ℝ} (hab : a < b) (s : ℝ) :
    rise a b (a + s * (b - a)) = Real.smoothTransition s := by
  simp only [rise, hump, sub_sub_cancel, add_sub_cancel_left, mul_div_assoc,
    div_self (sub_pos.2 hab).ne', mul_one]

/-- The transition at `3/10` is below `1/5`, and that at `1/5` below `1/4`. -/
theorem smoothTransition_low :
    Real.smoothTransition (3/10) ≤ 1/5 ∧ Real.smoothTransition (1/5) ≤ 1/4 := by
  have key : ∀ {s k : ℝ}, 0 < s → s < 1 → 0 ≤ k →
      k ≤ 1 + (1/s - 1/(1 - s)) + (1/s - 1/(1 - s)) ^ 2 / 2 → 0 ≤ 1/s - 1/(1 - s) →
        Real.smoothTransition s ≤ 1 / (1 + k) := by
    intro s k hs hs1 hk hle hd
    have he : k * Real.exp (-(1/s)) ≤ Real.exp (-(1/(1 - s))) := by
      calc k * Real.exp (-(1/s)) ≤ Real.exp (1/s - 1/(1 - s)) * Real.exp (-(1/s)) :=
            mul_le_mul_of_nonneg_right (hle.trans (Real.quadratic_le_exp_of_nonneg hd))
              (Real.exp_pos _).le
        _ = Real.exp (-(1/(1 - s))) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 hs),
      if_neg (by linarith), inv_eq_one_div, inv_eq_one_div,
      div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _)) (by linarith)]
    linarith
  constructor
  · exact (key (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  · exact (key (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)

/-- **In the first part of its window the rise is low.** -/
theorem rise_le_of_le {a b t : ℝ} (hab : a < b) :
    (10 * (t - a) ≤ 3 * (b - a) → rise a b t ≤ 1/5) ∧
      (5 * (t - a) ≤ b - a → rise a b t ≤ 1/4) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (rise_mono hab (show t ≤ a + 3/10 * (b - a) by linarith)).trans
      ((rise_share hab _).le.trans smoothTransition_low.1)
  · exact (rise_mono hab (show t ≤ a + 1/5 * (b - a) by linarith)).trans
      ((rise_share hab _).le.trans smoothTransition_low.2)

/-- **In the last part of its window the rise is high.** -/
theorem le_rise_of_le {a b t : ℝ} (hab : a < b) :
    (7 * (b - a) ≤ 10 * (t - a) → 4/5 ≤ rise a b t) ∧
      (4 * (b - a) ≤ 5 * (t - a) → 3/4 ≤ rise a b t) := by
  have hsym : ∀ s, Real.smoothTransition (1 - s) = 1 - Real.smoothTransition s := fun s => by
    have h := (Real.smoothTransition.pos_denom s).ne'
    have h' := (Real.smoothTransition.pos_denom (1 - s)).ne'
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - s)) (expNegInvGlue s), ← add_div, div_eq_one_iff_eq h]
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_trans ?_ (rise_mono hab (show a + (1 - 3/10) * (b - a) ≤ t by linarith))
    rw [rise_share hab, hsym]
    linarith [smoothTransition_low.1]
  · refine le_trans ?_ (rise_mono hab (show a + (1 - 1/5) * (b - a) ≤ t by linarith))
    rw [rise_share hab, hsym]
    linarith [smoothTransition_low.2]

/-! ### The sheet of the pair on intervals -/

/-- The sheet near the site of the upper finger. -/
theorem pairX_low {y : ℝ} (h : y ≤ 820) : pairX y = 350 - 200 * rise 801 809 y := by
  rw [pairX, rise_eq_zero (a := 820) (by norm_num) h,
    rise_eq_zero (a := 3001) (by norm_num) (by linarith),
    rise_eq_zero (a := 3100) (by norm_num) (by linarith),
    rise_eq_zero (a := 3245) (by norm_num) (by linarith),
    rise_eq_zero (a := 3400) (by norm_num) (by linarith),
    rise_eq_zero (a := 3545) (by norm_num) (by linarith)]
  ring

/-- The sheet near the site of the lower finger. -/
theorem pairX_middle {y : ℝ} (h : 830 ≤ y) (h' : y ≤ 3100) :
    pairX y = 550 + 200 * rise 3001 3009 y := by
  rw [pairX, rise_eq_one (a := 801) (by norm_num) (by linarith),
    rise_eq_one (a := 820) (by norm_num) h,
    rise_eq_zero (a := 3100) (by norm_num) h',
    rise_eq_zero (a := 3245) (by norm_num) (by linarith),
    rise_eq_zero (a := 3400) (by norm_num) (by linarith),
    rise_eq_zero (a := 3545) (by norm_num) (by linarith)]
  ring

/-- The sheet at the bore of the band. -/
theorem pairX_band {y : ℝ} (h : 3110 ≤ y) (h' : y ≤ 3400) :
    pairX y = 333 + 137 * rise 3245 3255 y := by
  rw [pairX, rise_eq_one (a := 801) (by norm_num) (by linarith),
    rise_eq_one (a := 820) (by norm_num) (by linarith),
    rise_eq_one (a := 3001) (by norm_num) (by linarith),
    rise_eq_one (a := 3100) (by norm_num) h,
    rise_eq_zero (a := 3400) (by norm_num) h',
    rise_eq_zero (a := 3545) (by norm_num) (by linarith)]
  ring

/-- The sheet at the bore of the arch. -/
theorem pairX_arch {y : ℝ} (h : 3410 ≤ y) : pairX y = -50 + 600 * rise 3545 3555 y := by
  rw [pairX, rise_eq_one (a := 801) (by norm_num) (by linarith),
    rise_eq_one (a := 820) (by norm_num) (by linarith),
    rise_eq_one (a := 3001) (by norm_num) (by linarith),
    rise_eq_one (a := 3100) (by norm_num) (by linarith),
    rise_eq_one (a := 3245) (by norm_num) (by linarith),
    rise_eq_one (a := 3400) (by norm_num) h]
  ring

/-- **Away from the four windows the plane of a diagram is beyond twice the domain.** -/
theorem four_le_outerQ_of_far {v : ℝ × ℝ} (hz : -2 ≤ v.2) (h₀ : 8 ≤ |v.1 - 805|)
    (h₁ : 8 ≤ |v.1 - 3005|) (h₂ : 6 ≤ |v.1 - 3550|) (h₃ : 6 ≤ |v.1 - 3250|) :
    4 ≤ pairSheet.outerQ v := by
  have key : ∀ {c d e : ℝ}, 0 ≤ d → d ≤ |v.1 - c| → e ≤ d ^ 2 → e ≤ (v.1 - c) ^ 2 :=
    fun {c d e} hd h he => he.trans ((pow_le_pow_left₀ hd h 2).trans_eq (sq_abs _))
  have hw : pairLobes v.1 = 0 := by
    rw [pairLobes, hump_eq_zero (by norm_num) (key (by norm_num) h₀ (by norm_num)),
      hump_eq_zero (by norm_num) (key (by norm_num) h₁ (by norm_num)),
      hump_eq_zero (by norm_num) (key (by norm_num) h₂ (by norm_num)),
      hump_eq_zero (by norm_num) (key (by norm_num) h₃ (by norm_num))]
    norm_num
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  show (4 : ℝ) ≤ ((v.2 - (-10 + 6 * pairLobes v.1)) / (2 + 8 * pairLobes v.1)) ^ 2
  rw [hw]
  nlinarith

end FarFloer.HaydenSundberg

end
