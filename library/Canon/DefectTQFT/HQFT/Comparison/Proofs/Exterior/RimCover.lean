/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSolid

/-!
# The sheets of the coupons cover the frontier of the thickened graph

The two copies of the rectangle of each coupon go onto the frontier of the thickened graph.  They
meet only along the edge of the rectangle, a copy with the other, and about the middle of each
arc, the copy towards the inputs at its start with the one towards the outputs at its end.

## Main definitions

* `FieldTheoryResults.CutExterior.narrowed`: the rectangle less the near halves of the strips, narrowed.

## Main results

* `FieldTheoryResults.CutExterior.rimPoint_mem_frontier`: the copies are on the frontier.
* `FieldTheoryResults.CutExterior.rimPoint_eq_cases`: where they meet.
* `FieldTheoryResults.CutExterior.exists_rimPoint_eq`: they cover it.
-/

open Set Complex Topology FieldTheoryResults.SurgeryHQFT HQFTExterior

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {r : ℕ}

/-- The scale that narrows the far half of a strip about a hole to the strip less a hole. -/
def narrowScale (o : ℂ) : ℝ :=
  (2 * ‖o‖ - 1 / 20 - stripWidth) / ‖o‖

open scoped Classical in
/-- The far halves of the strips about the holes narrowed onto the strips. -/
def narrowed (r : ℕ) (z : ℂ) : ℂ :=
  if h : ∃ j : Fin r, ‖z - (j : ℕ)‖ ≤ 1 / 16 then
    (h.choose : ℕ) + narrowScale (z - (h.choose : ℕ)) • (z - (h.choose : ℕ))
  else z

/-- Near a slot the narrowing is the scale about it. -/
theorem narrowed_of_near {z : ℂ} {j : Fin r} (h : ‖z - (j : ℕ)‖ ≤ 1 / 16) :
    narrowed r z = (j : ℕ) + narrowScale (z - (j : ℕ)) • (z - (j : ℕ)) := by
  have h' : ∃ j : Fin r, ‖z - (j : ℕ)‖ ≤ 1 / 16 := ⟨j, h⟩
  rw [narrowed, dif_pos h', slot_eq_of_near (i := h'.choose) (j := j)
    (h'.choose_spec.trans_lt (by norm_num)) (h.trans (by norm_num))]

/-- Away from the slots nothing is narrowed. -/
theorem narrowed_of_far {z : ℂ} (h : ∀ j : Fin r, 1 / 16 < ‖z - (j : ℕ)‖) : narrowed r z = z :=
  dif_neg fun ⟨j, hj⟩ => (h j).not_ge hj

/-- The narrowed strip has this radius. -/
theorem norm_narrowScale_smul {o : ℂ} (h : 1 / 20 + stripWidth / 2 ≤ ‖o‖) :
    ‖narrowScale o • o‖ = 2 * ‖o‖ - 1 / 20 - stripWidth := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [norm_smul, Real.norm_eq_abs, narrowScale,
    abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)), div_mul_cancel₀ _ (by linarith)]

/-- Near a slot is in the rectangle less the holes. -/
theorem mem_couponPage_of_near {z : ℂ} (j : Fin r) (h₀ : 1 / 20 ≤ ‖z - (j : ℕ)‖)
    (h₁ : ‖z - (j : ℕ)‖ ≤ 1 / 16) : z ∈ couponPage r := by
  obtain ⟨e₁, e₂⟩ := coords_of_near h₁
  obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
  have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨by linarith, by linarith⟩, e₁.trans (by norm_num), fun i => ?_⟩
  by_contra hi
  rw [not_le] at hi
  obtain rfl : i = j := slot_eq_of_near (hi.trans (by norm_num)) (h₁.trans (by norm_num))
  linarith

/-- **The narrowed rectangle is the rectangle less the holes.** -/
theorem narrowed_spec {z : ℂ} (hz : z ∈ couponPage r)
    (h : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    narrowed r z ∈ couponPage r ∧ ∀ j : Fin r,
      (‖narrowed r z - (j : ℕ)‖ ≤ 1 / 16 ↔ ‖z - (j : ℕ)‖ ≤ 1 / 16) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  by_cases hn : ∃ j : Fin r, ‖z - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    have e : ‖narrowed r z - (j : ℕ)‖ = 2 * ‖z - (j : ℕ)‖ - 1 / 20 - stripWidth := by
      rw [narrowed_of_near hj, add_sub_cancel_left, norm_narrowScale_smul (h j)]
    have hj' : ‖narrowed r z - (j : ℕ)‖ ≤ 1 / 16 := by linarith
    refine ⟨mem_couponPage_of_near j (by linarith [h j]) hj', fun i => ?_⟩
    refine ⟨fun hi => ?_, fun hi => ?_⟩ <;>
      obtain rfl : i = j := slot_eq_of_near (hi.trans_lt (by norm_num))
        (le_trans (by assumption) (by norm_num))
    · exact hj
    · exact hj'
  · push Not at hn
    rw [narrowed_of_far hn]
    exact ⟨hz, fun j => Iff.rfl⟩

/-- The narrowing is injective. -/
theorem narrowed_injective {z z' : ℂ} (hz : z ∈ couponPage r) (hz' : z' ∈ couponPage r)
    (h : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖)
    (h' : ∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z' - (j : ℕ)‖)
    (e : narrowed r z = narrowed r z') : z = z' := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  by_cases hn : ∃ j : Fin r, ‖z - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    have hj' : ‖z' - (j : ℕ)‖ ≤ 1 / 16 :=
      ((narrowed_spec hz' h').2 j).1 (e ▸ ((narrowed_spec hz h).2 j).2 hj)
    rw [narrowed_of_near hj, narrowed_of_near hj', add_right_inj] at e
    have hn := congrArg norm e
    rw [norm_narrowScale_smul (h j), norm_narrowScale_smul (h' j)] at hn
    have hnorm : ‖z - (j : ℕ)‖ = ‖z' - (j : ℕ)‖ := by linarith
    rw [narrowScale, narrowScale, hnorm] at e
    exact sub_left_injective (smul_right_injective ℂ
      (div_pos (by linarith [h' j]) (by linarith [h' j])).ne' e)
  · push Not at hn
    have hn' : ∀ j : Fin r, 1 / 16 < ‖z' - (j : ℕ)‖ := fun j => lt_of_not_ge fun hj =>
      (hn j).not_ge (((narrowed_spec hz h).2 j).1 (e ▸ ((narrowed_spec hz' h').2 j).2 hj))
    rwa [narrowed_of_far hn, narrowed_of_far hn'] at e

/-- Every point of the rectangle less the holes is narrowed from one off the near halves. -/
theorem exists_narrowed_eq {u : ℂ} (hu : u ∈ couponPage r) :
    ∃ z ∈ couponPage r, (∀ j : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) ∧
      narrowed r z = u := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  by_cases hn : ∃ j : Fin r, ‖u - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    have h0 := hu.2.2 j
    set t := (‖u - (j : ℕ)‖ + 1 / 20 + stripWidth) / (2 * ‖u - (j : ℕ)‖) with ht
    have htp : 0 < t := div_pos (by linarith) (by linarith)
    set z := ((j : ℕ) : ℂ) + t • (u - (j : ℕ)) with hz
    have hnz : ‖z - (j : ℕ)‖ = (‖u - (j : ℕ)‖ + 1 / 20 + stripWidth) / 2 := by
      rw [hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htp, ht,
        mul_comm (2 : ℝ), ← div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith)]
    refine ⟨z, mem_couponPage_of_near j (by linarith) (by linarith), fun i => ?_, ?_⟩
    · by_contra hi
      rw [not_le] at hi
      obtain rfl : i = j := slot_eq_of_near (hi.trans (by rw [hw]; norm_num))
        (le_trans (b := 1 / 16) (by linarith) (by norm_num))
      linarith
    · rw [narrowed_of_near (j := j) (by linarith), narrowScale, hnz]
      rw [hz, add_sub_cancel_left, smul_smul, ht]
      have e : (2 * ((‖u - (j : ℕ)‖ + 1 / 20 + stripWidth) / 2) - 1 / 20 - stripWidth) /
          ((‖u - (j : ℕ)‖ + 1 / 20 + stripWidth) / 2) *
          ((‖u - (j : ℕ)‖ + 1 / 20 + stripWidth) / (2 * ‖u - (j : ℕ)‖)) = 1 := by
        field_simp
        ring
      rw [e, one_smul, add_sub_cancel]
  · push Not at hn
    exact ⟨u, hu, fun j => by linarith [hn j], narrowed_of_far hn⟩

/-- The point of the boundary of the square in a direction is on it. -/
theorem squared_mem_side {o : ℂ} (ho : o ≠ 0) :
    |(squared o).re| ≤ 1 / 8 ∧ |(squared o).im| ≤ 1 / 8 ∧
      (|(squared o).re| = 1 / 8 ∨ |(squared o).im| = 1 / 8) := by
  have hm := maxPart_pos ho
  have e : max |(squared o).re| |(squared o).im| = 1 / 8 := by
    rw [squared, maxPart_smul (by positivity)]
    field_simp
  refine ⟨(le_max_left _ _).trans_eq e, (le_max_right _ _).trans_eq e, ?_⟩
  rcases max_choice |(squared o).re| |(squared o).im| with h | h <;> rw [h] at e
  exacts [Or.inl e, Or.inr e]

/-- A tube goes onto long sides of its arc. -/
theorem tubeBox_mem_arcOuter (b : Bool) {o : ℂ} (h₀ : 1 / 20 ≤ ‖o‖)
    (h₁ : ‖o‖ ≤ 1 / 20 + stripWidth / 2) : tubeBox b o ∈ arcOuter := by
  refine ⟨tubeBox_mem b h₀ h₁, ?_⟩
  obtain ⟨-, -, h | h⟩ := squared_mem_side (o := o) (norm_pos_iff.1 (by linarith))
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.1 h with h | h
    · exact Or.inr (Or.inl (by simp only [tubeBox, h]; norm_num))
    · exact Or.inl (by simp only [tubeBox, h]; norm_num)
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.1 h with h | h
    · exact Or.inr (Or.inr (Or.inl (by simp only [tubeBox, h]; norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by simp only [tubeBox, h]; norm_num)))

/-- The place in a tube determines the offset. -/
theorem eq_of_tubeBox_eq {b b' : Bool} {o o' : ℂ} (h : 1 / 20 ≤ ‖o‖) (h' : 1 / 20 ≤ ‖o'‖)
    (e : tubeBox b o = tubeBox b' o') : o = o' ∧ (b = b' ∨ ‖o‖ = 1 / 20) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  simp only [tubeBox, Prod.mk.injEq, add_right_inj] at e
  obtain ⟨e₁, e₂, e₃⟩ := e
  have hsq : squared o = squared o' := Complex.ext (by linarith) (by linarith)
  have hn : ‖o‖ = ‖o'‖ ∧ (b = b' ∨ ‖o‖ = 1 / 20) := by
    rw [hw] at e₂
    cases b <;> cases b' <;> simp only [sheetSign, cond_true, cond_false] at e₂
    · exact ⟨by linarith, Or.inl rfl⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inl rfl⟩
  refine ⟨?_, hn.2⟩
  have ho : o ≠ 0 := norm_pos_iff.1 (by linarith)
  have ho' : o' ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm := maxPart_pos ho
  have hm' := maxPart_pos ho'
  rw [squared, squared] at hsq
  have hpos : ∀ {t : ℝ}, 0 < t → |1 / (8 * t)| = 1 / (8 * t) := fun ht =>
    abs_of_pos (div_pos one_pos (mul_pos (by norm_num) ht))
  have hnorm := congrArg norm hsq
  rw [norm_smul, norm_smul, hn.1, Real.norm_eq_abs, Real.norm_eq_abs, hpos hm, hpos hm'] at hnorm
  rw [mul_right_cancel₀ (norm_ne_zero_iff.2 ho') hnorm] at hsq
  exact smul_right_injective ℂ (div_pos one_pos (mul_pos (by norm_num) hm')).ne' hsq

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A point of a copy is in the near half of a strip, on an arc, or on the narrowed rectangle. -/
theorem rimPoint_cases (c : Fin Γ.coupons) (b : Bool) {z : ℂ} (hz : z ∈ couponPage (Γ.size c)) :
    (∃ j : Fin (Γ.size c), ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2 ∧
      rimPoint Γ c b z = Γ.arc (sideArc Γ c b j) (tubeBox b (z - (j : ℕ)))) ∨
    ((∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) ∧
      rimPoint Γ c b z = Γ.coupon c (pushBox (Γ.size_pos c) (narrowed (Γ.size c) z,
        sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8)))) := by
  by_cases h : ∃ j : Fin (Γ.size c), ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2
  · obtain ⟨j, hj⟩ := h
    exact Or.inl ⟨j, hj, rimPoint_of_tube Γ c b hj.le⟩
  push Not at h
  refine Or.inr ⟨h, ?_⟩
  rw [pushBox_apply]
  by_cases hn : ∃ j : Fin (Γ.size c), ‖z - (j : ℕ)‖ ≤ 1 / 16
  · obtain ⟨j, hj⟩ := hn
    have hR : couponRamp (Γ.size c) (narrowed (Γ.size c) z) = 1 :=
      couponRamp_eq_one j (((narrowed_spec hz h).2 j).2 hj)
    rw [hR, narrowed_of_near hj]
    have e : rimPoint Γ c b z =
        Γ.coupon c (couponBox (Γ.size c) (portPush (Γ.size c) b j (z - (j : ℕ)))) := by
      rcases (h j).lt_or_eq with h' | h'
      · exact rimPoint_of_port Γ c b hj h'
      · rw [rimPoint_of_tube Γ c b h'.ge, arc_eq_coupon_port Γ c b j h'.symm]
    rw [e, portPush, narrowScale, one_div (8 : ℝ)]
  · push Not at hn
    rw [rimPoint_of_far Γ c b hn, narrowed_of_far hn]
    rfl

/-- The coordinates of the narrowed rectangle in the box are on its sides, off the ports. -/
theorem pushBox_sheet_mem (c : Fin Γ.coupons) (b : Bool) {u : ℂ}
    (hu : u ∈ couponPage (Γ.size c)) :
    pushBox (Γ.size_pos c) (u, sheetSign b * (couponRamp (Γ.size c) u / 8)) ∈
      couponOuter (Γ.size c) := by
  refine (pushBox_mem_couponOuter_iff _ _).2 ⟨hu, ?_⟩
  show 8 * |sheetSign b * (couponRamp (Γ.size c) u / 8)| = couponRamp (Γ.size c) u
  rw [abs_sheetSign_mul b (by linarith [(couponRamp_mem (Γ.size c) u).1])]
  ring

/-- **The copies are on the frontier of the thickened graph.** -/
theorem rimPoint_mem_frontier (c : Fin Γ.coupons) (b : Bool) {z : ℂ}
    (hz : z ∈ couponPage (Γ.size c)) : rimPoint Γ c b z ∈ frontier (graphBody Γ) := by
  rw [frontier_graphBody]
  rcases rimPoint_cases Γ c b hz with ⟨j, hj, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _
      (tubeBox_mem_arcOuter b (hz.2.2 j) hj.le)⟩)
  · exact Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
      (pushBox_sheet_mem Γ c b (narrowed_spec hz h).1)⟩)

/-- **The two copies agree on the edge of the rectangle.** -/
theorem rimPoint_eq_of_ramp (c : Fin Γ.coupons) (b b' : Bool) {z : ℂ}
    (hR : couponRamp (Γ.size c) z = 0) : rimPoint Γ c b z = rimPoint Γ c b' z := by
  have hfar : ∀ j : Fin (Γ.size c), 1 / 16 < ‖z - (j : ℕ)‖ := fun j => lt_of_not_ge fun hj =>
    zero_ne_one (hR.symm.trans (couponRamp_eq_one j hj))
  simp [rimPoint_of_far Γ c _ hfar, farPush, hR]

/-- **The copies meet about the middle of an arc.** -/
theorem rimPoint_eq_of_perm {c c' : Fin Γ.coupons} {j : Fin (Γ.size c)} {j' : Fin (Γ.size c')}
    (h : Γ.perm ⟨c, j⟩ = ⟨c', j'⟩) {o : ℂ} (ho : ‖o‖ = 1 / 20) :
    rimPoint Γ c false ((j : ℕ) + o) = rimPoint Γ c' true ((j' : ℕ) + o) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [rimPoint_of_tube Γ c false (j := j) (by rw [add_sub_cancel_left, ho, hw]; norm_num),
    rimPoint_of_tube Γ c' true (j := j') (by rw [add_sub_cancel_left, ho, hw]; norm_num)]
  simp [sideArc, tubeBox, sheetSign, ho, ← h]

/-- Only ends of a tube are on a coupon. -/
theorem tube_ne_coupon {c c' : Fin Γ.coupons} {b : Bool} {j : Fin (Γ.size c)} {o : ℂ}
    (h₀ : 1 / 20 ≤ ‖o‖) (h₁ : ‖o‖ < 1 / 20 + stripWidth / 2) {y : ℝ × ℝ × ℝ} (hy : y ∈ box) :
    Γ.arc (sideArc Γ c b j) (tubeBox b o) ≠ Γ.coupon c' y := by
  intro e
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rcases Γ.arc_coupon _ c' _ (tubeBox_mem b h₀ h₁.le) _ hy e with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp only [tubeBox, hw] at h <;> cases b <;>
      simp only [sheetSign, cond_true, cond_false] at h <;> linarith

/-- **Where the copies meet**: a point with itself in the other copy on the edge of the
rectangle, and the middle of an arc from its two ends. -/
theorem rimPoint_eq_cases {c c' : Fin Γ.coupons} {b b' : Bool} {z z' : ℂ}
    (hz : z ∈ couponPage (Γ.size c)) (hz' : z' ∈ couponPage (Γ.size c'))
    (e : rimPoint Γ c b z = rimPoint Γ c' b' z') :
    (c = c' ∧ z = z' ∧ (b = b' ∨ couponRamp (Γ.size c) z = 0)) ∨
      ∃ (j : Fin (Γ.size c)) (j' : Fin (Γ.size c')), ‖z - (j : ℕ)‖ = 1 / 20 ∧
        z - (j : ℕ) = z' - (j' : ℕ) ∧
        ((b = false ∧ b' = true ∧ Γ.perm ⟨c, j⟩ = ⟨c', j'⟩) ∨
          (b = true ∧ b' = false ∧ Γ.perm ⟨c', j'⟩ = ⟨c, j⟩)) := by
  rcases rimPoint_cases Γ c b hz with ⟨j, hj, e₁⟩ | ⟨h, e₁⟩ <;>
    rcases rimPoint_cases Γ c' b' hz' with ⟨j', hj', e₂⟩ | ⟨h', e₂⟩ <;> rw [e₁, e₂] at e
  · have p₁ := tubeBox_mem b (hz.2.2 j) hj.le
    have p₂ := tubeBox_mem b' (hz'.2.2 j') hj'.le
    have ha : sideArc Γ c b j = sideArc Γ c' b' j' := by_contra fun hne =>
      (Γ.arc_disjoint _ _ hne).ne_of_mem (mem_image_of_mem _ p₁) (mem_image_of_mem _ p₂) e
    rw [← ha] at e
    obtain ⟨C⟩ := exists_boxChart (Γ.isBoxEmbedding_arc (sideArc Γ c b j))
    obtain ⟨ho, hb⟩ := eq_of_tubeBox_eq (hz.2.2 j) (hz'.2.2 j')
      (C.injOn (C.box_subset p₁) (C.box_subset p₂) e)
    by_cases hbb : b = b'
    · subst hbb
      have hcj : (⟨c, j⟩ : Γ.Arc) = ⟨c', j'⟩ := by
        cases b <;> simp only [sideArc, cond_true, cond_false] at ha
        · exact ha
        · exact Γ.perm.symm.injective ha
      obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hcj
      obtain rfl := eq_of_heq hj
      exact Or.inl ⟨rfl, sub_left_injective ho, Or.inl rfl⟩
    · refine Or.inr ⟨j, j', hb.resolve_left hbb, ho, ?_⟩
      cases b <;> cases b' <;> simp only [sideArc, cond_true, cond_false] at ha
      · exact absurd rfl hbb
      · exact Or.inl ⟨rfl, rfl, Γ.perm.eq_symm_apply.1 ha⟩
      · exact Or.inr ⟨rfl, rfl, Γ.perm.eq_symm_apply.1 ha.symm⟩
      · exact absurd rfl hbb
  · exact absurd e (tube_ne_coupon Γ (hz.2.2 j) hj
      (pushBox_sheet_mem Γ c' b' (narrowed_spec hz' h').1).1)
  · exact absurd e.symm (tube_ne_coupon Γ (hz'.2.2 j') hj'
      (pushBox_sheet_mem Γ c b (narrowed_spec hz h).1).1)
  · have y₁ := (pushBox_sheet_mem Γ c b (narrowed_spec hz h).1).1
    have y₂ := (pushBox_sheet_mem Γ c' b' (narrowed_spec hz' h').1).1
    obtain rfl : c = c' := by_contra fun hne =>
      (Γ.coupon_disjoint _ _ hne).ne_of_mem (mem_image_of_mem _ y₁) (mem_image_of_mem _ y₂) e
    obtain ⟨C⟩ := exists_boxChart (Γ.isBoxEmbedding_coupon c)
    have hx := (pushBox (Γ.size_pos c)).injective
      (C.injOn (C.box_subset y₁) (C.box_subset y₂) e)
    simp only [Prod.mk.injEq] at hx
    obtain rfl := narrowed_injective hz hz' h h' hx.1
    refine Or.inl ⟨rfl, rfl, ?_⟩
    by_cases hR : couponRamp (Γ.size c) (narrowed (Γ.size c) z) = 0
    · have hfar : ∀ j : Fin (Γ.size c), 1 / 16 < ‖z - (j : ℕ)‖ := fun j => lt_of_not_ge fun hj =>
        zero_ne_one (hR.symm.trans (couponRamp_eq_one j (((narrowed_spec hz h).2 j).2 hj)))
      exact Or.inr (by rwa [narrowed_of_far hfar] at hR)
    · refine Or.inl ?_
      cases b <;> cases b' <;> simp [sheetSign] at hx ⊢ <;> exact hR (by linarith [hx])

/-- **The copies cover the frontier of the thickened graph.** -/
theorem exists_rimPoint_eq {q : W.W} (hq : q ∈ frontier (graphBody Γ)) :
    ∃ (c : Fin Γ.coupons) (b : Bool), ∃ z ∈ couponPage (Γ.size c), rimPoint Γ c b z = q := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [frontier_graphBody] at hq
  rcases hq with hq | hq <;> simp only [mem_iUnion] at hq
  · obtain ⟨c, y, hy, rfl⟩ := hq
    set x := (pushBox (Γ.size_pos c)).symm y with hx
    rw [← (pushBox (Γ.size_pos c)).apply_symm_apply y, ← hx,
      pushBox_mem_couponOuter_iff] at hy
    obtain ⟨z, hz, hfar, hzu⟩ := exists_narrowed_eq hy.1
    set b := decide (x.2 < 0) with hb
    have hT : sheetSign b * (couponRamp (Γ.size c) x.1 / 8) = x.2 := by
      rcases lt_or_ge x.2 0 with h | h
      · rw [hb, decide_eq_true h, ← hy.2, abs_of_neg h]
        simp [sheetSign]
        ring
      · rw [hb, decide_eq_false h.not_gt, ← hy.2, abs_of_nonneg h]
        simp [sheetSign]
    have hkey : ∀ b, rimPoint Γ c b z = Γ.coupon c (pushBox (Γ.size_pos c) (narrowed (Γ.size c) z,
        sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8))) := fun b => by
      rcases rimPoint_cases Γ c b hz with ⟨j, hj, -⟩ | ⟨-, e⟩
      · exact absurd hj (hfar j).not_gt
      · exact e
    refine ⟨c, b, z, hz, ?_⟩
    rw [hkey, hzu, hT, show (x.1, x.2) = x from rfl, hx, Homeomorph.apply_symm_apply]
  · obtain ⟨⟨c, j⟩, p, ⟨⟨hp₁, hp₂, hp₃⟩, hside⟩, rfl⟩ := hq
    set v : ℂ := ⟨(p.1 - 1 / 2) / 4, -p.2.2 / 8⟩ with hv
    have hm : max |v.re| |v.im| = 1 / 8 := by
      have a : |(p.1 - 1 / 2) / 4| ≤ 1 / 8 :=
        abs_le.2 ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
      have a' : |-p.2.2 / 8| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hp₃.2], by linarith [hp₃.1]⟩
      refine le_antisymm (max_le a a') ?_
      rcases hside with h | h | h | h
      · exact le_max_of_le_left (by simp [hv, h]; norm_num)
      · exact le_max_of_le_left (by simp [hv, h]; norm_num)
      · exact le_max_of_le_right (by simp [hv, h])
      · exact le_max_of_le_right (by simp [hv, h]; norm_num)
    have hv0 : v ≠ 0 := fun e => by rw [e] at hm; norm_num at hm
    have key : ∀ (a : Γ.Arc) (b : Bool) (s : ℝ), 0 ≤ s → s ≤ 1 / 2 →
        p.2.1 = 1 / 2 + sheetSign b * s → sideArc Γ a.1 b a.2 = ⟨c, j⟩ →
        ∃ (c' : Fin Γ.coupons) (b : Bool), ∃ z ∈ couponPage (Γ.size c'),
          rimPoint Γ c' b z = Γ.arc ⟨c, j⟩ p := by
      intro a b s hs₀ hs₁ hp ha
      set ρ := 1 / 20 + stripWidth * s with hρ
      set o := (ρ / ‖v‖) • v with ho
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hρ₀ : 0 < ρ := by rw [hρ, hw]; linarith
      have hno : ‖o‖ = ρ := by
        rw [ho, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ₀ hvn),
          div_mul_cancel₀ _ hvn.ne']
      have hρ₁ : ρ ≤ 1 / 20 + stripWidth / 2 := by rw [hρ, hw]; linarith
      refine ⟨a.1, b, ((a.2 : ℕ) : ℂ) + o, mem_couponPage_of_near a.2 ?_ ?_, ?_⟩
      · rw [add_sub_cancel_left, hno, hρ, hw]; linarith
      · rw [add_sub_cancel_left, hno]; rw [hw] at hρ₁; linarith
      rw [rimPoint_of_tube Γ a.1 b (j := a.2) (by rw [add_sub_cancel_left, hno]; exact hρ₁),
        add_sub_cancel_left, ha]
      refine congrArg (Γ.arc ⟨c, j⟩) ?_
      have hsv : squared o = v := by
        rw [ho, squared_smul (div_pos hρ₀ hvn), squared, hm]
        norm_num
      rw [tubeBox, hsv, hno, hρ, add_sub_cancel_left, mul_div_cancel_left₀ s (by rw [hw]; norm_num),
        ← hp, hv]
      exact Prod.ext (by dsimp only; ring) (Prod.ext rfl (by dsimp only; ring))
    rcases le_total (1 / 2) p.2.1 with h | h
    · exact key ⟨c, j⟩ false (p.2.1 - 1 / 2) (by linarith) (by linarith [hp₂.2])
        (by simp [sheetSign]) rfl
    · exact key (Γ.perm ⟨c, j⟩) true (1 / 2 - p.2.1) (by linarith) (by linarith [hp₂.1])
        (by simp [sheetSign]) (Γ.perm.symm_apply_apply _)

end FieldTheoryResults.CutExterior

end
