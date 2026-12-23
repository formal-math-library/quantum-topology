/-
The order of the points of one height in the picture of the two caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.PictureHeights

/-!
# The order along the levels of the picture

At each height the points of the picture of the two caps, with legs that turn once at most, stand
in the order of the sideways curves of the handle.

## Main results

* `DefectTQFT.FRS.sameOrder_picture`: two points of ribbons.
* `DefectTQFT.FRS.sameOrder_box`: a point of a ribbon and one of a rectangle.
-/

open Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

variable {r : ℝ → ℝ} {τ : ℝ}

/-- A point of a leg is further out than every point of the line of its height. -/
theorem IsHandleRadius.arch_lt_leg (hr : IsHandleRadius r) {t q φ : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hq : 0 ≤ q) (hφ : φ ∈ Icc archStart archFinish)
    (e : (legPoint r q t).2 = (capArchPoint r φ).2) :
    (capArchPoint r φ).1 < (legPoint r q t).1 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hζ := hr.toIsLineRadius.legPoint_snd_pos (q := q) ht'
  have hr0 : 0 < r φ := (show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1
  have hs := archStart_mem
  have hf := archFinish_mem
  have hπ := pi_pos
  have hφπ : φ < π := by
    by_contra hc
    have : r φ * sin φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (by
      rw [show sin φ = -sin (φ - π) by rw [sin_sub_pi, neg_neg]]
      exact neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.1 hc])
        (by linarith [hφ.2, hf.2])))
    rw [e] at hζ
    exact absurd hζ (not_lt.2 this)
  have hφ0 : 0 < φ := by linarith [hφ.1, hs.1]
  have hsin := sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [legPoint_fst, e]
  show r φ * cos φ < q * (r φ * sin φ)
  rcases le_or_gt φ (π / 2) with h | h
  · have hq' : 0 ≤ cos φ / sin φ := div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, h⟩) hsin.le
    have hlt : cos φ / sin φ < q := hr.cot_lt_of_height_eq ht' ht.2 hq (by
      rw [legPoint_one, cotAngle_cot ⟨hφ0, hφπ⟩, e])
    calc r φ * cos φ = cos φ / sin φ * (r φ * sin φ) := by field_simp
      _ < _ := mul_lt_mul_of_pos_right hlt (mul_pos hr0 hsin)
  · have h1 : r φ * cos φ < 0 := mul_neg_of_pos_of_neg hr0
      (cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hφπ]))
    have h2 : 0 ≤ q * (r φ * sin φ) := by positivity
    linarith

/-- Low on the line beyond the coupons is left of the middle. -/
theorem IsHandleRadius.arch_neg (hr : IsHandleRadius r) {φ : ℝ}
    (hφ : φ ∈ Ioc archStart archFinish) (h : r φ * sin φ ≤ 3 / 8) :
    (capArchPoint r φ).1 < 0 := by
  have hf := archFinish_mem
  have hπ := pi_pos
  have : 3 * π / 4 < φ := by
    by_contra hc
    linarith [hr.height_gt ⟨hφ.1, not_lt.1 hc⟩]
  exact mul_neg_of_pos_of_neg ((show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1)
    (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hφ.2, hf.2]))

/-- A point of a leg low over the chord is beside the straight part of the line. -/
theorem IsHandleRadius.leg_gt_straight (hr : IsHandleRadius r) {t q : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hq : 0 ≤ q) (h : (legPoint r q t).2 ≤ 41 / 195) : 2 / 5 < (legPoint r q t).1 := by
  set ζ := (legPoint r q t).2 with hζ'
  have hζ : 0 < ζ := hr.toIsLineRadius.legPoint_snd_pos ⟨ht.1, ht.2.le⟩
  have hc : 1 / 2 ≤ cos (arctan (5 / 2 * ζ)) := by
    have h2 : √(1 + (5 / 2 * ζ) ^ 2) ≤ 2 := by
      rw [sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith⟩
    rw [cos_arctan, le_div_iff₀ (by positivity)]
    linarith
  have e := hr.toIsLineRadius.archPoint_of_cos hc
  rw [tan_arctan] at e
  have hmem : arctan (5 / 2 * ζ) ∈ Icc (0 : ℝ) (π / 2) :=
    ⟨arctan_nonneg.2 (by positivity), (arctan_lt_pi_div_two _).le⟩
  have hpos : 0 < arctan (5 / 2 * ζ) := by
    rw [← arctan_zero]
    exact arctan_strictMono (by positivity)
  set q' := cos (arctan (5 / 2 * ζ)) / sin (arctan (5 / 2 * ζ))
  have hang : cotAngle q' = arctan (5 / 2 * ζ) :=
    cotAngle_cot ⟨hpos, by linarith [hmem.2, pi_pos]⟩
  have hlt : q' < q := hr.cot_lt_of_height_eq ⟨ht.1, ht.2.le⟩ ht.2 hq (by
    rw [legPoint_one, hang, e, ← hζ']
    ring)
  have hx : q' * ζ = 2 / 5 := by
    have h1 := congrArg Prod.fst (legPoint_one r q')
    have h2 := congrArg Prod.snd (legPoint_one r q')
    rw [hang, e] at h1 h2
    rw [legPoint_fst, h2] at h1
    dsimp only at h1
    linear_combination h1
  rw [legPoint_fst]
  linarith [mul_lt_mul_of_pos_right hlt hζ]

/-- A step separates the sides of the turn inside it. -/
theorem smoothStep_lt_of_turn {w : ℝ → ℝ} {a b c s s' : ℝ} (hc : c ∈ Ioo a b)
    (hw : ContinuousOn w (Icc 0 1)) (hleft : ∀ x ∈ Ioo (0 : ℝ) c, deriv w x ≠ 0)
    (hright : ∀ x ∈ Ioo c 1, deriv w x ≠ 0) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : s < s') (e : w s = w s') :
    s < c ∧ c < s' ∧ smoothStep a b s < smoothStep a b s' := by
  obtain ⟨x, hx, h0⟩ := exists_deriv_eq_zero h (hw.mono (Icc_subset_Icc hs.1 hs'.2)) e
  have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hx.1, hx.2.trans_le hs'.2⟩
  rcases lt_trichotomy x c with hlt | rfl | hlt
  · exact absurd h0 (hleft x ⟨hx0.1, hlt⟩)
  · exact ⟨hx.1, hx.2, smoothStep_lt (hc.1.trans hc.2) hc hx.1 hx.2.le⟩
  · exact absurd h0 (hright x ⟨hlt, hx0.2⟩)

/-- The turns of the picture. -/
theorem exists_pictureTurns (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    ∃ c₁ ∈ Ioo (20 / 29 - 1 / 10 : ℝ) (20 / 29 + 1 / 10),
      ∃ c₂ ∈ Ioo (4 / 13 - 1 / 5 : ℝ) (4 / 13 + 1 / 5), ∃ c₄ ∈ Ioo (1 / 2 : ℝ) (7 / 8),
        ((∀ x ∈ Icc (0 : ℝ) 1, x ≠ c₁ → deriv (turnPictureHeight r τ 1) x ≠ 0) ∧
          deriv (fun s => (picturePoint r turnCot τ 1 s).1) c₁ < 0) ∧
        ((∀ x ∈ Icc (0 : ℝ) 1, x ≠ c₂ → deriv (turnPictureHeight r τ 2) x ≠ 0) ∧
          archStart + (archFinish - archStart) * c₂ = π / 2 ∧
          deriv (fun s => (picturePoint r turnCot τ 2 s).1) c₂ < 0) ∧
        ((∀ x ∈ Icc (0 : ℝ) 1, x ≠ c₄ → deriv (turnPictureHeight r τ 4) x ≠ 0) ∧
          archFinish + (archStart - archFinish) * c₄ = π / 2 ∧
          0 < deriv (fun s => (picturePoint r turnCot τ 4 s).1) c₄) := by
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  have hτ' : 0 < legEnd false - τ := by simp [legEnd]; linarith [hτ.2]
  obtain ⟨t₀, ht₀, hturn, hin⟩ := exists_lowerTurn hr
  set c₁ := (t₀ - τ) / (legEnd false - τ)
  set c₂ := (π / 2 - archStart) / (archFinish - archStart)
  have e₁ : legDepth false τ c₁ = t₀ := by
    simp only [legDepth, c₁]
    field_simp [hτ'.ne']
    ring
  have e₂ : archStart + (archFinish - archStart) * c₂ = π / 2 := by
    simp only [c₂]
    field_simp [hL.ne']
    ring
  have e₄ : archFinish + (archStart - archFinish) * (1 - c₂) = π / 2 := by linear_combination e₂
  have hX : ∀ φ, HasDerivAt (fun φ => r φ * cos φ)
      (deriv r φ * cos φ + r φ * -sin φ) φ := fun φ =>
    ((hr.smooth.differentiable (by simp) φ).hasDerivAt).mul (hasDerivAt_cos φ)
  have hr0 : 0 < r (π / 2) := (show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem _).1
  refine ⟨c₁, ?_, c₂, ?_, 1 - c₂, ?_, ⟨fun x hx hne => ?_, ?_⟩, ⟨fun x hx hne => ?_, e₂, ?_⟩,
    ⟨fun x hx hne => ?_, e₄, ?_⟩⟩
  · simp only [legEnd, if_neg Bool.false_ne_true] at hτ' ⊢
    simp only [c₁, legEnd, if_neg Bool.false_ne_true]
    constructor
    · rw [lt_div_iff₀ hτ']
      nlinarith [ht₀.1, hτ.1, hτ.2]
    · rw [div_lt_iff₀ hτ']
      nlinarith [ht₀.2, hτ.1, hτ.2]
  · constructor
    · rw [lt_div_iff₀ hL]
      linarith [hs0.2, hf0.2]
    · rw [div_lt_iff₀ hL]
      linarith [hs0.1, hf0.1]
  · constructor
    · rw [lt_sub_comm, div_lt_iff₀ hL]
      linarith [hs0.1, hf0.1]
    · rw [sub_lt_comm, lt_div_iff₀ hL]
      linarith [hs0.2, hf0.2]
  · have h := deriv_turnPictureHeight_leg (τ := τ) hr false x
    rw [side_eq_neg_one] at h
    rw [show turnPictureHeight r τ 1 = fun s =>
      (capGrid false (legPoint r (turnCot false (legDepth false τ s)) (legDepth false τ s))).2
      from rfl, h]
    have hd : legDepth false τ x ∈ Icc (0 : ℝ) (4 / 5) := by
      exact ⟨(leg_mem false hτ hx).1.1, by simpa [legEnd] using (legDepth_mem false hτ hx).1.2⟩
    refine mul_ne_zero (by norm_num) (mul_ne_zero hτ'.ne' ?_)
    rcases lt_trichotomy (legDepth false τ x) t₀ with hlt | heq | hgt
    · exact ((hturn _ hd).1 hlt).ne
    · refine absurd ?_ hne
      rw [← e₁] at heq
      simpa [legDepth, hτ'.ne'] using heq
    · exact ((hturn _ hd).2 hgt).ne'
  · have hd : HasDerivAt (legDepth false τ) (legEnd false - τ) c₁ :=
      (((hasDerivAt_id c₁).const_mul (legEnd false - τ)).const_add τ).congr_deriv (by ring)
    have hx := (((isLegCot_turnCot false).contDiff_legPoint hr.toIsLineRadius).fst
      |>.differentiable (by simp) (legDepth false τ c₁)).hasDerivAt
    have h := ((HasDerivAt.comp (h₂ := fun t => (legPoint r (turnCot false t) t).1) c₁ hx
      hd).const_mul 25).const_add 20
    rw [show (fun s => (picturePoint r turnCot τ 1 s).1) = fun s => 20 + 25 * (legPoint r
      (turnCot false (legDepth false τ s)) (legDepth false τ s)).1 from rfl]
    refine lt_of_eq_of_lt h.deriv ?_
    rw [e₁]
    nlinarith [mul_neg_of_pos_of_neg hτ' hin]
  · have h := deriv_turnPictureHeight_arch hr false archStart (archFinish - archStart) x
    rw [side_eq_neg_one] at h
    rw [show turnPictureHeight r τ 2 = fun s =>
      (capGrid false (capArchPoint r (archStart + (archFinish - archStart) * s))).2 from rfl, h]
    refine mul_ne_zero (by norm_num) (mul_ne_zero hL.ne' ?_)
    have hm := archAngle_mem hx
    rcases lt_trichotomy (archStart + (archFinish - archStart) * x) (π / 2) with hlt | heq | hgt
    · exact (hr.rise _ (cos_pos_of_mem_Ioo ⟨by linarith [hm.1, hs0.1], hlt⟩)).ne'
    · refine absurd ?_ hne
      rw [← e₂] at heq
      simpa [hL.ne'] using heq
    · exact (hr.fall (cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hm.2, hf0.2]))).ne
  · have hd : HasDerivAt (fun s => archStart + (archFinish - archStart) * s)
        (archFinish - archStart) c₂ :=
      (((hasDerivAt_id c₂).const_mul _).const_add archStart).congr_deriv (by ring)
    have h := ((HasDerivAt.comp (h₂ := fun φ => r φ * cos φ) c₂ (hX _) hd).const_mul 25).const_add
      20
    rw [show (fun s => (picturePoint r turnCot τ 2 s).1) = fun s => 20 + 25 *
      (r (archStart + (archFinish - archStart) * s) *
        cos (archStart + (archFinish - archStart) * s)) from rfl]
    refine lt_of_eq_of_lt h.deriv ?_
    rw [e₂, cos_pi_div_two, sin_pi_div_two]
    nlinarith [mul_pos hL hr0]
  · have h := deriv_turnPictureHeight_arch hr true archFinish (archStart - archFinish) x
    rw [side_eq_one] at h
    rw [show turnPictureHeight r τ 4 = fun s =>
      (capGrid true (capArchPoint r (archFinish + (archStart - archFinish) * s))).2 from rfl, h]
    refine mul_ne_zero (by norm_num) (mul_ne_zero (by linarith) ?_)
    have hm := archAngle_mem (s := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hφ : archStart + (archFinish - archStart) * (1 - x) =
        archFinish + (archStart - archFinish) * x := by ring
    rw [hφ] at hm
    rcases lt_trichotomy (archFinish + (archStart - archFinish) * x) (π / 2) with hlt | heq | hgt
    · exact (hr.rise _ (cos_pos_of_mem_Ioo ⟨by linarith [hm.1, hs0.1], hlt⟩)).ne'
    · refine absurd ?_ hne
      rw [← e₄] at heq
      simpa [sub_ne_zero.2 (show archStart ≠ archFinish by linarith)] using heq
    · exact (hr.fall (cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hm.2, hf0.2]))).ne
  · have hd : HasDerivAt (fun s => archFinish + (archStart - archFinish) * s)
        (archStart - archFinish) (1 - c₂) :=
      (((hasDerivAt_id (1 - c₂)).const_mul _).const_add archFinish).congr_deriv (by ring)
    have h := ((HasDerivAt.comp (h₂ := fun φ => r φ * cos φ) (1 - c₂) (hX _) hd).const_mul
      25).const_add 20
    rw [show (fun s => (picturePoint r turnCot τ 4 s).1) = fun s => 20 + 25 *
      (r (archFinish + (archStart - archFinish) * s) *
        cos (archFinish + (archStart - archFinish) * s)) from rfl]
    refine lt_of_lt_of_eq ?_ h.deriv.symm
    rw [e₄, cos_pi_div_two, sin_pi_div_two]
    nlinarith [mul_pos hL hr0]


/-- The lower edge and the lower leg. -/
theorem sameOrder_zero_one (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : turnPictureHeight r τ 0 s = turnPictureHeight r τ 1 s') :
    SameOrder (picturePoint r turnCot τ 0 s).1 (picturePoint r turnCot τ 1 s').1
      (handleAcross 0 s) (handleAcross 1 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  obtain ⟨a0, -⟩ := H.bounds hs
  have hx : 1 / 16 ≤ s' := by
    by_contra hc
    linarith [H.above₁ s' ⟨hs'.1, (not_le.1 hc).le⟩ 0 (left_mem_Icc.2 zero_le_one), a0.2.1]
  refine Or.inl ⟨?_, ?_⟩
  · have h := a0.2.1
    rw [e, turnPictureHeight_one] at h
    show (30 : ℝ) < 20 + 25 * (legPoint r _ _).1
    have := hr.leg_gt_straight (leg_mem false hτ hs').1 (leg_mem false hτ hs').2
      (by simp [pictureLow, pictureBox] at h; linarith)
    linarith
  · show (30 : ℝ) < _
    linarith [(handleAcross_one s').2.1 hx]

/-- The lower edge and the lower line. -/
theorem sameOrder_zero_two (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : turnPictureHeight r τ 0 s = turnPictureHeight r τ 2 s') :
    SameOrder (picturePoint r turnCot τ 0 s).1 (picturePoint r turnCot τ 2 s').1
      (handleAcross 0 s) (handleAcross 2 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  obtain ⟨a0, -⟩ := H.bounds hs
  have hx : 4 / 13 < s' := by
    by_contra hc
    rcases hs'.1.eq_or_lt with h | h
    · rw [← h] at e
      linarith [a0.2.1]
    · linarith [H.high₂ s' ⟨h, not_lt.1 hc⟩, a0.2.1]
  refine Or.inr ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 30
    have h := a0.2.1
    rw [e, turnPictureHeight_two] at h
    simp only [pictureLow, pictureBox] at h
    have := hr.arch_neg (φ := archStart + (archFinish - archStart) * s')
      ⟨by linarith [mul_pos hL (show 0 < s' by linarith)], (archAngle_mem hs').2⟩
      (by simp only [capArchPoint] at h; linarith)
    linarith
  · show _ < (30 : ℝ)
    linarith [(handleAcross_two s').2.2.2.1 hx.le]

/-- The lower leg and the lower line. -/
theorem sameOrder_one_two (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : turnPictureHeight r τ 1 s = turnPictureHeight r τ 2 s') :
    SameOrder (picturePoint r turnCot τ 1 s).1 (picturePoint r turnCot τ 2 s').1
      (handleAcross 1 s) (handleAcross 2 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hx : 1 / 16 ≤ s := by
    by_contra hc
    exact absurd e (H.above₁ s ⟨hs.1, (not_le.1 hc).le⟩ s' hs').ne'
  refine Or.inr ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 20 + 25 * (legPoint r _ _).1
    rw [turnPictureHeight_one, turnPictureHeight_two] at e
    linarith [hr.arch_lt_leg (leg_mem false hτ hs).1 (leg_mem false hτ hs).2 (archAngle_mem hs')
      (by linarith)]
  · linarith [(handleAcross_one s).2.1 hx, (handleAcross_two s').1.2]

/-- The upper leg and the upper line. -/
theorem sameOrder_three_four (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : turnPictureHeight r τ 3 s = turnPictureHeight r τ 4 s') :
    SameOrder (picturePoint r turnCot τ 3 s).1 (picturePoint r turnCot τ 4 s').1
      (handleAcross 3 s) (handleAcross 4 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hx : 2 / 5 < s := by
    by_contra hc
    exact absurd e (H.above₄ s ⟨hs.1, not_lt.1 hc⟩ s' hs').ne
  refine Or.inr ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 20 + 25 * (legPoint r _ _).1
    rw [turnPictureHeight_three, turnPictureHeight_four] at e
    linarith [hr.arch_lt_leg (leg_mem true hτ hs).1 (leg_mem true hτ hs).2
      (archAngle_flip_mem hs') (by linarith)]
  · linarith [(handleAcross_three s).2 hx.le, (handleAcross_four s').1.2]

/-- The upper line and the upper edge. -/
theorem sameOrder_four_five (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : turnPictureHeight r τ 4 s = turnPictureHeight r τ 5 s') :
    SameOrder (picturePoint r turnCot τ 4 s).1 (picturePoint r turnCot τ 5 s').1
      (handleAcross 4 s) (handleAcross 5 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  obtain ⟨-, -, -, -, -, b5⟩ := H.bounds hs'
  have hx : s < 11 / 16 := by
    by_contra hc
    rcases hs.2.eq_or_lt with h | h
    · rw [h] at e
      linarith [b5.1]
    · linarith [H.low₄ s ⟨not_lt.1 hc, h⟩, b5.1]
  refine Or.inl ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 30
    have h := b5.1
    rw [← e, turnPictureHeight_four] at h
    simp only [pictureHigh, pictureBox] at h
    have := hr.arch_neg (φ := archFinish + (archStart - archFinish) * s)
      ⟨by rw [archAngle_flip]; linarith [mul_pos hL (show 0 < 1 - s by linarith)],
        (archAngle_flip_mem hs).2⟩
      (by simp only [capArchPoint] at h; linarith)
    linarith
  · show _ < (30 : ℝ)
    linarith [(handleAcross_four s).2.2.2.1 hx.le]

/-- The two branches of the lower leg. -/
theorem sameOrder_one_one (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hlt : s < s')
    (e : turnPictureHeight r τ 1 s = turnPictureHeight r τ 1 s') :
    SameOrder (picturePoint r turnCot τ 1 s).1 (picturePoint r turnCot τ 1 s').1
      (handleAcross 1 s) (handleAcross 1 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  obtain ⟨c₁, hc₁, c₂, hc₂, c₄, hc₄, ⟨d₁, -⟩, ⟨d₂, q₂, -⟩, ⟨d₄, q₄, -⟩⟩ :=
    exists_pictureTurns hr hτ
  obtain ⟨hx, hy, hstep⟩ := smoothStep_lt_of_turn (b := 20 / 29 + 1 / 10) hc₁
    (H.contDiff 1).continuous.continuousOn
    (fun x hx => d₁ x ⟨hx.1.le, by linarith [hx.2, hc₁.2]⟩ hx.2.ne)
    (fun x hx => d₁ x ⟨by linarith [hx.1, hc₁.1], hx.2.le⟩ hx.1.ne') hs hs' hlt e
  have hxs : 1 / 16 ≤ s := by
    by_contra hc
    have := H.above₁ s ⟨hs.1, (not_le.1 hc).le⟩ 0 (left_mem_Icc.2 zero_le_one)
    rcases hs'.2.eq_or_lt with h | h
    · rw [h] at e
      linarith
    · linarith [H.low₁ s' ⟨by linarith [hc₁.1], h⟩]
  refine Or.inr ⟨?_, ?_⟩
  · show 20 + 25 * (legPoint r _ _).1 < 20 + 25 * (legPoint r _ _).1
    rw [turnPictureHeight_one, turnPictureHeight_one] at e
    have hζ := hr.toIsLineRadius.legPoint_snd_pos (q := turnCot false (legDepth false τ s))
      (Ico_subset_Icc_self (leg_mem false hτ hs).1)
    have h := hr.cot_lt_of_height_eq (t' := legDepth false τ s')
      (q' := turnCot false (legDepth false τ s')) (Ico_subset_Icc_self (leg_mem false hτ hs).1)
      (by simp only [legDepth, legEnd, if_neg Bool.false_ne_true]; nlinarith [hτ.2])
      (leg_mem false hτ hs).2 (by linarith)
    have e' : (legPoint r (turnCot false (legDepth false τ s)) (legDepth false τ s)).2 =
        (legPoint r (turnCot false (legDepth false τ s')) (legDepth false τ s')).2 := by
      linarith
    rw [legPoint_fst, legPoint_fst, ← e']
    linarith [mul_lt_mul_of_pos_right h hζ]
  · simp only [handleAcross]
    rw [smoothStep_of_ge (a := 1 / 30) (t := s) (by norm_num) hxs,
      smoothStep_of_ge (a := 1 / 30) (t := s') (by norm_num) (hxs.trans hlt.le)]
    linarith

/-- The two sides of the lower line. -/
theorem sameOrder_two_two (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hlt : s < s')
    (e : turnPictureHeight r τ 2 s = turnPictureHeight r τ 2 s') :
    SameOrder (picturePoint r turnCot τ 2 s).1 (picturePoint r turnCot τ 2 s').1
      (handleAcross 2 s) (handleAcross 2 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  obtain ⟨c₁, hc₁, c₂, hc₂, c₄, hc₄, ⟨d₁, -⟩, ⟨d₂, q₂, -⟩, ⟨d₄, q₄, -⟩⟩ :=
    exists_pictureTurns hr hτ
  obtain ⟨hx, hy, hstep⟩ := smoothStep_lt_of_turn (b := 4 / 13 + 1 / 5) hc₂
    (H.contDiff 2).continuous.continuousOn
    (fun x hx => d₂ x ⟨hx.1.le, by linarith [hx.2, hc₂.2]⟩ hx.2.ne)
    (fun x hx => d₂ x ⟨by linarith [hx.1, hc₂.1], hx.2.le⟩ hx.1.ne') hs hs' hlt e
  refine Or.inr ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 20 + 25 * (capArchPoint r _).1
    have h1 : (capArchPoint r (archStart + (archFinish - archStart) * s')).1 < 0 :=
      mul_neg_of_pos_of_neg ((show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem _).1)
        (cos_neg_of_pi_div_two_lt_of_lt (by linarith [mul_lt_mul_of_pos_left hy hL])
          (by linarith [(archAngle_mem hs').2, hf0.2]))
    have h2 : 0 < (capArchPoint r (archStart + (archFinish - archStart) * s)).1 :=
      mul_pos ((show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem _).1) (cos_pos_of_mem_Ioo
        ⟨by linarith [(archAngle_mem hs).1, hs0.1], by linarith [mul_lt_mul_of_pos_left hx hL]⟩)
    linarith
  · simp only [handleAcross]
    linarith

/-- The two sides of the upper line. -/
theorem sameOrder_four_four (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hlt : s < s')
    (e : turnPictureHeight r τ 4 s = turnPictureHeight r τ 4 s') :
    SameOrder (picturePoint r turnCot τ 4 s).1 (picturePoint r turnCot τ 4 s').1
      (handleAcross 4 s) (handleAcross 4 s') := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  have := H.levels
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  obtain ⟨c₁, hc₁, c₂, hc₂, c₄, hc₄, ⟨d₁, -⟩, ⟨d₂, q₂, -⟩, ⟨d₄, q₄, -⟩⟩ :=
    exists_pictureTurns hr hτ
  obtain ⟨hx, hy, hstep⟩ := smoothStep_lt_of_turn (b := 7 / 8) hc₄
    (H.contDiff 4).continuous.continuousOn
    (fun x hx => d₄ x ⟨hx.1.le, by linarith [hx.2, hc₄.2]⟩ hx.2.ne)
    (fun x hx => d₄ x ⟨by linarith [hx.1, hc₄.1], hx.2.le⟩ hx.1.ne') hs hs' hlt e
  refine Or.inl ⟨?_, ?_⟩
  · show 20 + 25 * (capArchPoint r _).1 < 20 + 25 * (capArchPoint r _).1
    have h1 : (capArchPoint r (archFinish + (archStart - archFinish) * s)).1 < 0 :=
      mul_neg_of_pos_of_neg ((show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem _).1)
        (cos_neg_of_pi_div_two_lt_of_lt (by linarith [mul_lt_mul_of_pos_left hx hL])
          (by linarith [(archAngle_flip_mem hs).2, hf0.2]))
    have h2 : 0 < (capArchPoint r (archFinish + (archStart - archFinish) * s')).1 :=
      mul_pos ((show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem _).1) (cos_pos_of_mem_Ioo
        ⟨by linarith [(archAngle_flip_mem hs').1, hs0.1],
          by linarith [mul_lt_mul_of_pos_left hy hL]⟩)
    linarith
  · simp only [handleAcross]
    linarith

/-- Equal heights in the picture give equal sides in the picture and on the handle. -/
theorem sameOrder_picture (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (i j : Fin 6)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : i = j → s ≠ s')
    (e : turnPictureHeight r τ i s = turnPictureHeight r τ j s') :
    SameOrder (picturePoint r turnCot τ i s).1 (picturePoint r turnCot τ j s').1
      (handleAcross i s) (handleAcross j s') := by
  wlog hle : i < j ∨ i = j ∧ s < s' generalizing i j s s'
  · rcases lt_trichotomy i j with h | h | h
    · exact absurd (Or.inl h) hle
    · have hlt : s' < s :=
        (not_lt.1 fun h' => hle (Or.inr ⟨h, h'⟩)).lt_of_ne (hne h).symm
      exact (this j i hs' hs (fun h' => (hne h'.symm).symm) e.symm (Or.inr ⟨h.symm, hlt⟩)).symm
    · exact (this j i hs' hs (fun h' => (hne h'.symm).symm) e.symm (Or.inl h)).symm
  have H := isHandleHeights_picture hr hτ
  obtain ⟨-, -, -, l4, l5, l6, -⟩ := H.levels
  rcases hle with hlt | ⟨rfl, hlt⟩
  · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := H.bounds hs'
    have := H.levels
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hlt e ⊢
    all_goals try exact absurd hlt (by decide)
    all_goals try (exfalso; linarith)
    · exact sameOrder_zero_one hr hτ hs hs' e
    · exact sameOrder_zero_two hr hτ hs hs' e
    · exact sameOrder_one_two hr hτ hs hs' e
    · exact sameOrder_three_four hr hτ hs hs' e
    · exact sameOrder_four_five hr hτ hs hs' e
  · fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e ⊢
    · exact absurd ((H.strictMonoOn 0 fun x hx => (H.rise x hx).1).injOn hs hs' e) hlt.ne
    · exact sameOrder_one_one hr hτ hs hs' hlt e
    · exact sameOrder_two_two hr hτ hs hs' hlt e
    · exact absurd ((H.strictMonoOn 3 fun x hx => (H.rise x hx).2.1).injOn hs hs' e) hlt.ne
    · exact sameOrder_four_four hr hτ hs hs' hlt e
    · exact absurd ((H.strictMonoOn 5 fun x hx => (H.rise x hx).2.2).injOn hs hs' e) hlt.ne

/-- A falling point of the lower leg beside the lower coupon is right of it. -/
theorem leg_right_of_coupon (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : s < 1) (hlo : pictureLow r τ 0 ≤ turnPictureHeight r τ 1 s)
    (hhi : turnPictureHeight r τ 1 s ≤ pictureHigh r τ 0) :
    67 / 2 < (picturePoint r turnCot τ 1 s).1 := by
  show 67 / 2 < 20 + 25 * (legPoint r _ _).1
  obtain ⟨hm, hq0⟩ := leg_mem false hτ hs
  have ht1 := Ico_subset_Icc_self hm
  set t := legDepth false τ s
  rw [turnPictureHeight_one] at hlo hhi
  simp only [pictureLow, pictureHigh, pictureBox] at hlo hhi
  have ht : t < 47 / 100 := by
    by_contra hc
    have hte : t < 4 / 5 := by
      simp only [t, legDepth, legEnd, if_neg Bool.false_ne_true]
      nlinarith [hτ.2]
    linarith [(legHeight_lower_mem hr (t := t) ⟨not_lt.1 hc, hte⟩).2]
  have hsum : (legPoint r (turnCot false t) t).1 ^ 2 + (legPoint r (turnCot false t) t).2 ^ 2 =
      (1 - t * (1 - r (cotAngle (turnCot false t)))) ^ 2 := by
    simp only [legPoint]
    linear_combination (1 - t * (1 - r (cotAngle (turnCot false t)))) ^ 2 *
      sin_sq_add_cos_sq (cotAngle (turnCot false t))
  have hρ : (359 / 500 : ℝ) ≤ 1 - t * (1 - r (cotAngle (turnCot false t))) := by
    nlinarith [(hr.mem (cotAngle (turnCot false t))).1, ht1.1]
  have hx0 : 0 ≤ (legPoint r (turnCot false t) t).1 := by
    rw [legPoint_fst]
    exact mul_nonneg hq0 (hr.toIsLineRadius.legPoint_snd_pos ht1).le
  nlinarith [hr.toIsLineRadius.legPoint_snd_pos (q := turnCot false t) ht1,
    pow_le_pow_left₀ (by norm_num) hρ 2]

/-- The place of a height in a span. -/
theorem mem_span_of_eq {l h x t : ℝ} (hl : l < h) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : x = l + (h - l) * t) : (l ≤ x ∧ x ≤ h) ∧ (x = l → t = 0) ∧ (x = h → t = 1) := by
  have h0 := mul_nonneg (sub_nonneg.2 hl.le) ht.1
  have h1 := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.2 hl.le)
  refine ⟨⟨by linarith, by linarith⟩, fun hx => ?_, fun hx => ?_⟩
  · exact (mul_eq_zero.1 (show (h - l) * t = 0 by linarith)).resolve_left (sub_pos.2 hl).ne'
  · exact mul_left_cancel₀ (sub_pos.2 hl).ne' (show (h - l) * t = (h - l) * 1 by linarith)

/-- The ribbons beside the lower coupon. -/
theorem sameOrder_box_zero (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (a : ℝ)
    (i : Fin 6)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : turnPictureHeight r τ i s =
      pictureLow r τ 0 + (pictureHigh r τ 0 - pictureLow r τ 0) * q.2) :
    (∃ b top, (i, b) ∈ handleLegs 0 top ∧ s = level b ∧ q.2 = level top) ∨
      SameOrder (picturePoint r turnCot τ i s).1
        ((pictureBox r a τ 0).left + (pictureBox r a τ 0).width * q.1)
        (handleAcross i s) ((handleBox 0).left + (handleBox 0).width * q.1) := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  obtain ⟨⟨qx0, qx1⟩, qy0, qy1⟩ := hq
  obtain ⟨hin, bot, top⟩ := mem_span_of_eq l2 ⟨qy0, qy1⟩ e
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hin bot top ⊢
  all_goals try (exfalso; linarith)
  · -- the lower edge
    have h : s = 1 := a0.2.2.1 (le_antisymm a0.2.1 hin.1)
    exact Or.inl ⟨true, false, by decide, by simpa [level] using h,
      by simpa [level] using bot (h ▸ e01)⟩
  · -- the lower leg at the lower coupon
    rcases hs.2.eq_or_lt with h | h
    · exact Or.inl ⟨true, false, by decide, by simpa [level] using h,
        by simpa [level] using bot (h ▸ e11)⟩
    have hlow : s < 20 / 29 - 1 / 10 := by
      by_contra hc
      linarith [H.low₁ s ⟨not_lt.1 hc, h⟩]
    have hhigh : 1 / 16 < s := by
      by_contra hc
      linarith [H.above₁ s ⟨hs.1, not_lt.1 hc⟩ 0 (left_mem_Icc.2 zero_le_one)]
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · show 55 / 2 + 6 * q.1 < _
      linarith [leg_right_of_coupon hr hτ hs h hin.1 hin.2]
    · show 28 + 6 * q.1 < _
      linarith [(handleAcross_one s).2.2.1 hhigh.le hlow.le]
  · -- the lower line
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl ⟨false, true, by decide, by simpa [level] using h.symm,
        by simpa [level] using top (h ▸ e20)⟩
    have hx : 4 / 13 < s := by
      by_contra hc
      linarith [H.high₂ s ⟨h, not_lt.1 hc⟩]
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · show 20 + 25 * (capArchPoint r _).1 < 55 / 2 + 6 * q.1
      have hh := hin.2
      rw [turnPictureHeight_two] at hh
      simp only [pictureHigh, pictureBox] at hh
      have := hr.arch_neg (φ := archStart + (archFinish - archStart) * s)
        ⟨by linarith [mul_pos hL h], (archAngle_mem hs).2⟩
        (by simp only [capArchPoint] at hh; linarith)
      linarith
    · show _ < 28 + 6 * q.1
      linarith [(handleAcross_two s).2.2.2.1 hx.le]

/-- The ribbons beside the middle coupon. -/
theorem sameOrder_box_one (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (a : ℝ) (i : Fin 6)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : turnPictureHeight r τ i s =
      pictureLow r τ 1 + (pictureHigh r τ 1 - pictureLow r τ 1) * q.2) :
    (∃ b top, (i, b) ∈ handleLegs 1 top ∧ s = level b ∧ q.2 = level top) ∨
      SameOrder (picturePoint r turnCot τ i s).1
        ((pictureBox r a τ 1).left + (pictureBox r a τ 1).width * q.1)
        (handleAcross i s) ((handleBox 1).left + (handleBox 1).width * q.1) := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  obtain ⟨⟨qx0, qx1⟩, qy0, qy1⟩ := hq
  obtain ⟨hin, bot, top⟩ := mem_span_of_eq l4 ⟨qy0, qy1⟩ e
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hin bot top ⊢
  all_goals try (exfalso; linarith)
  · -- the lower leg at the middle
    have h : s = 0 := a1.2.2 hin.1
    exact Or.inl ⟨false, false, by decide, by simpa [level] using h,
      by simpa [level] using bot (h ▸ e10)⟩
  · -- the upper leg at the middle
    have h : s = 0 := a3.2.2.1 (le_antisymm hin.2 a3.1)
    exact Or.inl ⟨false, true, by decide, by simpa [level] using h,
      by simpa [level] using top (h ▸ e30)⟩

/-- The ribbons beside the upper coupon. -/
theorem sameOrder_box_two (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (a : ℝ)
    (i : Fin 6)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : turnPictureHeight r τ i s =
      pictureLow r τ 2 + (pictureHigh r τ 2 - pictureLow r τ 2) * q.2) :
    (∃ b top, (i, b) ∈ handleLegs 2 top ∧ s = level b ∧ q.2 = level top) ∨
      SameOrder (picturePoint r turnCot τ i s).1
        ((pictureBox r a τ 2).left + (pictureBox r a τ 2).width * q.1)
        (handleAcross i s) ((handleBox 2).left + (handleBox 2).width * q.1) := by
  have H := isHandleHeights_picture hr hτ
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := H.levels
  obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31, e40, e41, e50, e51⟩ := H.ends
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := H.bounds hs
  obtain ⟨⟨qx0, qx1⟩, qy0, qy1⟩ := hq
  obtain ⟨hin, bot, top⟩ := mem_span_of_eq l6 ⟨qy0, qy1⟩ e
  have hs0 := archStart_mem
  have hf0 := archFinish_mem
  have hπ := pi_pos
  have hL : 0 < archFinish - archStart := by linarith [hs0.2, hf0.1]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hin bot top ⊢
  all_goals try (exfalso; linarith)
  · -- the upper leg at the upper coupon
    have h : s = 1 := a3.2.2.2 (le_antisymm a3.2.1 hin.1)
    exact Or.inl ⟨true, false, by decide, by simpa [level] using h,
      by simpa [level] using bot (h ▸ e31)⟩
  · -- the upper line
    rcases hs.2.eq_or_lt with h | h
    · exact Or.inl ⟨true, false, by decide, by simpa [level] using h,
        by simpa [level] using bot (h ▸ e41)⟩
    have hx : s < 11 / 16 := by
      by_contra hc
      linarith [H.low₄ s ⟨not_lt.1 hc, h⟩]
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · show 20 + 25 * (capArchPoint r _).1 < 55 / 2 + 11 / 2 * q.1
      have hh := hin.1
      rw [turnPictureHeight_four] at hh
      simp only [pictureLow, pictureBox] at hh
      have hm := archAngle_mem (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := hr.arch_neg (φ := archFinish + (archStart - archFinish) * s)
        ⟨by linarith [mul_pos hL (show 0 < 1 - s by linarith)],
          by linarith [mul_nonneg hL.le hs.1]⟩
        (by simp only [capArchPoint] at hh; linarith)
      linarith
    · show _ < 28 + 6 * q.1
      linarith [(handleAcross_four s).2.2.2.1 hx.le]
  · -- the upper edge
    have h : s = 0 := a5.2.2.1 (le_antisymm hin.2 a5.1)
    exact Or.inl ⟨false, true, by decide, by simpa [level] using h,
      by simpa [level] using top (h ▸ e50)⟩

/-- The two pictures leave the coupons on the same sides. -/
theorem sameOrder_box (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (a : ℝ) (i : Fin 6)
    (c : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : turnPictureHeight r τ i s =
      pictureLow r τ c + (pictureHigh r τ c - pictureLow r τ c) * q.2) :
    (∃ b top, (i, b) ∈ handleLegs c top ∧ s = level b ∧ q.2 = level top) ∨
      SameOrder (picturePoint r turnCot τ i s).1
        ((pictureBox r a τ c).left + (pictureBox r a τ c).width * q.1)
        (handleAcross i s) ((handleBox c).left + (handleBox c).width * q.1) := by
  fin_cases c
  exacts [sameOrder_box_zero hr hτ a i hs hq e, sameOrder_box_one hr hτ a i hs hq e,
    sameOrder_box_two hr hτ a i hs hq e]

end DefectTQFT.FRS

end
