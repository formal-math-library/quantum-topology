/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace
import Canon.Lemmas.FurtherProofs.Exterior.BodyFrontier

/-!
# The outside of the chamfered box of a coupon

The push over the rectangle of a coupon, read in the coordinates of its box, is a homeomorphism of
space.  It takes the solid under the ramp onto the box, and the part of the two graphs of the ramp
off the holes onto the sides of the box less the open ports.

## Main definitions

* `FieldTheoryResults.CutExterior.rampSolid`: the solid between the two graphs of the ramp.
* `FieldTheoryResults.CutExterior.pushBox`: the push, read in the box, as a homeomorphism.

## Main results

* `FieldTheoryResults.CutExterior.pushBox_mem_box_iff`: the solid goes onto the box.
* `FieldTheoryResults.CutExterior.pushBox_mem_couponOuter_iff`: the graphs off the holes go onto the sides.
-/

open Set Complex Topology FieldTheoryResults.SurgeryHQFT
open HQFTExterior (couponOuter portPlace_mem_Ioo portPlace_strictMono mem_port_iff)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {r : ℕ}

/-- The solid between the two graphs of the ramp over the rectangle of a coupon. -/
def rampSolid (r : ℕ) : Set (ℂ × ℝ) :=
  {x | (x.1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |x.1.im| ≤ 1 / 8) ∧
    8 * |x.2| ≤ couponRamp r x.1}

/-- The ramp lies between zero and one. -/
theorem couponRamp_mem (r : ℕ) (z : ℂ) : couponRamp r z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Where the ramp is positive the rectangle is around. -/
theorem mem_rect_of_couponRamp_pos {z : ℂ} (h : 0 < couponRamp r z) :
    z.re ∈ Ioo (-3 / 8 : ℝ) (r - 5 / 8) ∧ |z.im| < 1 / 8 := by
  rw [couponRamp, lt_max_iff, or_iff_right (lt_irrefl _), lt_min_iff,
    mul_pos_iff_of_pos_left (by norm_num), lt_min_iff, lt_min_iff, lt_min_iff] at h
  obtain ⟨-, ⟨a, b⟩, c, d⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- Low about a slot the ramp is one. -/
theorem couponRamp_eq_one (j : Fin r) {z : ℂ} (h : ‖z - (j : ℕ)‖ ≤ 1 / 16) :
    couponRamp r z = 1 := by
  obtain ⟨e₁, e₂⟩ := coords_of_near h
  obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
  obtain ⟨e₅, e₆⟩ := abs_le.1 e₁
  have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [couponRamp, min_eq_left, max_eq_right zero_le_one]
  have : (1 / 32 : ℝ) ≤ min (min (z.re + 3 / 8) ((r : ℝ) - 5 / 8 - z.re))
      (min (1 / 8 - z.im) (1 / 8 + z.im)) :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  linarith

/-- The solid by the insets of its slices. -/
theorem mem_rampSolid_iff (x : ℂ × ℝ) :
    x ∈ rampSolid r ↔ |x.2| ≤ 1 / 8 ∧
      x.1.re ∈ Icc (-3 / 8 + |x.2| / 4) ((r : ℝ) - 5 / 8 - |x.2| / 4) ∧
      |x.1.im| ≤ 1 / 8 - |x.2| / 4 := by
  have ht := abs_nonneg x.2
  simp only [rampSolid, mem_ofPred_eq, mem_Icc, couponRamp, abs_le (a := x.1.im)]
  set m := min (min (x.1.re + 3 / 8) ((r : ℝ) - 5 / 8 - x.1.re))
    (min (1 / 8 - x.1.im) (1 / 8 + x.1.im)) with hm
  constructor
  · rintro ⟨⟨⟨a₁, a₂⟩, a₃, a₄⟩, h⟩
    have h₀ : (0 : ℝ) ≤ 32 * m :=
      mul_nonneg (by norm_num) (le_min (le_min (by linarith) (by linarith))
        (le_min (by linarith) (by linarith)))
    rw [max_eq_right (le_min zero_le_one h₀)] at h
    have h₁ := h.trans (min_le_left _ _)
    have h₂ : |x.2| / 4 ≤ m := by linarith [min_le_right (1 : ℝ) (32 * m)]
    simp only [hm, le_min_iff] at h₂
    obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := h₂
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨a₀, ⟨a₁, a₂⟩, a₃, a₄⟩
    have h₂ : |x.2| / 4 ≤ m := le_min (le_min (by linarith) (by linarith))
      (le_min (by linarith) (by linarith))
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      le_max_of_le_right (le_min (by linarith) (by linarith))⟩

/-- The frontier of the solid is made of the two graphs. -/
theorem mem_frontier_rampSolid_iff (x : ℂ × ℝ) :
    x ∈ frontier (rampSolid r) ↔ x ∈ rampSolid r ∧ 8 * |x.2| = couponRamp r x.1 := by
  have hR := continuous_couponRamp r
  have hclosed : IsClosed (rampSolid r) :=
    ((isClosed_Icc.preimage (continuous_re.comp continuous_fst)).inter
      (isClosed_le (continuous_im.comp continuous_fst).abs continuous_const)).inter
        (isClosed_le (by fun_prop) (hR.comp continuous_fst))
  rw [hclosed.frontier_eq]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun e h => ?_⟩
  · refine hx.2.lt_or_eq.resolve_left fun hlt => h (mem_interior.2 ⟨_, fun y hy => ?_,
      isOpen_lt (by fun_prop : Continuous fun y : ℂ × ℝ => 8 * |y.2|)
        (hR.comp continuous_fst), hlt⟩)
    obtain ⟨a, b⟩ := mem_rect_of_couponRamp_pos (r := r) (z := y.1)
      (lt_of_le_of_lt (by positivity) hy)
    exact ⟨⟨Ioo_subset_Icc_self a, b.le⟩, le_of_lt hy⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x h
    have key : ∀ t : ℝ, |t| < ε → 8 * |x.2 + t| ≤ couponRamp r x.1 := fun t ht =>
      (interior_subset (hb (show (x.1, x.2 + t) ∈ Metric.ball x ε by
        simp [Metric.mem_ball, Prod.dist_eq, ht]))).2
    rcases le_total 0 x.2 with hs | hs
    · have := key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      rw [abs_of_nonneg hs] at e
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      rw [abs_of_nonpos hs] at e
      rw [abs_of_nonpos (by linarith)] at this
      linarith

/-- The discs about the slots made squares, as a homeomorphism. -/
def squareRowMove (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  glueMoves (fun j : Fin r => ((Homeomorph.addRight (-((j : ℕ) : ℂ))).trans
      (squareMove.trans (Homeomorph.addRight ((j : ℕ) : ℂ)))).prodCongr (Homeomorph.refl ℝ))
    (fun j => {x | ‖x.1 - (j : ℕ)‖ < 6 / 25})
    (fun i j hij => disjoint_left.2 fun x hi hj => hij
      (slot_eq_of_near (lt_trans hi (by norm_num)) (le_trans (le_of_lt hj) (by norm_num))))
    fun j x hx => by
      simp only [mem_ofPred_eq, not_lt] at hx
      simp [Prod.ext_iff, ← sub_eq_add_neg, squareMove_of_le hx]

/-- It is the formula of the push. -/
theorem squareRowMove_apply (r : ℕ) (x : ℂ × ℝ) : squareRowMove r x = squareRow r x := by
  by_cases h : ∃ j : Fin r, ‖x.1 - (j : ℕ)‖ < 6 / 25
  · obtain ⟨j, hj⟩ := h
    rw [squareRow_eq_of_near hj]
    refine (glueMoves_apply (U := fun j : Fin r => {x : ℂ × ℝ | ‖x.1 - (j : ℕ)‖ < 6 / 25})
      (i := j) hj).trans ?_
    simp [Prod.ext_iff, ← sub_eq_add_neg, add_comm]
  · push Not at h
    rw [squareRow_eq_self h]
    exact glueMoves_apply_self fun j => by
      simp [Prod.ext_iff, ← sub_eq_add_neg, squareMove_of_le (h j)]

/-- The coordinates of the box of a coupon as a homeomorphism. -/
def couponBoxMove (hr : 0 < r) : ℂ × ℝ ≃ₜ ℝ × ℝ × ℝ where
  toFun := couponBox r
  invFun y := ((⟨y.1 * ((r : ℝ) - 1 / 4) - 3 / 8, -y.2.2 / 8⟩ : ℂ), (1 - 2 * y.2.1) / 8)
  left_inv x := by
    have : (r : ℝ) - 1 / 4 ≠ 0 := by
      have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
      linarith
    simp only [couponBox, div_mul_cancel₀ _ this]
    exact Prod.ext (Complex.ext (by ring) (by ring)) (by ring)
  right_inv y := by
    have : (r : ℝ) - 1 / 4 ≠ 0 := by
      have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
      linarith
    simp only [couponBox]
    exact Prod.ext (by rw [sub_add_cancel, mul_div_cancel_right₀ _ this])
      (Prod.ext (by ring) (by ring))
  continuous_toFun := continuous_couponBox r
  continuous_invFun := by
    have : Continuous fun y : ℝ × ℝ × ℝ => (y.1 * ((r : ℝ) - 1 / 4) - 3 / 8, -y.2.2 / 8) := by
      fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp this).prodMk (by fun_prop)

/-- **The push over the rectangle of a coupon read in its box**, a homeomorphism of space. -/
def pushBox (hr : 0 < r) : ℂ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
  ((spreadMove r).trans ((squareRowMove r).trans (lowerMove r))).trans (couponBoxMove hr)

/-- Its formula. -/
theorem pushBox_apply (hr : 0 < r) (x : ℂ × ℝ) :
    pushBox hr x = couponBox r (localPush r x) := by
  simp [pushBox, couponBoxMove, localPush, squareRowMove_apply]

/-- **The solid goes onto the box.** -/
theorem pushBox_mem_box_iff (hr : 0 < r) (x : ℂ × ℝ) :
    pushBox hr x ∈ box ↔ x ∈ rampSolid r := by
  rw [pushBox_apply, mem_rampSolid_iff]
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => couponBox_localPush_mem hr h₁ h₂ h₃⟩
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  set w := localPush r x with hw
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := h
  simp only [couponBox] at a₁ a₂ b₁ b₂ c₁ c₂
  rw [le_div_iff₀ (by linarith), zero_mul] at a₁
  rw [div_le_one (by linarith)] at a₂
  have hT : |w.2| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  set y := spreadMove r x with hy
  set u := squareRow r y with hu
  have hy₂ : y.2 = x.2 := spreadMove_snd r x
  have hu₂ : u.2 = x.2 := hy₂
  have hround : round x.2 = 0 := by
    obtain ⟨k₁, k₂⟩ := timeHeight_mem r u.1
    have e : w.2 = timeBend (1 / 8) (timeHeight r u.1) u.2 := by
      rw [hw, localPush, ← hy, ← hu, lowerMove_apply]
    have := round_timeBend (a := 1 / 8) (b := timeHeight r u.1) (by norm_num) (by norm_num)
      (by linarith) (by linarith) u.2
    rw [← e, hu₂, round_eq_zero_iff.2 ⟨by linarith [(abs_le.1 hT).1],
      by linarith [(abs_le.1 hT).2]⟩] at this
    exact this.symm
  have hd : timeDist x.2 = |x.2| := by rw [timeDist, hround, Int.cast_zero, sub_zero]
  have hwu : lowerMove r u = w := rfl
  obtain ⟨hure, huim, hut⟩ := (lowerMove_mem_iff (r := r) u).1 (by
    rw [hwu, timeDist_of_abs_le hT]
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, hT⟩)
  have key : y.1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |y.1.im| ≤ 1 / 4 := by
    by_cases h : ∃ j : Fin r, ‖y.1 - (j : ℕ)‖ < 6 / 25
    · obtain ⟨j, hj⟩ := h
      obtain ⟨e₁, e₂⟩ := coords_of_near hj.le
      obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
      have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · push Not at h
      rw [hu, squareRow_eq_self h] at hure huim
      exact ⟨hure, huim⟩
  obtain ⟨g₁, g₂, g₃⟩ := (spreadMove_mem_iff hr x).1 ⟨key.1, key.2, hu₂ ▸ hut⟩
  rw [hd] at g₁ g₂ g₃
  exact ⟨g₃, g₁, g₂⟩

/-- The frontier of the box. -/
theorem mem_frontier_box_iff (y : ℝ × ℝ × ℝ) : y ∈ frontier box ↔ y ∈ box ∧
    (y.1 = 0 ∨ y.1 = 1 ∨ y.2.1 = 0 ∨ y.2.1 = 1 ∨ y.2.2 = -1 ∨ y.2.2 = 1) := by
  rw [box, (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).frontier_eq]
  simp only [interior_prod_eq, interior_Icc, mem_sdiff, mem_prod, mem_Ioo]
  refine and_congr_right fun ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ => ?_
  rw [a.lt_iff_ne, a'.lt_iff_ne, b.lt_iff_ne, b'.lt_iff_ne, c.lt_iff_ne, c'.lt_iff_ne]
  tauto

/-- Inside the disc the square move is inside the square. -/
theorem squareMove_lt_iff (o : ℂ) :
    (|(squareMove o).re| < 1 / 8 ∧ |(squareMove o).im| < 1 / 8) ↔ ‖o‖ < 1 / 20 := by
  have h := congrArg interior (Set.ext squareMove_mem_square_iff :
    squareMove ⁻¹' square (1 / 8) = {o | ‖o‖ ≤ 1 / 20})
  rw [← squareMove.preimage_interior, square, interior_reProdIm, interior_Icc,
    show {o : ℂ | ‖o‖ ≤ 1 / 20} = Metric.closedBall 0 (1 / 20) by ext; simp,
    interior_closedBall _ (by norm_num : (1 / 20 : ℝ) ≠ 0)] at h
  simpa [mem_reProdIm, abs_lt] using Set.ext_iff.1 h o

/-- On the discs about the slots the push only makes squares of them. -/
theorem localPush_near (hr : 0 < r) (j : Fin r) {o : ℂ} (ho : ‖o‖ ≤ 1 / 20) {T : ℝ}
    (hT : |T| = 1 / 8) : localPush r ((j : ℕ) + o, T) = ((j : ℕ) + squareMove o, T) := by
  have ht : timeDist T = 1 / 8 := by rw [timeDist_of_abs_le hT.le, hT]
  obtain ⟨h₁, h₂⟩ := coords_of_near (q := ((j : ℕ) : ℂ) + o) (m := j) (δ := 1 / 20)
    (by rw [add_sub_cancel_left]; exact ho)
  rw [localPush, spreadMove_eq_self hr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h₁.trans (by norm_num), (j : ℕ), by push_cast; linarith⟩)))),
    squareRow_eq_of_near (j := j) (by rw [add_sub_cancel_left]; linarith),
    add_sub_cancel_left]
  refine lowerMove_eq_self (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ht.ge⟩))))
  simpa using (mem_square_iff.1 ((squareMove_mem_square_iff o).2 ho)).2

/-- In the box a point beside a slot is in the place across its port. -/
theorem couponBox_slot (hr : 0 < r) (j : Fin r) (q : ℂ) (T : ℝ) :
    couponBox r (((j : ℕ) : ℂ) + q, T) =
      (portPlace r j (1 / 2 + 4 * q.re), (1 - 8 * T) / 2, -8 * q.im) := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  simp only [couponBox, portPlace, Prod.mk.injEq, add_re, natCast_re, add_im, natCast_im,
    zero_add, and_true]
  field_simp [show (r : ℝ) - 1 / 4 ≠ 0 by linarith, show 4 * (r : ℝ) - 1 ≠ 0 by linarith]
  ring

/-- **The graphs of the ramp off the holes go onto the sides less the open ports.** -/
theorem pushBox_mem_couponOuter_iff (hr : 0 < r) (x : ℂ × ℝ) :
    pushBox hr x ∈ couponOuter r ↔
      x.1 ∈ couponPage r ∧ 8 * |x.2| = couponRamp r x.1 := by
  have hfr : pushBox hr x ∈ frontier box ↔ x ∈ rampSolid r ∧ 8 * |x.2| = couponRamp r x.1 := by
    rw [← mem_frontier_rampSolid_iff, ← mem_preimage, (pushBox hr).preimage_frontier,
      show pushBox hr ⁻¹' box = rampSolid r from Set.ext (pushBox_mem_box_iff hr)]
  rw [mem_frontier_box_iff] at hfr
  constructor
  · rintro ⟨hbox, hout⟩
    obtain ⟨hx, e⟩ := hfr.1 ⟨hbox, by
      rcases hout with h | h | h | h | ⟨h | h, -⟩ <;> simp [h]⟩
    refine ⟨⟨hx.1.1, hx.1.2, fun j => ?_⟩, e⟩
    by_contra hlt
    rw [not_le] at hlt
    have hT : |x.2| = 1 / 8 := by
      rw [couponRamp_eq_one j (hlt.le.trans (by norm_num))] at e
      linarith
    obtain ⟨q₁, q₂⟩ := (squareMove_lt_iff (x.1 - (j : ℕ))).2 hlt
    obtain ⟨q₃, q₄⟩ := abs_lt.1 q₁
    obtain ⟨q₅, q₆⟩ := abs_lt.1 q₂
    rw [pushBox_apply, show x = (((j : ℕ) : ℂ) + (x.1 - (j : ℕ)), x.2) by simp,
      localPush_near hr j hlt.le hT, couponBox_slot hr] at hout
    have hs := portPlace_mem_Ioo (n := r) j (s := 1 / 2 + 4 * (squareMove (x.1 - (j : ℕ))).re)
      ⟨by linarith, by linarith⟩
    rcases hout with h | h | h | h | ⟨-, h⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith
    · linarith
    · exact h j ⟨portPlace_strictMono j (by linarith), portPlace_strictMono j (by linarith)⟩
  · rintro ⟨⟨hre, him, hhole⟩, e⟩
    obtain ⟨hbox, hside⟩ := hfr.2 ⟨⟨⟨hre, him⟩, e.le⟩, e⟩
    refine ⟨hbox, ?_⟩
    by_contra hnot
    simp only [not_or, not_and, not_forall, not_not] at hnot
    obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hnot
    have hk : (pushBox hr x).2.1 = 0 ∨ (pushBox hr x).2.1 = 1 := by tauto
    obtain ⟨i, hi⟩ := n₅ hk
    set y := pushBox hr x with hy
    obtain ⟨s, hs, hs'⟩ := (mem_port_iff i).1 (Ioo_subset_Icc_self hi)
    have hs₀ : 0 < s ∧ s < 1 := by
      rw [← hs'] at hi
      exact ⟨(portPlace_strictMono i).lt_iff_lt.1 hi.1, (portPlace_strictMono i).lt_iff_lt.1 hi.2⟩
    set q : ℂ := ⟨(s - 1 / 2) / 4, -y.2.2 / 8⟩ with hq
    set o := squareMove.symm q with ho
    have hn : ‖o‖ < 1 / 20 := by
      rw [← squareMove_lt_iff, ho, Homeomorph.apply_symm_apply, hq, abs_lt, abs_lt]
      have c₁ := lt_of_le_of_ne hbox.2.2.1 (Ne.symm n₃)
      have c₂ := lt_of_le_of_ne hbox.2.2.2 n₄
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
    set T := (1 - 2 * y.2.1) / 8 with hT'
    have hT : |T| = 1 / 8 := by
      rcases hk with h | h <;> rw [hT', h] <;> norm_num
    have key : pushBox hr (((i : ℕ) : ℂ) + o, T) = y := by
      rw [pushBox_apply, localPush_near hr i hn.le hT, ho, Homeomorph.apply_symm_apply,
        couponBox_slot hr, hq, hT']
      exact Prod.ext ((congrArg (portPlace r i) (by ring)).trans hs')
        (Prod.ext (by ring) (by ring))
    have e' := congrArg Prod.fst ((pushBox hr).injective key)
    have := hhole i
    rw [← e', add_sub_cancel_left] at this
    linarith

end FieldTheoryResults.CutExterior

end
