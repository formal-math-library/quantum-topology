/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.BoxDegree

/-!
# The viewer's half of a sheet

On the viewer's side the sheet of the inputs of a coupon runs in the upper halves of the boxes of
the coupon and of the arcs that start there.  These halves are convex and off the graph, so on
them the degrees of paths are differences of potentials, and the degrees along the sheet are those
of the straight curves of the boxes.

## Main results

* `FurtherProofs.HQFTComparison.deg_eq_of_mem_image`: paths in a star convex piece of a box.
* `FurtherProofs.HQFTComparison.exists_rimPoint_coupon`: the sheet away from the holes.
* `FurtherProofs.HQFTComparison.rimPoint_mem_couponUpper`, `rimPoint_mem_arcUpper`: where the
  viewer's half of the sheet runs.
* `FurtherProofs.HQFTComparison.deg_lowerSheet`: from the base of a coupon to a left end.
* `FurtherProofs.HQFTComparison.deg_lowerHole`: from the left end round to the right end.
-/

open Set FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree)
open scoped unitInterval

universe w'

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- An odd bend keeps the sides of zero. -/
theorem mul_oddBend_pos {l a b h x : ℝ} (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h)
    (hl : 0 ≤ l) (hx : x ≠ 0) : 0 < x * oddBend l a b h x := by
  have key : ∀ y : ℝ, 0 < y → 0 < oddBend l a b h y := fun y hy => by
    rw [oddBend_of_nonneg hla hl hy.le]
    have := bend_strictMono hla hah hlb hbh hy
    rwa [bend_of_le hla hl] at this
  rcases hx.lt_or_gt with hx | hx
  · have h' := key (-x) (by linarith)
    rw [oddBend_neg] at h'
    exact mul_pos_of_neg_of_neg hx (by linarith)
  · exact mul_pos hx (key x hx)

/-- A square made of a disc keeps the sides of zero. -/
theorem mul_im_squareMove_pos {o : ℂ} (h : o.im ≠ 0) : 0 < o.im * (squareMove o).im := by
  have hn : 0 < ‖o‖ := norm_pos_iff.2 fun e => h (by simp [e])
  obtain ⟨r₁, r₂⟩ := squareRadius_mem o
  have := bend_strictMono (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (1 / 20 : ℝ) < 6 / 25) (by linarith : (0 : ℝ) < squareRadius o)
    (by linarith : squareRadius o < 6 / 25) hn
  rw [bend_of_le (by norm_num) le_rfl] at this
  rw [squareMove_apply, Complex.smul_im, smul_eq_mul, mul_left_comm]
  exact mul_pos (div_pos this hn) (mul_self_pos.2 h)

/-- The radial move of a tube keeps the sides of zero. -/
theorem mul_im_squared_pos {o : ℂ} (h : o.im ≠ 0) : 0 < o.im * (squared o).im := by
  have := maxPart_pos (o := o) fun e => h (by simp [e])
  rw [squared, Complex.smul_im, smul_eq_mul, mul_left_comm]
  exact mul_pos (by positivity) (mul_self_pos.2 h)

/-- **The push keeps the sides of the middle.** -/
theorem mul_im_localPush_pos (r : ℕ) {v : ℂ × ℝ} (h : v.1.im ≠ 0) :
    0 < v.1.im * (localPush r v).1.im := by
  have chain : ∀ {a b c : ℝ}, 0 < a * b → 0 < b * c → 0 < a * c := fun {a b c} h₁ h₂ =>
    pos_of_mul_pos_left (b := b * b) (by nlinarith [mul_pos h₁ h₂]) (mul_self_nonneg b)
  set y := spreadMove r v
  have hy : 0 < v.1.im * y.1.im := by
    obtain ⟨c₁, c₂⟩ := chamfer_mem v.2
    obtain ⟨b₁, b₂⟩ := spreadKnot_mem r v.1.re v.2
    simp only [y, spreadMove_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact mul_oddBend_pos (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) h
  have hy₀ : y.1.im ≠ 0 := fun e => by rw [e, mul_zero] at hy; exact hy.false
  have hu : 0 < y.1.im * (squareRow r y).1.im := by
    by_cases hn : ∃ j : Fin r, ‖y.1 - (j : ℕ)‖ < 6 / 25
    · obtain ⟨j, hj⟩ := hn
      rw [squareRow_eq_of_near hj, Complex.add_im, Complex.natCast_im, zero_add]
      simpa using mul_im_squareMove_pos (o := y.1 - (j : ℕ)) (by simpa using hy₀)
    · push Not at hn
      rw [squareRow_eq_self hn]
      exact mul_self_pos.2 hy₀
  have hu₀ : (squareRow r y).1.im ≠ 0 := fun e => by rw [e, mul_zero] at hu; exact hu.false
  refine chain hy (chain hu ?_)
  show 0 < _ * (lowerMove r (squareRow r y)).1.im
  simp only [lowerMove_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  obtain ⟨b₁, b₂⟩ := lowerKnot_mem r (squareRow r y).1.re
    (timeBend (1 / 8) (timeHeight r (squareRow r y).1) (squareRow r y).2)
  exact mul_oddBend_pos (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) hu₀

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem coupon_upperBox_notMem (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ upperBox) :
    Γ.coupon c p ∈ Γ.supportᶜ :=
  Γ.coupon_notMem c hp.1 hp.2.ne'

theorem arc_sidedBox_notMem (a : Γ.Arc) {right : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sidedBox (Ioo 0 1) right) : Γ.arc a p ∈ Γ.supportᶜ := by
  rcases hp.2 with hz | ⟨hs, h₀, h₁⟩
  · exact Γ.arc_notMem a hp.1 hz
  · refine arc_notMem_beside Γ a hp.1 ?_ h₀.ne' h₁.ne
    cases right
    exacts [ne_of_lt hs, ne_of_gt hs]

theorem arc_upperBox_notMem (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ upperBox) :
    Γ.arc a p ∈ Γ.supportᶜ :=
  Γ.arc_notMem a hp.1 hp.2.ne'

variable {G : Type w'} [Group G] (ν : PathDegree (↥Γ.supportᶜ) G)

/-- **Paths in a star convex piece of a box with the same ends have one degree.** -/
theorem deg_eq_of_mem_image {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e)
    {S : Set (ℝ × ℝ × ℝ)} {z₀ : ℝ × ℝ × ℝ} (hS : StarConvex ℝ z₀ S) (hbox : S ⊆ box)
    (hoff : ∀ p ∈ S, e p ∈ Γ.supportᶜ) {u v u' v' : ↥Γ.supportᶜ} (p : Path u v) (q : Path u' v')
    (hu : u = u') (hv : v = v') (hp : ∀ t, (p t : W.W) ∈ e '' S)
    (hq : ∀ t, (q t : W.W) ∈ e '' S) : ν.deg p = ν.deg q := by
  obtain ⟨U, -, hU, hs, hi, -⟩ := he
  exact deg_eq_of_mem_box ν (hs.continuousOn.mono hU) (hi.mono hU) hS hbox hoff p q hu hv hp hq

/-- **Away from the holes a sheet of the inputs runs in the box of the coupon**, above the
graph on one side and below it on the other. -/
theorem exists_rimPoint_coupon (c : Fin Γ.coupons) {b : Bool} {z : ℂ}
    (hz : z ∈ couponPage (Γ.size c))
    (hfar : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    ∃ p ∈ box, rimPoint Γ c b z = Γ.coupon c p ∧ (z.im ≠ 0 → p.2.2 * z.im < 0) := by
  have side : ∀ v : ℂ × ℝ, ∀ a > 0, v.1.im = a * z.im → z.im ≠ 0 →
      (couponBox (Γ.size c) (localPush (Γ.size c) v)).2.2 * z.im < 0 := fun v a ha hv hz => by
    have := mul_im_localPush_pos (Γ.size c) (v := v) (hv ▸ mul_ne_zero ha.ne' hz)
    rw [hv, mul_assoc] at this
    have := pos_of_mul_pos_right this ha.le
    simp only [couponBox]
    linarith
  by_cases h : ∀ j : Fin (Γ.size c), 1 / 16 < ‖z - (j : ℕ)‖
  · exact ⟨_, couponBox_farPush_mem (Γ.size_pos c) b hz, rimPoint_of_far Γ c b h,
      side _ 1 one_pos (one_mul _).symm⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine ⟨_, couponBox_portPush_mem (Γ.size_pos c) b j (hfar j) hj, ?_,
    side _ ((2 * ‖z - (j : ℕ)‖ - 1 / 20 - stripWidth) / ‖z - (j : ℕ)‖) ?_ ?_⟩
  · rcases (hfar j).lt_or_eq with h' | h'
    · exact rimPoint_of_port Γ c b hj h'
    · rw [rimPoint_of_tube Γ c b h'.ge]
      exact arc_eq_coupon_port Γ c b j h'.symm
  · apply div_pos <;> linarith [hfar j, show (stripWidth : ℝ) = 1 / 80 from rfl]
  · simp

/-- The viewer's half is above the graph. -/
theorem rimPoint_mem_couponUpper (c : Fin Γ.coupons) {b : Bool} {z : ℂ}
    (hz : z ∈ couponPage (Γ.size c)) (him : z.im < 0)
    (hfar : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖z - (j : ℕ)‖) :
    rimPoint Γ c b z ∈ Γ.coupon c '' upperBox := by
  obtain ⟨p, hp, e, h⟩ := exists_rimPoint_coupon Γ c hz hfar
  exact ⟨p, ⟨hp, (pos_iff_neg_of_mul_neg (h him.ne)).2 him⟩, e.symm⟩

/-- **Next to a hole it runs in the box of the arc.** -/
theorem rimPoint_mem_arcUpper (c : Fin Γ.coupons) {b : Bool} (j : Fin (Γ.size c)) {z : ℂ}
    (hz : z ∈ couponPage (Γ.size c)) (him : z.im < 0)
    (hn : ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    rimPoint Γ c b z ∈ Γ.arc (sideArc Γ c b j) '' upperBox := by
  refine ⟨_, ⟨tubeBox_mem b (hz.2.2 j) hn, ?_⟩, (rimPoint_of_tube Γ c b hn).symm⟩
  have := mul_im_squared_pos (o := z - (j : ℕ)) (by simpa using him.ne)
  simp only [tubeBox]
  simp at this
  nlinarith

/-- **Along the viewer's half of the sheet from the base of a coupon to a left end.** -/
theorem deg_lowerSheet (a : Γ.Arc) {i e : ↥Γ.supportᶜ}
    (q₁ : Path (Γ.couponBase a.1) i) (q₂ : Path i e)
    (he : (e : W.W) = rimVertex Γ (.inr (a, false))) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Ioc (0 : ℝ) 1) (hi : (i : W.W) = Γ.arc a (s, 1, z))
    (h₁ : ∀ t, (q₁ t : W.W) ∈ Γ.coupon a.1 '' upperBox)
    (h₂ : ∀ t, (q₂ t : W.W) ∈ Γ.arc a '' upperBox)
    {p : Path (Γ.couponBase a.1) (Γ.arcBase a)}
    (hp : ∀ t, (p t : W.W) ∈ Γ.coupon a.1 '' upperBox) :
    ν.deg q₁ * ν.deg q₂ * ν.deg (rimCurve Γ (.inr (a, false))) = ν.deg p := by
  have hA := Γ.isBoxEmbedding_arc a
  have m₁ : (s, (1 : ℝ), z) ∈ box := ⟨hs, by norm_num, by linarith [hz.1], hz.2⟩
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hmix : ∀ t : I, boxMix (s, 1, z) (1 / 2, 1, 1) t ∈ upperBox := fun t => by
    refine ⟨boxMix_mem m₁ m₂ t, ?_⟩
    simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rcases t.2.1.eq_or_lt with e | e
    · rw [← e]
      linarith [hz.1]
    · nlinarith [hz.1, t.2.2]
  let side : Path i (Γ.arcBase a) :=
    (boxCurve Γ hA m₁ m₂ fun t => arc_upperBox_notMem Γ a (hmix t)).cast (Subtype.ext hi)
      (Subtype.ext rfl)
  have hσ : ∀ t, (side t : W.W) ∈ Γ.coupon a.1 '' upperBox := fun t => by
    have hm := hmix t
    obtain ⟨δ, hδ, h⟩ := Γ.arc_start a
    set q := boxMix (s, 1, z) (1 / 2, 1, 1) t with hq
    have hq₂ : q.2.1 = 1 := by simp [hq, boxMix]
    have e := h _ hm.1.1 _ hm.1.2.2 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at e
    refine ⟨(portPlace (Γ.size a.1) a.2 q.1, 0, q.2.2), ⟨⟨?_, by norm_num, hm.1.2.2⟩, hm.2⟩,
      e.symm.trans ?_⟩
    · exact Ioo_subset_Icc_self (portPlace_mem_Ioo a.2 hm.1.1)
    · show Γ.arc a (q.1, 1, q.2.2) = Γ.arc a q
      rw [← hq₂]
  have hσ' : ∀ t, (side t : W.W) ∈ Γ.arc a '' upperBox := fun t => ⟨_, hmix t, rfl⟩
  have hL : ∀ t, (rimCurve Γ (.inr (a, false)) t : W.W) ∈ Γ.arc a '' upperBox := fun t => by
    have m₃ : endBox false ∈ box := endBox_mem false
    refine ⟨_, ⟨boxMix_mem m₃ m₂ t, ?_⟩, rfl⟩
    simp only [boxMix, endBox, Prod.smul_snd, Prod.snd_add, smul_eq_mul, cond_false]
    nlinarith [t.2.1, t.2.2]
  rw [deg_eq_of_mem_image Γ ν (Γ.isBoxEmbedding_coupon a.1) starConvex_upperBox (fun _ h => h.1)
      (fun _ h => coupon_upperBox_notMem Γ a.1 h) p (q₁.trans side) rfl rfl hp fun t => ?_,
    ν.deg_trans, mul_assoc]
  · refine congrArg _ ?_
    rw [← ν.deg_eq_of_apply_eq ((rimCurve Γ (.inr (a, false))).cast (Subtype.ext he) rfl)
      (rimCurve Γ (.inr (a, false))) fun _ => rfl, ← ν.deg_trans]
    exact deg_eq_of_mem_image Γ ν hA starConvex_upperBox (fun _ h => h.1)
      (fun _ h => arc_upperBox_notMem Γ a h)
      (q₂.trans ((rimCurve Γ (.inr (a, false))).cast (Subtype.ext he) rfl)) side rfl rfl
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [h₂ _, hL _]) hσ'
  · rw [Path.trans_apply]
    split_ifs
    exacts [h₁ _, hσ _]

/-- **Along the viewer's half of a hole from the left end to the right one.** -/
theorem deg_lowerHole (a : Γ.Arc) {u v : ↥Γ.supportᶜ} (q : Path u v)
    (hu : (u : W.W) = rimVertex Γ (.inr (a, false))) (hv : (v : W.W) = rimVertex Γ (.inr (a, true)))
    (hq : ∀ t, (q t : W.W) ∈ Γ.arc a '' sidedBox (Ioo 0 1) true) :
    ν.deg q * ν.deg (rimCurve Γ (.inr (a, true))) = ν.deg (rimCurve Γ (.inr (a, false))) := by
  have m₁ : ((1 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ upperBox :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ upperBox :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩
  have up : ∀ {p}, p ∈ upperBox → ∀ t : I,
      Γ.arc a (boxMix p (1 / 2, 1, 1) t) ∈ Γ.arc a '' sidedBox (Ioo 0 1) true := fun hp t =>
    mem_image_of_mem _ (upperBox_subset_sidedBox _ _ (boxMix_mem_upperBox hp m₂ t))
  have hR : ∀ t, (rimCurve Γ (.inr (a, true)) t : W.W) ∈ Γ.arc a '' sidedBox (Ioo 0 1) true :=
    fun t => by
      simp only [rimCurve, rightCurve]
      erw [Path.trans_apply]
      split_ifs
      · exact mem_image_of_mem _ (boxMix_mem_sidedBox (t := 1 / 2) (T := Ioo 0 1)
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (endBox_mem true).2.2
          ⟨by norm_num, le_rfl⟩ _)
      · exact up m₁ _
  rw [← ν.deg_eq_of_apply_eq ((rimCurve Γ (.inr (a, true))).cast (Subtype.ext hv) rfl)
    (rimCurve Γ (.inr (a, true))) fun _ => rfl, ← ν.deg_trans]
  refine deg_eq_of_mem_image Γ ν (Γ.isBoxEmbedding_arc a) (starConvex_sidedBox
    ((convex_Ioo 0 1).starConvex ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩ true)
    (fun _ h => h.1) (fun _ h => arc_sidedBox_notMem Γ a h) _ _ (Subtype.ext hu) rfl (fun t => ?_)
    (up ⟨endBox_mem false, by norm_num [endBox]⟩)
  rw [Path.trans_apply]
  split_ifs
  exacts [hq _, hR _]

end FurtherProofs.HQFTComparison

end
