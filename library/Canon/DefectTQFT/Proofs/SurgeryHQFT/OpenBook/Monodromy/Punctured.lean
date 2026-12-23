/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Degree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Turn

/-!
# The plane without the slots

The page sits in the plane without the slots, and that plane goes back to the page fixing it.
The monodromy of a word acts on the plane without the slots.  Legs join the base point to the
bottoms of the holes and the two halves of a circle go from there to the top and back.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.punctured n`: the plane without the slots, and
  `DefectTQFT.SurgeryHQFT.OpenBook.toPage`, its map onto the page.
* `DefectTQFT.SurgeryHQFT.OpenBook.monodromyMap w`: the monodromy on it.
* `DefectTQFT.SurgeryHQFT.OpenBook.leg`, `DefectTQFT.SurgeryHQFT.OpenBook.arcLeft`,
  `DefectTQFT.SurgeryHQFT.OpenBook.arcRight`: legs and halves of circles.
-/

open Complex (I normSq)
open Set

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-- The plane without the slots. -/
def punctured (n : ℕ) : Set ℂ :=
  {p | ∀ k : Fin n, p ≠ k.val}

theorem mem_punctured_of_im_ne {p : ℂ} (h : p.im ≠ 0) : p ∈ punctured n := fun k e =>
  h (by simp [e])

theorem page_subset_punctured : page n ⊆ punctured n := fun _ hp k =>
  ne_slot_of_mem_page hp k

/-! ### Back to the page -/

/-- The push of a point out of the holes. -/
def holePush (n : ℕ) (p : ℂ) : ℂ :=
  p + ∑ k : Fin n, ((max 0 (1 / 20 - ‖p - k.val‖) / ‖p - k.val‖ : ℝ) : ℂ) * (p - k.val)

/-- The clamp of a point into the disc of the page. -/
def discClamp (n : ℕ) (p : ℂ) : ℂ :=
  -9 + (((n : ℝ) + 9) / max ((n : ℝ) + 9) ‖p + 9‖ : ℝ) * (p + 9)

theorem continuousOn_holePush : ContinuousOn (holePush n) (punctured n) := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun k _ => ?_)
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) (by fun_prop)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hp k))

theorem holePush_of_far {p : ℂ} (h : ∀ k : Fin n, 1 / 20 ≤ ‖p - k.val‖) : holePush n p = p := by
  rw [holePush, Finset.sum_eq_zero fun k _ => ?_, add_zero]
  rw [max_eq_left (by linarith [h k])]
  simp

theorem holePush_far {p : ℂ} (hp : p ∈ punctured n) (k : Fin n) :
    1 / 20 ≤ ‖holePush n p - k.val‖ := by
  by_cases h : ∀ j : Fin n, 1 / 20 ≤ ‖p - j.val‖
  · rw [holePush_of_far h]
    exact h k
  push Not at h
  obtain ⟨j, hj⟩ := h
  have hd : (0 : ℝ) < ‖p - j.val‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp j))
  set d := ‖p - j.val‖ with hd'
  have e : holePush n p = j.val + ((1 / 20 / d : ℝ) : ℂ) * (p - j.val) := by
    rw [holePush, Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)]
    · rw [max_eq_right (by rw [← hd']; linarith), ← hd', sub_div, div_self hd.ne']
      push_cast
      ring
    · have := norm_sub_slot_ge (p := p) (k := j.val) (δ := 1 / 20) hj.le (j := l.val)
        fun e => hl (Fin.ext e)
      rw [max_eq_left (by linarith)]
      simp
  have hn : ‖((1 / 20 / d : ℝ) : ℂ) * (p - j.val)‖ = 1 / 20 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hd',
      div_mul_cancel₀ _ hd.ne']
  rcases eq_or_ne k j with rfl | hk
  · rw [e, add_sub_cancel_left, hn]
  · have := norm_sub_slot_ge (p := holePush n p) (k := j.val) (δ := 1 / 20)
      (by rw [e, add_sub_cancel_left, hn]) (j := k.val) fun e => hk (Fin.ext e)
    linarith

theorem continuous_discClamp : Continuous (discClamp n) := by
  refine continuous_const.add ((Complex.continuous_ofReal.comp ?_).mul (by fun_prop))
  exact continuous_const.div (by fun_prop) fun p => ne_of_gt (lt_max_of_lt_left (by positivity))

theorem discClamp_of_le {p : ℂ} (h : ‖p + 9‖ ≤ n + 9) : discClamp n p = p := by
  rw [discClamp, max_eq_left h, div_self (by positivity)]
  simp

theorem discClamp_holePush_mem_page {p : ℂ} (hp : p ∈ punctured n) :
    discClamp n (holePush n p) ∈ page n := by
  set q := holePush n p with hq
  rcases le_or_gt ‖q + 9‖ (n + 9) with h | h
  · rw [discClamp_of_le h]
    exact ⟨h, holePush_far hp⟩
  have hpos : (0 : ℝ) < ‖q + 9‖ := lt_trans (by positivity) h
  have e : discClamp n q + 9 = (((n : ℝ) + 9) / ‖q + 9‖ : ℝ) * (q + 9) := by
    rw [discClamp, max_eq_right h.le]
    ring
  have hR : ‖discClamp n q + 9‖ = n + 9 := by
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hpos.ne']
  refine ⟨hR.le, fun k => ?_⟩
  have hk : ‖(k.val : ℂ) + 9‖ = k.val + 9 := by
    rw [show (k.val : ℂ) + 9 = ((k.val + 9 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h₁ := norm_sub_norm_le (discClamp n q + 9) ((k.val : ℂ) + 9)
  rw [hR, hk, add_sub_add_right_eq_sub] at h₁
  have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [add_sub_add_right_eq_sub] at h₁
  linarith

/-- **The map of the plane without the slots onto the page.** -/
def toPage (n : ℕ) : C(punctured n, page n) :=
  ⟨fun p => ⟨discClamp n (holePush n p), discClamp_holePush_mem_page p.2⟩,
    (continuous_discClamp.comp (continuousOn_iff_continuous_domRestrict.1
      continuousOn_holePush)).subtype_mk _⟩

theorem toPage_of_mem {p : punctured n} (hp : (p : ℂ) ∈ page n) : (toPage n p : ℂ) = p := by
  show discClamp n (holePush n p) = p
  rw [holePush_of_far hp.2, discClamp_of_le hp.1]

/-! ### The monodromy -/

theorem turn_length_mem_punctured (w : List (Fin (n - 1) × Bool)) {p : ℂ}
    (hp : p ∈ punctured n) : turn w w.length p ∈ punctured n := fun k e => by
  refine hp ((Braid.strandPerm w).symm k) (turn_injective w w.length ?_)
  rw [e, turn_natCast, Braid.strand_length, Equiv.apply_symm_apply]

/-- The monodromy on the plane without the slots. -/
def monodromyMap (w : List (Fin (n - 1) × Bool)) : C(punctured n, punctured n) :=
  ⟨fun p => ⟨turn w w.length p, turn_length_mem_punctured w p.2⟩,
    ((continuous_turn w).comp (by fun_prop :
      Continuous fun p : punctured n => ((p : ℂ), (w.length : ℝ)))).subtype_mk _⟩

theorem coe_monodromyMap (w : List (Fin (n - 1) × Bool)) (p : punctured n) :
    (monodromyMap w p : ℂ) = turn w w.length p :=
  rfl

theorem coe_monodromyMap_singleton (a : Fin (n - 1) × Bool) (p : punctured n) :
    (monodromyMap [a] p : ℂ) = letterTurn a 1 p := by
  simp [coe_monodromyMap, turn]

theorem monodromyMap_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    monodromyMap (a :: w) = (monodromyMap w).comp (monodromyMap [a]) := by
  ext p
  show turn (a :: w) _ _ = turn w w.length (turn [a] _ _)
  simp only [turn, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one]
  norm_num
  congr 1
  simp only [letterTurn, Braid.turnAngle, Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.one_of_one_le
      (by linarith [(w.length.cast_nonneg : (0 : ℝ) ≤ _)] : (1 : ℝ) ≤ w.length + 1)]

theorem monodromyMap_near (w : List (Fin (n - 1) × Bool)) (k : Fin n) {o : ℂ} {p : punctured n}
    (hp : (p : ℂ) = k.val + o) (ho : ‖o‖ ≤ 1 / 10) :
    (monodromyMap w p : ℂ) = (Braid.strandPerm w k).val + o := by
  rw [coe_monodromyMap, hp, turn_length_near w k ho]

/-! ### Paths -/

/-- The base point. -/
def basePt (n : ℕ) : punctured n :=
  ⟨-I, mem_punctured_of_im_ne (by simp)⟩

/-- The point at the height `y` over a slot. -/
def overSlot (k : Fin n) (y : ℝ) (hy : y ≠ 0) : punctured n :=
  ⟨k.val + y * I, mem_punctured_of_im_ne (by simpa using hy)⟩

/-- The straight path between two points of the plane without the slots. -/
def straight (a b : punctured n) (h : ∀ t : unitInterval,
    (1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b ∈ punctured n) : Path a b where
  toFun t := ⟨(1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b, h t⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem straight_apply (a b : punctured n) (h) (t : unitInterval) :
    (straight a b h t : ℂ) = (1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b :=
  rfl

theorem straight_mem_of_im_neg {a b : punctured n} (ha : (a : ℂ).im < 0) (hb : (b : ℂ).im < 0)
    (t : unitInterval) : ((1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b).im < 0 := by
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  rcases eq_or_lt_of_le t.2.1 with h | h
  · simp [← h, ha]
  · nlinarith [t.2.2, mul_neg_of_pos_of_neg h hb]

/-- A straight path below the slots. -/
def straightBelow (a b : punctured n) (ha : (a : ℂ).im < 0) (hb : (b : ℂ).im < 0) : Path a b :=
  straight a b fun t => mem_punctured_of_im_ne (straight_mem_of_im_neg ha hb t).ne

/-- The leg of a slot: the straight path from the base point to the bottom of its hole. -/
def leg (k : Fin n) : Path (basePt n) (overSlot k (-1 / 20) (by norm_num)) :=
  straightBelow _ _ (by simp [basePt]) (by simp [overSlot]; norm_num)

theorem arc_mem_punctured (k : Fin n) {o : ℂ} (ho : ‖o‖ = 1 / 20) :
    (k.val : ℂ) + o ∈ punctured n := fun j e => by
  rcases eq_or_ne j k with rfl | hj
  · rw [add_eq_left] at e
    rw [e, norm_zero] at ho
    norm_num at ho
  · have := norm_sub_slot_ge (p := (k.val : ℂ) + o) (k := k.val) (δ := 1 / 20)
      (by rw [add_sub_cancel_left, ho]) (j := j.val) fun h => hj (Fin.ext h)
    rw [e, sub_self, norm_zero] at this
    norm_num at this

/-- The offset at the time `t` on the left half of a circle, clockwise from the bottom. -/
def arcOffset (t : ℝ) : ℂ :=
  ((1 / 20 * -Real.sin (Real.pi * t) : ℝ) : ℂ) + ((1 / 20 * -Real.cos (Real.pi * t) : ℝ) : ℂ) * I

theorem norm_arcOffset (t : ℝ) : ‖arcOffset t‖ = 1 / 20 := by
  rw [arcOffset, Complex.norm_add_mul_I, mul_pow, mul_pow, ← mul_add, neg_sq, neg_sq,
    Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq (by norm_num)]

theorem re_arcOffset (t : ℝ) : (arcOffset t).re = -(1 / 20 * Real.sin (Real.pi * t)) := by
  simp only [arcOffset, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem im_arcOffset (t : ℝ) : (arcOffset t).im = -(1 / 20 * Real.cos (Real.pi * t)) := by
  simp only [arcOffset, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- The left half of the circle of a hole, from its bottom to its top. -/
def arcLeft (k : Fin n) :
    Path (overSlot k (-1 / 20) (by norm_num)) (overSlot k (1 / 20) (by norm_num)) where
  toFun t := ⟨k.val + arcOffset t, arc_mem_punctured k (norm_arcOffset t)⟩
  continuous_toFun := by
    unfold arcOffset
    fun_prop
  source' := Subtype.ext (by simp [arcOffset, overSlot]; ring)
  target' := Subtype.ext (by simp [arcOffset, overSlot])

/-- The right half of the circle of a hole, from its top to its bottom. -/
def arcRight (k : Fin n) :
    Path (overSlot k (1 / 20) (by norm_num)) (overSlot k (-1 / 20) (by norm_num)) where
  toFun t := ⟨k.val + arcOffset ((t : ℝ) + 1), arc_mem_punctured k (norm_arcOffset _)⟩
  continuous_toFun := by
    unfold arcOffset
    fun_prop
  source' := Subtype.ext (by simp [arcOffset, overSlot])
  target' := Subtype.ext (by
    simp only [Set.Icc.coe_one, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm Real.pi, arcOffset,
      overSlot, Real.sin_two_pi, Real.cos_two_pi]
    push_cast
    ring)

end DefectTQFT.SurgeryHQFT.OpenBook

end
