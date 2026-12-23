/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Punctured

/-!
# The legs under a positive half turn

The half turn of a positive letter at `i` carries the leg of the slot `i + 1` to the leg of `i`,
and the leg of `i` to the loop of `i` followed by the leg of `i + 1`, up to homotopy off the
slots.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.deg_leg_letter_true_right` and
  `DefectTQFT.SurgeryHQFT.OpenBook.deg_leg_letter_true_left`: the two legs.
* `DefectTQFT.SurgeryHQFT.OpenBook.deg_leg_letter_other`: the other legs stay.
-/

open Complex (I normSq)
open Set

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} {G : Type w'} [Group G] (ρ : PathDegree (punctured n) G)

/-! ### Star-shaped regions -/

/-- The half-plane below the slots. -/
def lowerHalf : Set ℂ :=
  {p | p.im < 0}

theorem starConvex_lowerHalf : StarConvex ℝ (-I) lowerHalf :=
  (convex_halfSpace_im_lt (0 : ℝ)).starConvex (by simp)

theorem lowerHalf_subset : lowerHalf ⊆ punctured n := fun _ hp => mem_punctured_of_im_ne (ne_of_lt hp)

/-- A closed strip between two consecutive slot positions without the slots. -/
def slotStrip (n : ℕ) (a : ℤ) : Set ℂ :=
  {p | ((a : ℝ) ≤ p.re ∧ p.re ≤ a + 1) ∧ p ∈ punctured n}

theorem starConvex_slotStrip (a : ℤ) :
    StarConvex ℝ (((a : ℝ) + 1 / 2 : ℝ) : ℂ) (slotStrip n a) := by
  rintro p ⟨⟨h₁, h₂⟩, hp⟩ A B hA hB hAB
  rcases eq_or_lt_of_le hA with rfl | hA'
  · obtain rfl : B = 1 := by linarith
    simpa [slotStrip] using ⟨⟨h₁, h₂⟩, hp⟩
  obtain rfl : B = 1 - A := by linarith
  have hre : (A • (((a : ℝ) + 1 / 2 : ℝ) : ℂ) + (1 - A) • p).re =
      A * (a + 1 / 2) + (1 - A) * p.re := by
    simp
    ring
  have hlo : (a : ℝ) < (A • (((a : ℝ) + 1 / 2 : ℝ) : ℂ) + (1 - A) • p).re := by
    rw [hre]
    nlinarith [mul_nonneg hB (sub_nonneg.2 h₁)]
  have hhi : (A • (((a : ℝ) + 1 / 2 : ℝ) : ℂ) + (1 - A) • p).re < a + 1 := by
    rw [hre]
    nlinarith [mul_nonneg hB (sub_nonneg.2 h₂)]
  refine ⟨⟨hlo.le, hhi.le⟩, fun k e => ?_⟩
  rw [e, Complex.natCast_re] at hlo hhi
  have e₁ : a < (k.val : ℤ) := by exact_mod_cast hlo
  have e₂ : (k.val : ℤ) < a + 1 := by exact_mod_cast hhi
  omega

/-- The half-plane right of `i - 1` cut along the line from the slot `i` to the right. -/
def rightCut (i : ℕ) : Set ℂ :=
  {p | (i : ℝ) - 1 < p.re ∧ (p.im = 0 → p.re < i)}

theorem starConvex_rightCut (i : ℕ) :
    StarConvex ℝ (((i : ℝ) - 1 / 2 : ℝ) : ℂ) (rightCut i) := by
  rintro p ⟨h₁, h₂⟩ A B hA hB hAB
  have hre : (A • (((i : ℝ) - 1 / 2 : ℝ) : ℂ) + B • p).re = A * (i - 1 / 2) + B * p.re := by simp
  have him : (A • (((i : ℝ) - 1 / 2 : ℝ) : ℂ) + B • p).im = B * p.im := by simp
  refine ⟨?_, fun h => ?_⟩
  · rw [hre]
    rcases eq_or_lt_of_le hA with rfl | hA' <;> nlinarith
  · rw [him] at h
    rw [hre]
    rcases mul_eq_zero.1 h with rfl | h
    · nlinarith
    · have := h₂ h
      rcases eq_or_lt_of_le hA with rfl | hA' <;> nlinarith

theorem rightCut_subset (i : ℕ) : rightCut i ⊆ punctured n := by
  intro p hp k e
  obtain ⟨h₁, h₂⟩ := hp
  have h₃ := h₂ (by simp [e])
  rw [e, Complex.natCast_re] at h₁ h₃
  have e₁ : (i : ℤ) - 1 < (k.val : ℤ) := by exact_mod_cast h₁
  have e₂ : (k.val : ℤ) < i := by exact_mod_cast h₃
  omega

/-- The strip about the slots `i`, `i + 1` cut along the lines below them that point away from the
point `i - 1/4 + √-1`. -/
def slantCut (i : ℕ) : Set ℂ :=
  {p | ((i : ℝ) - 1 < p.re ∧ p.re < i + 2) ∧
    (p.im ≤ 0 → p.re + p.im / 4 ≠ i ∧ p.re + 5 * p.im / 4 ≠ i + 1)}

theorem starConvex_slantCut (i : ℕ) :
    StarConvex ℝ ((((i : ℝ) - 1 / 4 : ℝ) : ℂ) + I) (slantCut i) := by
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ A B hA hB hAB
  have hre : (A • ((((i : ℝ) - 1 / 4 : ℝ) : ℂ) + I) + B • p).re =
      A * (i - 1 / 4) + B * p.re := by simp
  have him : (A • ((((i : ℝ) - 1 / 4 : ℝ) : ℂ) + I) + B • p).im = A + B * p.im := by simp
  refine ⟨?_, fun h => ?_⟩
  · rw [hre]
    constructor <;> rcases eq_or_lt_of_le hA with rfl | hA' <;> nlinarith
  rw [him] at h
  rw [hre, him]
  have hB' : 0 < B := by
    rcases eq_or_lt_of_le hB with rfl | hB'
    · linarith
    · exact hB'
  obtain ⟨h₄, h₅⟩ := h₃ (by nlinarith)
  obtain rfl : A = 1 - B := by linarith
  refine ⟨fun e => h₄ (mul_left_cancel₀ hB'.ne' ?_), fun e => h₅ (mul_left_cancel₀ hB'.ne' ?_)⟩ <;>
    linarith

theorem slantCut_subset (i : ℕ) : slantCut i ⊆ punctured n := by
  intro p hp k e
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp
  obtain ⟨h₄, h₅⟩ := h₃ (by simp [e])
  simp only [e, Complex.natCast_re, Complex.natCast_im, zero_div, add_zero, mul_zero] at h₁ h₂ h₄ h₅
  have e₁ : (i : ℤ) - 1 < (k.val : ℤ) := by exact_mod_cast h₁
  have e₂ : (k.val : ℤ) < i + 2 := by exact_mod_cast h₂
  rcases (by omega : (k.val : ℤ) = i ∨ (k.val : ℤ) = i + 1) with h | h
  · exact h₄ (by exact_mod_cast h)
  · exact h₅ (by exact_mod_cast h)

/-! ### The half turn -/

theorem cut_mem_Icc (a b x : ℝ) : cut a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem sin_pi_cut_nonneg (a b x : ℝ) : 0 ≤ Real.sin (Real.pi * cut a b x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (cut_mem_Icc a b x).1)
    (mul_le_of_le_one_right Real.pi_pos.le (cut_mem_Icc a b x).2)

theorem turnAngle_true_one : Braid.turnAngle true 1 = -Real.pi := by
  simp [Braid.turnAngle, Real.smoothTransition.one_of_one_le le_rfl]

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = -1 := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Within `1/8` of a slot of the letter: the twist about it, and the exchange of the slots. -/
theorem letterTurn_true_near (a : Fin (n - 1) × Bool) (ha : a.2 = true) {k j : ℕ}
    (hkj : (k = a.1.val ∧ j = a.1.val + 1) ∨ (k = a.1.val + 1 ∧ j = a.1.val)) {o : ℂ}
    (ho : normSq o ≤ (1 / 8 : ℝ) ^ 2) :
    letterTurn a 1 ((k : ℂ) + o) = (j : ℂ) -
      Complex.exp (((Real.pi * cut ((1 / 10) ^ 2) ((1 / 8) ^ 2) (normSq o) : ℝ) : ℂ) * I) * o := by
  have hs : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have hb : ((5 : ℝ) / 8) ^ 2 < (7 / 8) ^ 2 := by norm_num
  have hn : ‖o‖ ≤ 1 / 8 := by
    rw [Complex.normSq_eq_norm_sq] at ho
    nlinarith [norm_nonneg o]
  set e := Complex.exp (((Real.pi * cut ((1 / 10) ^ 2) ((1 / 8) ^ 2) (normSq o) : ℝ) : ℂ) * I)
    with he
  have hne : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  have hbig : ∀ x : ℂ, ‖x‖ = 1 / 2 → normSq (x + e * o) ≤ (5 / 8 : ℝ) ^ 2 := fun x hx => by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_add_le x (e * o)
    rw [norm_mul, hne, one_mul] at this
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hrot : ∀ c : ℂ, rot c ((1 / 10) ^ 2) ((1 / 8) ^ 2) Real.pi (c + o) = c + e * o := fun c => by
    rw [rot, add_sub_cancel_left]
  have hfar : ∀ {p q : ℕ}, p ≠ q → ∀ u : ℂ, ‖u‖ ≤ 1 / 8 →
      rot ((p : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) Real.pi ((q : ℂ) + u) = q + u :=
    fun {p q} hpq u hu => by
      refine rot_of_ge _ hs ?_
      rw [Complex.normSq_eq_norm_sq]
      refine pow_le_pow_left₀ (by norm_num) ?_ 2
      have := norm_sub_slot_ge (p := (q : ℂ) + u) (k := q) (δ := 1 / 8)
        (by rwa [add_sub_cancel_left]) (j := p) hpq
      linarith
  have heo : ‖e * o‖ ≤ 1 / 8 := by rw [norm_mul, hne, one_mul]; exact hn
  rw [letterTurn, ha, turnAngle_true_one, neg_neg]
  rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hfar (Nat.succ_ne_self _) o hn, hrot, rot_of_le _ hb, exp_neg_pi_mul_I, centre]
    · push_cast
      ring
    · rw [centre, show (a.1.val : ℂ) + e * o - (a.1.val + 1 / 2) = -(1 / 2) + e * o by ring]
      exact hbig _ (by norm_num)
  · rw [hrot, hfar (Nat.succ_ne_self _).symm (e * o) heo, rot_of_le _ hb, exp_neg_pi_mul_I,
      centre]
    · push_cast
      ring
    · rw [centre, show ((a.1.val + 1 : ℕ) : ℂ) + e * o - (a.1.val + 1 / 2) = 1 / 2 + e * o by
        push_cast; ring]
      exact hbig _ (by norm_num)

/-- Away from both slots of the letter: the damped turn about the midpoint. -/
theorem letterTurn_true_far (a : Fin (n - 1) × Bool) (ha : a.2 = true) {p : ℂ}
    (h₀ : (1 / 8 : ℝ) ^ 2 ≤ normSq (p - a.1.val))
    (h₁ : (1 / 8 : ℝ) ^ 2 ≤ normSq (p - (a.1.val + 1 : ℕ))) :
    letterTurn a 1 p = centre a + Complex.exp (((-Real.pi *
      cut ((5 / 8) ^ 2) ((7 / 8) ^ 2) (normSq (p - centre a)) : ℝ) : ℂ) * I) * (p - centre a) := by
  have hs : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  rw [letterTurn, ha, turnAngle_true_one, rot_of_ge _ hs h₁, rot_of_ge _ hs h₀, rot]

/-- Points far from the letter stay. -/
theorem letterTurn_fixed (a : Fin (n - 1) × Bool) {p : ℂ}
    (h₀ : (1 / 8 : ℝ) ^ 2 ≤ normSq (p - a.1.val))
    (h₁ : (1 / 8 : ℝ) ^ 2 ≤ normSq (p - (a.1.val + 1 : ℕ)))
    (h₂ : (7 / 8 : ℝ) ^ 2 ≤ normSq (p - centre a)) : letterTurn a 1 p = p := by
  rw [letterTurn, rot_of_ge _ (by norm_num) h₁, rot_of_ge _ (by norm_num) h₀,
    rot_of_ge _ (by norm_num) h₂]

/-! ### The legs -/

theorem coe_overSlot (k : Fin n) (y : ℝ) (hy : y ≠ 0) :
    (overSlot k y hy : ℂ) = k.val + y * I :=
  rfl

/-- The part of a leg under the slot. -/
def drop (k : Fin n) :
    Path (overSlot k (-1) (by norm_num)) (overSlot k (-1 / 20) (by norm_num)) :=
  straightBelow _ _ (by simp [overSlot]) (by simp [overSlot]; norm_num)

/-- The part of a leg from the base point to below the slot. -/
def reach (k : Fin n) : Path (basePt n) (overSlot k (-1) (by norm_num)) :=
  straightBelow _ _ (by simp [basePt]) (by simp [overSlot])

theorem drop_apply (k : Fin n) (t : unitInterval) :
    (drop k t : ℂ) = k.val + ((-1 + 19 / 20 * (t : ℝ) : ℝ) : ℂ) * I := by
  rw [drop, straightBelow, straight_apply, coe_overSlot, coe_overSlot]
  push_cast
  ring

theorem deg_leg (k : Fin n) : ρ.deg (leg k) = ρ.deg (reach k) * ρ.deg (drop k) := by
  rw [← ρ.deg_trans]
  refine ρ.deg_eq_of_starConvex starConvex_lowerHalf lowerHalf_subset _ _ rfl rfl
    (straight_mem_of_im_neg (by simp [basePt]) (by simp [overSlot]; norm_num)) fun t => ?_
  rw [Path.trans_apply]
  split
  · exact straight_mem_of_im_neg (by simp [basePt]) (by simp [overSlot]) _
  · exact straight_mem_of_im_neg (by simp [overSlot]) (by simp [overSlot]; norm_num) _

theorem letterTurn_reach (a : Fin (n - 1) × Bool) (k : Fin n) (t : unitInterval) :
    letterTurn a 1 (reach k t) = reach k t := by
  have him : (reach k t : ℂ).im = -1 := by
    show ((1 - (t : ℝ) : ℂ) * (basePt n : ℂ) + (t : ℂ) * (overSlot k (-1) (by norm_num) : ℂ)).im = -1
    simp [basePt, coe_overSlot]
    ring
  have key : ∀ r : ℝ, 1 ≤ normSq ((reach k t : ℂ) - r) := fun r => by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, him]
    nlinarith
  refine letterTurn_fixed a ?_ ?_ ?_
  · exact le_trans (by norm_num) ((key a.1.val).trans_eq (by push_cast; rfl))
  · exact le_trans (by norm_num) ((key (a.1.val + 1 : ℕ)).trans_eq (by push_cast; rfl))
  · exact le_trans (by norm_num) ((key (a.1.val + 1 / 2)).trans_eq
      (by rw [centre]; push_cast; rfl))

theorem deg_leg_comap (a : Fin (n - 1) × Bool) (k : Fin n) :
    (ρ.comap (monodromyMap [a])).deg (leg k) =
      ρ.deg (reach k) * (ρ.comap (monodromyMap [a])).deg (drop k) := by
  rw [deg_leg]
  congr 1
  exact ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext
    ((coe_monodromyMap_singleton a _).trans (letterTurn_reach a k t))

theorem neg_sin_neg_pi_cut_nonneg (a b x : ℝ) : 0 ≤ -Real.sin (-Real.pi * cut a b x) := by
  rw [neg_mul, Real.sin_neg, neg_neg]
  exact sin_pi_cut_nonneg a b x

/-- The half turn of a positive letter, under the slot `i + 1`. -/
theorem letterTurn_mem_rightCut (a : Fin (n - 1) × Bool) (ha : a.2 = true) {r : ℝ}
    (hr₁ : 1 / 20 ≤ r) (hr₂ : r ≤ 1) :
    letterTurn a 1 (((a.1.val + 1 : ℕ) : ℂ) + ((-r : ℝ) : ℂ) * I) ∈ rightCut a.1.val := by
  rcases le_or_gt r (1 / 8) with h8 | h8
  · rw [letterTurn_true_near a ha (Or.inr ⟨rfl, rfl⟩) (by simp [Complex.normSq_apply]; nlinarith)]
    set x := Real.pi * cut ((1 / 10) ^ 2) ((1 / 8) ^ 2) (normSq (((-r : ℝ) : ℂ) * I))
    have hsin : 0 ≤ Real.sin x := sin_pi_cut_nonneg _ _ _
    have hsq := Real.sin_sq_add_cos_sq x
    refine ⟨?_, fun h => ?_⟩
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_le_one x]
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h ⊢
      rcases h with h | h
      · rw [h] at hsq
        nlinarith
      · linarith
  rw [letterTurn_true_far a ha (by simp [Complex.normSq_apply]; nlinarith)
    (by simp [Complex.normSq_apply]; nlinarith)]
  set z : ℂ := ((a.1.val + 1 : ℕ) : ℂ) + ((-r : ℝ) : ℂ) * I - centre a with hz
  set x := -Real.pi * cut ((5 / 8) ^ 2) ((7 / 8) ^ 2) (normSq z)
  have hs : 0 ≤ -Real.sin x := neg_sin_neg_pi_cut_nonneg _ _ _
  set u := Real.cos x / 2 + Real.sin x * r with hu
  set v := Real.sin x / 2 - Real.cos x * r with hv
  have huv : u ^ 2 + v ^ 2 = 1 / 4 + r ^ 2 := by
    linear_combination (1 / 4 + r ^ 2) * Real.sin_sq_add_cos_sq x
  have hre : (centre a + Complex.exp ((x : ℂ) * I) * z).re = a.1.val + 1 / 2 + u := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, centre, hz, hu]
    ring
  have him : (centre a + Complex.exp ((x : ℂ) * I) * z).im = v := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, centre, hz, hv]
    ring
  refine ⟨by rw [hre]; nlinarith [sq_nonneg v, sq_nonneg (u + 3 / 2)], fun h => ?_⟩
  rw [him] at h
  rw [hre]
  rw [h] at huv
  have hc : Real.cos x ≤ 0 := by nlinarith
  have hu0 : u ≤ 0 := by nlinarith
  nlinarith

theorem mem_slantCut_small {i : ℕ} {q : ℂ} {r c s : ℝ} (hr₁ : 0 < r) (hr₂ : r ≤ 1 / 8)
    (hs : 0 ≤ s) (hcs : s ^ 2 + c ^ 2 = 1) (hre : q.re = i + 1 - r * s) (him : q.im = r * c) :
    q ∈ slantCut i := by
  have hs1 : s ≤ 1 := by nlinarith
  have hc1 : -1 ≤ c := by nlinarith
  refine ⟨⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith⟩, fun h => ?_⟩
  rw [him] at h
  have hc : c ≤ 0 := by nlinarith
  rw [hre, him]
  refine ⟨fun e => by nlinarith, fun e => ?_⟩
  have h5 : r * (5 * c / 4 - s) = 0 := by linarith
  have h6 : s = 5 * c / 4 := by rcases mul_eq_zero.1 h5 with h | h <;> linarith
  nlinarith

theorem mem_slantCut_big {i : ℕ} {q : ℂ} {r c s : ℝ} (hr₁ : 0 < r) (hr₂ : r ≤ 1)
    (hs : 0 ≤ s) (hcs : s ^ 2 + c ^ 2 = 1) (hre : q.re = i + 1 / 2 - c / 2 - s * r)
    (him : q.im = s / 2 - c * r) : q ∈ slantCut i := by
  have huv : (c / 2 + s * r) ^ 2 + (s / 2 - c * r) ^ 2 = 1 / 4 + r ^ 2 := by
    linear_combination (1 / 4 + r ^ 2) * hcs
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · rw [hre]
    nlinarith [sq_nonneg (s / 2 - c * r), sq_nonneg (c / 2 + s * r - 3 / 2)]
  · rw [hre]
    nlinarith [sq_nonneg (s / 2 - c * r), sq_nonneg (c / 2 + s * r + 3 / 2)]
  rw [him] at h
  have hc : 0 ≤ c := by nlinarith
  have hsr : 0 ≤ s * r := mul_nonneg hs hr₁.le
  have hv : -r ≤ s / 2 - c * r := by nlinarith
  have hu : 1 / 2 ≤ c / 2 + s * r := by nlinarith
  rw [hre, him]
  refine ⟨fun e => ?_, fun e => by linarith⟩
  have h0 : s / 2 - c * r = 0 ∧ c / 2 + s * r = 1 / 2 := ⟨by linarith, by linarith⟩
  rw [h0.1, h0.2] at huv
  nlinarith

/-- The half turn of a positive letter, under the slot `i`. -/
theorem letterTurn_mem_slantCut (a : Fin (n - 1) × Bool) (ha : a.2 = true) {r : ℝ}
    (hr₁ : 1 / 20 ≤ r) (hr₂ : r ≤ 1) :
    letterTurn a 1 ((a.1.val : ℂ) + ((-r : ℝ) : ℂ) * I) ∈ slantCut a.1.val := by
  rcases le_or_gt r (1 / 8) with h8 | h8
  · rw [letterTurn_true_near a ha (Or.inl ⟨rfl, rfl⟩) (by simp [Complex.normSq_apply]; nlinarith)]
    set x := Real.pi * cut ((1 / 10) ^ 2) ((1 / 8) ^ 2) (normSq (((-r : ℝ) : ℂ) * I))
    refine mem_slantCut_small (c := Real.cos x) (s := Real.sin x) (by linarith) h8
      (sin_pi_cut_nonneg _ _ _) (Real.sin_sq_add_cos_sq x) ?_ ?_ <;>
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
  rw [letterTurn_true_far a ha (by simp [Complex.normSq_apply]; nlinarith)
    (by simp [Complex.normSq_apply]; nlinarith)]
  set z : ℂ := (a.1.val : ℂ) + ((-r : ℝ) : ℂ) * I - centre a with hz
  set x := -Real.pi * cut ((5 / 8) ^ 2) ((7 / 8) ^ 2) (normSq z)
  refine mem_slantCut_big (c := Real.cos x) (s := -Real.sin x) (r := r) (by linarith) hr₂
    (neg_sin_neg_pi_cut_nonneg _ _ _) (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq x) ?_ ?_ <;>
  · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, centre, hz]
    ring

/-- **The leg of `i + 1` goes to the leg of `i`.** -/
theorem deg_leg_letter_true_right (a : Fin (n - 1) × Bool) (ha : a.2 = true) (k j : Fin n)
    (hk : k.val = a.1.val + 1) (hj : j.val = a.1.val) :
    (ρ.comap (monodromyMap [a])).deg (leg k) = ρ.deg (leg j) := by
  have him : (overSlot k (-1) (by norm_num) : ℂ).im < 0 := by simp [overSlot]
  have him' : (overSlot j (-1 / 20) (by norm_num) : ℂ).im < 0 := by simp [overSlot]; norm_num
  let seg := straightBelow _ _ him him'
  rw [deg_leg_comap, show ρ.deg (leg j) = ρ.deg (reach k) * ρ.deg seg by
    rw [← ρ.deg_trans]
    refine ρ.deg_eq_of_starConvex starConvex_lowerHalf lowerHalf_subset _ _ rfl rfl
      (straight_mem_of_im_neg (by simp [basePt]) him') fun t => ?_
    rw [Path.trans_apply]
    split <;> [exact straight_mem_of_im_neg (by simp [basePt]) him _;
      exact straight_mem_of_im_neg him him' _]]
  congr 1
  refine PathDegree.deg_eq_of_starConvex ρ (starConvex_rightCut a.1.val) (rightCut_subset _)
    _ _ ?_ ?_ (fun t => ?_) fun t => ⟨?_, fun h => absurd h (straight_mem_of_im_neg him him' t).ne⟩
  · refine Subtype.ext ((coe_monodromyMap_singleton a _).trans ?_)
    exact (congrArg (fun p : punctured n => letterTurn a 1 p) (reach k).target.symm).trans
      ((letterTurn_reach a k 1).trans (congrArg Subtype.val (reach k).target))
  · refine Subtype.ext ((coe_monodromyMap_singleton a _).trans ?_)
    rw [coe_overSlot, coe_overSlot, hk, hj,
      letterTurn_true_near a ha (Or.inr ⟨rfl, rfl⟩) (by simp; norm_num),
      cut_of_le (by norm_num) (by simp; norm_num), mul_one, Complex.exp_pi_mul_I]
    ring
  · rw [Path.map_coe, Function.comp_apply, coe_monodromyMap_singleton, drop_apply, hk,
      show (-1 + 19 / 20 * (t : ℝ) : ℝ) = -(1 - 19 / 20 * (t : ℝ)) by ring]
    exact letterTurn_mem_rightCut a ha (by linarith [t.2.2]) (by linarith [t.2.1])
  · have h1 : ((straightBelow _ _ him him' : Path _ _) t : ℂ).re =
        (1 - (t : ℝ)) * (a.1.val + 1) + (t : ℝ) * a.1.val := by
      simp [straightBelow, straight_apply, coe_overSlot, hk, hj]
    rw [h1]
    linarith [t.2.2]

/-- **The leg of `i` goes to the loop of `i` followed by the leg of `i + 1`.** -/
theorem deg_leg_letter_true_left (a : Fin (n - 1) × Bool) (ha : a.2 = true) (k j : Fin n)
    (hk : k.val = a.1.val) (hj : j.val = a.1.val + 1) :
    (ρ.comap (monodromyMap [a])).deg (leg k) = ρ.deg (leg k) *
      (ρ.deg (arcLeft k) * ρ.deg (arcRight k)) * (ρ.deg (leg k))⁻¹ * ρ.deg (leg j) := by
  have him : (overSlot k (-1) (by norm_num) : ℂ).im < 0 := by simp [overSlot]
  have him' : (overSlot j (-1 / 20) (by norm_num) : ℂ).im < 0 := by simp [overSlot]; norm_num
  let seg := straightBelow _ _ him him'
  have hmid : ∀ t : unitInterval,
      (1 - (t : ℝ) : ℂ) * (overSlot k (1 / 20) (by norm_num) : ℂ) +
        (t : ℂ) * (overSlot j (-1 / 20) (by norm_num) : ℂ) =
      ((a.1.val + (t : ℝ) : ℝ) : ℂ) + (((1 - 2 * (t : ℝ)) / 20 : ℝ) : ℂ) * I := fun t => by
    rw [coe_overSlot, coe_overSlot, hk, hj]
    push_cast
    ring
  have hmid₁ : ∀ t : unitInterval, ((a.1.val + (t : ℝ) : ℝ) : ℂ) +
      (((1 - 2 * (t : ℝ)) / 20 : ℝ) : ℂ) * I ∈ slantCut a.1.val := fun t => by
    refine ⟨⟨by simp; linarith [t.2.1], by simp; linarith [t.2.2]⟩, fun h => ?_⟩
    simp at h
    exact ⟨by simp; intro e; linarith, by simp; intro e; linarith [t.2.2]⟩
  let mid : Path (overSlot k (1 / 20) (by norm_num)) (overSlot j (-1 / 20) (by norm_num)) :=
    straight _ _ fun t => slantCut_subset a.1.val ((hmid t).symm ▸ hmid₁ t)
  -- from the top of the hole to the bottom of the next one
  have e₁ : ρ.deg mid = ρ.deg (arcRight k) * (ρ.deg (drop k))⁻¹ * ρ.deg seg := by
    rw [← ρ.deg_symm, ← ρ.deg_trans, ← ρ.deg_trans]
    refine PathDegree.deg_eq_of_starConvex ρ (starConvex_slotStrip (a.1.val : ℤ))
      (fun p hp => hp.2) _ _ rfl rfl (fun t => ⟨?_, (mid t).2⟩)
      fun t => ⟨?_, (((arcRight k).trans (drop k).symm).trans seg t).2⟩
    · rw [show (mid t : ℂ) = _ from hmid t]
      simp
      exact ⟨t.2.1, t.2.2⟩
    · have hrange : ∀ p ∈ range ((arcRight k).trans (drop k).symm) ∪ range seg,
          (a.1.val : ℝ) ≤ (p : ℂ).re ∧ (p : ℂ).re ≤ a.1.val + 1 := by
        rw [Path.trans_range, Path.symm_range]
        rintro p ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
        · have hs : Real.sin (Real.pi * ((s : ℝ) + 1)) ≤ 0 := by
            rw [mul_add, mul_one, Real.sin_add_pi]
            exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi
              (mul_nonneg Real.pi_pos.le s.2.1) (mul_le_of_le_one_right Real.pi_pos.le s.2.2))
          simp [arcRight, re_arcOffset, hk]
          constructor <;> nlinarith [Real.neg_one_le_sin (Real.pi * ((s : ℝ) + 1))]
        · simp [drop_apply, hk]
        · simp [seg, straightBelow, straight_apply, coe_overSlot, hk, hj]
          constructor <;> nlinarith [s.2.1, s.2.2]
      have hmem : ((arcRight k).trans (drop k).symm).trans seg t ∈
          range ((arcRight k).trans (drop k).symm) ∪ range seg := by
        rw [← Path.trans_range]
        exact mem_range_self t
      simpa using hrange _ hmem
  -- the image of the part under the slot
  have e₂ : (ρ.comap (monodromyMap [a])).deg (drop k) =
      ρ.deg (drop k) * ρ.deg (arcLeft k) * ρ.deg mid := by
    rw [← ρ.deg_trans, ← ρ.deg_trans]
    refine PathDegree.deg_eq_of_starConvex ρ (starConvex_slantCut a.1.val) (slantCut_subset _)
      _ _ ?_ ?_ (fun t => ?_) fun t => ?_
    · refine Subtype.ext ((coe_monodromyMap_singleton a _).trans ?_)
      exact (congrArg (fun p : punctured n => letterTurn a 1 p) (reach k).target.symm).trans
        ((letterTurn_reach a k 1).trans (congrArg Subtype.val (reach k).target))
    · refine Subtype.ext ((coe_monodromyMap_singleton a _).trans ?_)
      rw [coe_overSlot, coe_overSlot, hk, hj,
        letterTurn_true_near a ha (Or.inl ⟨rfl, rfl⟩) (by simp; norm_num),
        cut_of_le (by norm_num) (by simp; norm_num), mul_one, Complex.exp_pi_mul_I]
      ring
    · rw [Path.map_coe, Function.comp_apply, coe_monodromyMap_singleton, drop_apply, hk,
        show (-1 + 19 / 20 * (t : ℝ) : ℝ) = -(1 - 19 / 20 * (t : ℝ)) by ring]
      exact letterTurn_mem_slantCut a ha (by linarith [t.2.2]) (by linarith [t.2.1])
    · have hrange : ∀ p ∈ range ((drop k).trans (arcLeft k)) ∪ range mid,
          (p : ℂ) ∈ slantCut a.1.val := by
        rw [Path.trans_range]
        rintro p ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
        · simp only [slantCut, mem_ofPred_eq]
          simp [drop_apply, hk]
          intro h
          constructor <;> intro e <;> linarith [s.2.2]
        · have hs : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le s.2.1) (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
          have hsq := Real.sin_sq_add_cos_sq (Real.pi * s)
          simp only [slantCut, mem_ofPred_eq]
          simp [arcLeft, re_arcOffset, im_arcOffset, hk]
          refine ⟨⟨?_, ?_⟩, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩ <;>
            nlinarith [Real.sin_le_one (Real.pi * s), Real.cos_le_one (Real.pi * s)]
        · show (1 - (s : ℝ) : ℂ) * _ + (s : ℂ) * _ ∈ _
          rw [hmid]
          exact hmid₁ s
      refine hrange _ ?_
      rw [← Path.trans_range]
      exact mem_range_self t
  have e₃ : ρ.deg (leg j) = ρ.deg (reach k) * ρ.deg seg := by
    rw [← ρ.deg_trans]
    refine ρ.deg_eq_of_starConvex starConvex_lowerHalf lowerHalf_subset _ _ rfl rfl
      (straight_mem_of_im_neg (by simp [basePt]) him') fun t => ?_
    rw [Path.trans_apply]
    split <;> [exact straight_mem_of_im_neg (by simp [basePt]) him _;
      exact straight_mem_of_im_neg him him' _]
  rw [deg_leg_comap, e₂, e₁, e₃, deg_leg]
  group

/-- The other legs stay. -/
theorem deg_leg_letter_other (a : Fin (n - 1) × Bool) (k : Fin n) (hk : k.val ≠ a.1.val)
    (hk' : k.val ≠ a.1.val + 1) :
    (ρ.comap (monodromyMap [a])).deg (leg k) = ρ.deg (leg k) := by
  rw [deg_leg_comap, deg_leg ρ k]
  congr 1
  refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext
    ((coe_monodromyMap_singleton a _).trans ?_)
  rw [drop_apply]
  have key : ∀ r : ℝ, 1 ≤ |(k.val : ℝ) - r| → 1 ≤
      normSq ((k.val : ℂ) + ((-1 + 19 / 20 * (t : ℝ) : ℝ) : ℂ) * I - r) := fun r hr => by
    simp [Complex.normSq_apply]
    nlinarith [sq_abs ((k.val : ℝ) - r)]
  have hd : (k.val : ℝ) + 1 ≤ a.1.val ∨ (a.1.val : ℝ) + 2 ≤ k.val := by
    rcases Nat.lt_or_ge k.val a.1.val with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (show a.1.val + 2 ≤ k.val by omega))
  refine letterTurn_fixed a (le_trans (by norm_num) ((key a.1.val ?_).trans_eq (by push_cast; rfl)))
    (le_trans (by norm_num) ((key (a.1.val + 1 : ℕ) ?_).trans_eq (by push_cast; rfl)))
    (le_trans (by norm_num) ((key (a.1.val + 1 / 2) ?_).trans_eq (by rw [centre]; push_cast; rfl)))
  all_goals push_cast; rcases hd with h | h
  all_goals first
    | exact le_abs.2 (Or.inl (by linarith))
    | exact le_abs.2 (Or.inr (by linarith))

end DefectTQFT.SurgeryHQFT.OpenBook

end
