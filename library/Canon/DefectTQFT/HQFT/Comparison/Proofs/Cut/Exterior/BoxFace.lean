/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Region
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Push
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Strip
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# The two sheets of a coupon in the coordinates of its boxes

The page cut at a coupon has two copies of the rectangle of the coupon less the holes of its
slots, one towards the inputs and one towards the outputs.  Opened and pushed, a copy covers its
half of the box of the coupon and, about each hole, the half of the tube of an arc.  In the
coordinates of the boxes of a ribbon graph the formula has neither the slots, the turns nor the
strands in it.  The triangles of the standard segment give so a family of triangles on the
boundary of the thickened graph.

## Main definitions

* `FieldTheoryResults.CutExterior.couponPage`: the rectangle of a coupon less the holes of its slots.
* `FieldTheoryResults.CutExterior.rimPoint`: the point of the thickened graph under a point of a copy.
* `FieldTheoryResults.CutExterior.stdFace`: the triangles of the standard segment moved onto the rectangle.

## Main results

* `FieldTheoryResults.CutExterior.localPush_disc`: the push on the circles about the slots.
* `FieldTheoryResults.CutExterior.couponBox_localPush_mem`: the chamfered box goes into the box.
* `FieldTheoryResults.CutExterior.continuousOn_rimPoint`: the formula is continuous.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook (page)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (segmentTriangles turnedLayering)
open FieldTheoryResults.PinchCollar (Segment)

noncomputable section

namespace FieldTheoryResults.CutExterior

/-! ### One coupon -/

/-- **The rectangle of a coupon with `r` inputs less the holes of its slots**, seen from its first
slot. -/
def couponPage (r : ℕ) : Set ℂ :=
  {z | z.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |z.im| ≤ 1 / 8 ∧
    ∀ j : Fin r, 1 / 20 ≤ ‖z - (j : ℕ)‖}

/-- The height of the chamfered box over a point of the rectangle, as a part of `1 / 8`. -/
def couponRamp (r : ℕ) (z : ℂ) : ℝ :=
  max 0 (min 1 (32 * min (min (z.re + 3 / 8) ((r : ℝ) - 5 / 8 - z.re))
    (min (1 / 8 - z.im) (1 / 8 + z.im))))

theorem Layout.ramp_eq_couponRamp {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)
    (c : Fin L.coupons) (q : ℂ) :
    L.ramp c q = couponRamp (L.size c) (q - L.first c) := by
  simp only [Layout.ramp, couponRamp, sub_re, natCast_re, sub_im, natCast_im, sub_zero]
  ring_nf

/-- The coordinates in the box of a coupon with `r` inputs of a drawn point at a time in turns. -/
def couponBox (r : ℕ) (x : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  ((x.1.re + 3 / 8) / ((r : ℝ) - 1 / 4), (1 - 8 * x.2) / 2, -8 * x.1.im)

/-- The side of a copy: `1` towards the inputs, `false`, and `-1` towards the outputs, `true`. -/
def sheetSign (b : Bool) : ℝ :=
  cond b (-1) 1

theorem abs_sheetSign_mul (b : Bool) {a : ℝ} (ha : 0 ≤ a) : |sheetSign b * a| = a := by
  cases b <;> simp [sheetSign, abs_of_nonneg ha]

/-- The drawn point under a point of a copy off the holes. -/
def farPush (r : ℕ) (b : Bool) (z : ℂ) : ℂ × ℝ :=
  localPush r (z, sheetSign b * (couponRamp r z / 8))

/-- The drawn point under a point of a copy at the offset `o` from the slot `j`, off the half of
its strip next to the hole. -/
def portPush (r : ℕ) (b : Bool) (j : ℕ) (o : ℂ) : ℂ × ℝ :=
  localPush r ((j : ℂ) + ((2 * ‖o‖ - 1 / 20 - stripWidth) / ‖o‖) • o, sheetSign b * (1 / 8))

/-- The coordinates in the box of an arc of a point of a copy at the offset `o` from the end of
the arc, in the half of its strip next to the hole. -/
def tubeBox (b : Bool) (o : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 4 * (squared o).re, 1 / 2 + sheetSign b * ((‖o‖ - 1 / 20) / stripWidth),
    -8 * (squared o).im)

/-- The arc at the slot `j` of a copy: the one that starts there or the one that ends there. -/
def sideArc {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)
    (j : Fin (Γ.size c)) : Γ.Arc :=
  cond b (Γ.perm.symm ⟨c, j⟩) ⟨c, j⟩

open scoped Classical in
/-- **The point of the thickened graph under a point of a copy of the rectangle of a coupon.** -/
def rimPoint {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)
    (z : ℂ) : W.W :=
  if h : ∃ j : Fin (Γ.size c), ‖z - (j : ℕ)‖ ≤ 1 / 16 then
    if ‖z - (h.choose : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 then
      Γ.arc (sideArc Γ c b h.choose) (tubeBox b (z - (h.choose : ℕ)))
    else Γ.coupon c (couponBox (Γ.size c) (portPush (Γ.size c) b h.choose (z - (h.choose : ℕ))))
  else Γ.coupon c (couponBox (Γ.size c) (farPush (Γ.size c) b z))

theorem slot_eq_of_near {r : ℕ} {z : ℂ} {i j : Fin r} (hi : ‖z - (i : ℕ)‖ < 1 / 2)
    (hj : ‖z - (j : ℕ)‖ ≤ 1 / 2) : i = j := by
  by_contra h
  have h1 : (1 : ℝ) ≤ ‖((i : ℕ) : ℂ) - (j : ℕ)‖ := by
    rw [show ((i : ℕ) : ℂ) - (j : ℕ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) by push_cast; ring,
      Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (show ((i : ℤ) - (j : ℤ)) ≠ 0 by omega)
  have h2 := norm_sub_le_norm_sub_add_norm_sub ((i : ℕ) : ℂ) z (j : ℕ)
  rw [norm_sub_rev ((i : ℕ) : ℂ) z] at h2
  linarith

section Rim

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)

theorem rimPoint_of_far {z : ℂ} (h : ∀ j : Fin (Γ.size c), 1 / 16 < ‖z - (j : ℕ)‖) :
    rimPoint Γ c b z = Γ.coupon c (couponBox (Γ.size c) (farPush (Γ.size c) b z)) :=
  dif_neg fun ⟨j, hj⟩ => (h j).not_ge hj

theorem rimPoint_of_near {z : ℂ} {j : Fin (Γ.size c)} (h : ‖z - (j : ℕ)‖ ≤ 1 / 16) :
    rimPoint Γ c b z = if ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 then
        Γ.arc (sideArc Γ c b j) (tubeBox b (z - (j : ℕ)))
      else Γ.coupon c (couponBox (Γ.size c) (portPush (Γ.size c) b j (z - (j : ℕ)))) := by
  have h' : ∃ j : Fin (Γ.size c), ‖z - (j : ℕ)‖ ≤ 1 / 16 := ⟨j, h⟩
  rw [rimPoint, dif_pos h', slot_eq_of_near (i := h'.choose) (j := j)
    (h'.choose_spec.trans_lt (by norm_num)) (h.trans (by norm_num))]

theorem rimPoint_of_tube {z : ℂ} {j : Fin (Γ.size c)}
    (h : ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    rimPoint Γ c b z = Γ.arc (sideArc Γ c b j) (tubeBox b (z - (j : ℕ))) := by
  rw [rimPoint_of_near Γ c b (h.trans (by norm_num [stripWidth])), if_pos h]

theorem rimPoint_of_port {z : ℂ} {j : Fin (Γ.size c)} (h : ‖z - (j : ℕ)‖ ≤ 1 / 16)
    (h' : 1 / 20 + stripWidth / 2 < ‖z - (j : ℕ)‖) :
    rimPoint Γ c b z =
      Γ.coupon c (couponBox (Γ.size c) (portPush (Γ.size c) b j (z - (j : ℕ)))) := by
  rw [rimPoint_of_near Γ c b h, if_neg h'.not_ge]

end Rim

theorem squareRow_eq_of_near {r : ℕ} {x : ℂ × ℝ} {j : Fin r}
    (hx : ‖x.1 - (j : ℕ)‖ < 6 / 25) :
    squareRow r x = ((j : ℕ) + squareMove (x.1 - (j : ℕ)), x.2) := by
  refine Prod.ext ?_ rfl
  show x.1 + ∑ i ∈ Finset.range r, (squareMove (x.1 - i) - (x.1 - i)) = _
  rw [Finset.sum_eq_single (j : ℕ) (fun i hi hij => ?_)
    fun h => absurd (Finset.mem_range.2 j.isLt) h]
  · ring
  · rw [squareMove_of_le ?_, sub_self]
    by_contra hlt
    exact hij (congrArg Fin.val (slot_eq_of_near (i := ⟨i, Finset.mem_range.1 hi⟩) (j := j)
      (lt_trans (not_le.1 hlt) (by norm_num)) (hx.le.trans (by norm_num))))

theorem squareRow_eq_self {r : ℕ} {x : ℂ × ℝ}
    (hx : ∀ j : Fin r, 6 / 25 ≤ ‖x.1 - (j : ℕ)‖) : squareRow r x = x := by
  refine Prod.ext ?_ rfl
  show x.1 + ∑ i ∈ Finset.range r, (squareMove (x.1 - i) - (x.1 - i)) = _
  rw [Finset.sum_eq_zero fun i hi => ?_, add_zero]
  rw [squareMove_of_le (hx ⟨i, Finset.mem_range.1 hi⟩), sub_self]

theorem timeDist_of_abs_le {T : ℝ} (h : |T| ≤ 1 / 8) : timeDist T = |T| := by
  rw [timeDist, show round T = 0 from round_eq_zero_iff.2 ⟨by linarith [(abs_le.1 h).1],
    by linarith [(abs_le.1 h).2]⟩]
  simp

/-- **On the circles about the slots the push only makes squares of them.** -/
theorem localPush_disc {r : ℕ} (hr : 0 < r) (j : Fin r) {o : ℂ} (ho : ‖o‖ = 1 / 20) {T : ℝ}
    (hT : |T| = 1 / 8) : localPush r ((j : ℕ) + o, T) = ((j : ℕ) + squared o, T) := by
  have ht : timeDist T = 1 / 8 := by rw [timeDist_of_abs_le hT.le, hT]
  obtain ⟨h₁, h₂⟩ := coords_of_near (q := ((j : ℕ) : ℂ) + o) (m := j) (δ := 1 / 20)
    (by rw [add_sub_cancel_left, ho])
  rw [localPush, spreadMove_eq_self hr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h₁.trans (by norm_num), (j : ℕ), by push_cast; linarith⟩)))),
    squareRow_eq_of_near (j := j) (by rw [add_sub_cancel_left, ho]; norm_num),
    add_sub_cancel_left, squareMove_eq_squared ho]
  refine lowerMove_eq_self (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ht.ge⟩))))
  have := (mem_square_iff.1 ((squareMove_mem_square_iff o).2 ho.le)).2
  rw [squareMove_eq_squared ho] at this
  simpa using this

/-- **The chamfered box goes into the box.** -/
theorem couponBox_localPush_mem {r : ℕ} (hr : 0 < r) {z : ℂ} {T : ℝ} (hT : |T| ≤ 1 / 8)
    (hre : z.re ∈ Icc (-3 / 8 + |T| / 4) ((r : ℝ) - 5 / 8 - |T| / 4))
    (him : |z.im| ≤ 1 / 8 - |T| / 4) : couponBox r (localPush r (z, T)) ∈ box := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hd := timeDist_of_abs_le hT
  set y := spreadMove r (z, T) with hy
  have hy₂ : y.2 = T := spreadMove_snd r _
  obtain ⟨hy₁, hyi, -⟩ := (spreadMove_mem_iff hr (z, T)).2 (by rw [hd]; exact ⟨hre, him, hT⟩)
  set u := squareRow r y with hu
  have hu₂ : u.2 = T := hy₂
  have key : u.1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |u.1.im| ≤ 1 / 4 := by
    by_cases h : ∃ j : Fin r, ‖y.1 - (j : ℕ)‖ < 6 / 25
    · obtain ⟨j, hj⟩ := h
      rw [hu, squareRow_eq_of_near hj]
      have hs : ‖squareMove (y.1 - (j : ℕ))‖ < 6 / 25 := by
        refine lt_of_not_ge fun h => ?_
        have e := squareMove.injective (squareMove_of_le h)
        rw [e] at h
        exact hj.not_ge h
      obtain ⟨e₁, e₂⟩ := coords_of_near (q := ((j : ℕ) : ℂ) + squareMove (y.1 - (j : ℕ)))
        (m := j) (δ := 6 / 25) (by rw [add_sub_cancel_left]; exact hs.le)
      obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
      have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · push Not at h
      rw [hu, squareRow_eq_self h]
      exact ⟨hy₁, hyi⟩
  obtain ⟨hx₁, hx₂, hx₃⟩ :=
    (lowerMove_mem_iff (r := r) u).2 ⟨key.1, key.2, by rw [hu₂, hd]; exact hT⟩
  have hround : round (localPush r (z, T)).2 = 0 := by
    show round (lowerMove r u).2 = 0
    rw [lowerMove_apply]
    dsimp only
    obtain ⟨k₁, k₂⟩ := timeHeight_mem r u.1
    rw [round_timeBend (by norm_num) (by norm_num) (by linarith) (by linarith), hu₂]
    exact round_eq_zero_iff.2 ⟨by linarith [(abs_le.1 hT).1], by linarith [(abs_le.1 hT).2]⟩
  have hx₃' : |(localPush r (z, T)).2| ≤ 1 / 8 := by
    rw [show lowerMove r u = localPush r (z, T) from rfl, timeDist, hround, Int.cast_zero,
      sub_zero] at hx₃
    exact hx₃
  rw [show lowerMove r u = localPush r (z, T) from rfl] at hx₁ hx₂
  obtain ⟨a₁, a₂⟩ := abs_le.1 hx₂
  obtain ⟨a₃, a₄⟩ := abs_le.1 hx₃'
  refine ⟨⟨div_nonneg (by linarith [hx₁.1]) (by linarith), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show ((localPush r (z, T)).1.re + 3 / 8) / _ ≤ 1
    rw [div_le_one (by linarith)]
    linarith [hx₁.2]
  all_goals simp only [couponBox]; linarith

theorem couponBox_farPush_mem {r : ℕ} (hr : 0 < r) (b : Bool) {z : ℂ} (hz : z ∈ couponPage r) :
    couponBox r (farPush r b z) ∈ box := by
  obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := hz
  obtain ⟨h₄, h₅⟩ := abs_le.1 h₃
  set m := min (min (z.re + 3 / 8) ((r : ℝ) - 5 / 8 - z.re)) (min (1 / 8 - z.im) (1 / 8 + z.im))
    with hm
  have hm₀ : 0 ≤ m := le_min (le_min (by linarith) (by linarith))
      (le_min (by linarith) (by linarith))
  have hR₀ : 0 ≤ couponRamp r z := le_max_left _ _
  have hR₁ : couponRamp r z ≤ 32 * m := max_le (by linarith) (min_le_right _ _)
  have hR₂ : couponRamp r z ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simp only [hm, mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ 32 by norm_num), le_min_iff] at hR₁
  have hT := abs_sheetSign_mul b (a := couponRamp r z / 8) (by linarith)
  refine couponBox_localPush_mem hr (by rw [hT]; linarith) ?_ ?_ <;> rw [hT]
  · constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-- The point of a port at a distance `d ≤ 1 / 16` from its slot. -/
theorem couponBox_port_mem {r : ℕ} (hr : 0 < r) (j : Fin r) {o : ℂ} (ho : ‖o‖ ≤ 1 / 16) {T : ℝ}
    (hT : |T| = 1 / 8) : couponBox r (localPush r ((j : ℕ) + o, T)) ∈ box := by
  obtain ⟨e₁, e₂⟩ := coords_of_near (q := ((j : ℕ) : ℂ) + o) (m := j) (δ := 1 / 16)
    (by rw [add_sub_cancel_left]; exact ho)
  obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
  have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  refine couponBox_localPush_mem hr hT.le ?_ ?_ <;> rw [hT]
  · constructor <;> linarith
  · linarith

theorem couponBox_portPush_mem {r : ℕ} (hr : 0 < r) (b : Bool) (j : Fin r) {o : ℂ}
    (h₀ : 1 / 20 + stripWidth / 2 ≤ ‖o‖) (h₁ : ‖o‖ ≤ 1 / 16) :
    couponBox r (portPush r b j o) ∈ box := by
  refine couponBox_port_mem hr j ?_ (abs_sheetSign_mul b (by norm_num))
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
    div_mul_cancel₀ _ (by linarith)]
  linarith

theorem tubeBox_mem (b : Bool) {o : ℂ} (h₀ : 1 / 20 ≤ ‖o‖)
    (h₁ : ‖o‖ ≤ 1 / 20 + stripWidth / 2) : tubeBox b o ∈ box := by
  have ho : o ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm := maxPart_pos ho
  have hs : squared o ∈ square (1 / 8) := by
    rw [mem_square_iff, squared, ← max_le_iff, maxPart_smul (by positivity)]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨a, a'⟩ := mem_square_iff.1 hs
  obtain ⟨a₁, a₂⟩ := abs_le.1 a
  obtain ⟨a₃, a₄⟩ := abs_le.1 a'
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [tubeBox]
  pick_goal 3
  · cases b <;> simp only [sheetSign, cond_true, cond_false, hw] <;> linarith
  pick_goal 3
  · cases b <;> simp only [sheetSign, cond_true, cond_false, hw] <;> linarith
  all_goals linarith

theorem squared_smul {t : ℝ} (ht : 0 < t) (o : ℂ) : squared (t • o) = squared o := by
  rcases eq_or_ne o 0 with rfl | ho
  · simp
  have := maxPart_pos ho
  rw [squared, squared, maxPart_smul ht.le, smul_smul]
  congr 1
  field_simp

theorem continuous_couponBox (r : ℕ) : Continuous (couponBox r) := by
  unfold couponBox
  fun_prop

theorem continuous_localPush (r : ℕ) : Continuous (localPush r) := by
  unfold localPush squareRow
  have := squareMove.continuous
  exact (lowerMove r).continuous.comp
    ((by fun_prop : Continuous fun x : ℂ × ℝ =>
      (x.1 + ∑ j ∈ Finset.range r, (squareMove (x.1 - j) - (x.1 - j)), x.2)).comp
      (spreadMove r).continuous)

theorem continuous_couponRamp (r : ℕ) : Continuous (couponRamp r) := by
  unfold couponRamp
  fun_prop

theorem continuousOn_squared : ContinuousOn squared {0}ᶜ := by
  have h : ContinuousOn (fun o : ℂ => 8 * max |o.re| |o.im|) {0}ᶜ :=
    (by fun_prop : Continuous fun o : ℂ => 8 * max |o.re| |o.im|).continuousOn
  refine ContinuousOn.smul (continuousOn_const.div h fun o ho => ?_) continuousOn_id
  have := maxPart_pos ho
  positivity

theorem farPush_eq_portPush {r : ℕ} (b : Bool) (j : Fin r) {z : ℂ}
    (h : ‖z - (j : ℕ)‖ = 1 / 16) : farPush r b z = portPush r b j (z - (j : ℕ)) := by
  obtain ⟨e₁, e₂⟩ := coords_of_near h.le
  obtain ⟨e₃, e₄⟩ := abs_le.1 e₂
  obtain ⟨e₅, e₆⟩ := abs_le.1 e₁
  have : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR : couponRamp r z = 1 := by
    rw [couponRamp, min_eq_left, max_eq_right zero_le_one]
    have : (1 / 32 : ℝ) ≤ min (min (z.re + 3 / 8) ((r : ℝ) - 5 / 8 - z.re))
        (min (1 / 8 - z.im) (1 / 8 + z.im)) :=
      le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
    linarith
  rw [farPush, portPush, hR, h, show (2 * (1 / 16 : ℝ) - 1 / 20 - stripWidth) / (1 / 16) = 1 by
    norm_num [stripWidth], one_smul, add_sub_cancel]

/-! ### The formula is continuous -/

section Continuity

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool)

theorem continuousOn_of_isBoxEmbedding {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) :
    ContinuousOn e box := by
  obtain ⟨U, -, hU, hs, -⟩ := he
  exact hs.continuousOn.mono hU

/-- **Where a tube meets the coupon the arc goes on into the port.** -/
theorem arc_eq_coupon_port (j : Fin (Γ.size c)) {o : ℂ}
    (ho : ‖o‖ = 1 / 20 + stripWidth / 2) :
    Γ.arc (sideArc Γ c b j) (tubeBox b o) =
      Γ.coupon c (couponBox (Γ.size c) (portPush (Γ.size c) b j o)) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hpos : (0 : ℝ) < ‖o‖ := by rw [ho, hw]; norm_num
  obtain ⟨m₁, -, m₃⟩ := tubeBox_mem b (o := o) (by rw [ho, hw]; norm_num) ho.le
  have hP : portPush (Γ.size c) b j o =
      ((j : ℕ) + squared o, sheetSign b * (1 / 8)) := by
    have e : 2 * ‖o‖ - 1 / 20 - stripWidth = 1 / 20 := by linarith
    rw [portPush, e, localPush_disc (Γ.size_pos c) j ?_ (abs_sheetSign_mul b (by norm_num)),
      squared_smul (by positivity)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hs : (‖o‖ - 1 / 20) / stripWidth = 1 / 2 := by
    rw [ho, hw]
    norm_num
  have hr : (1 : ℝ) ≤ Γ.size c := Nat.one_le_cast.2 (Γ.size_pos c)
  have hbox : ∀ t : ℝ, couponBox (Γ.size c) (((j : ℕ) : ℂ) + squared o, t) =
      (portPlace (Γ.size c) j (1 / 2 + 4 * (squared o).re), (1 - 8 * t) / 2,
        -8 * (squared o).im) := fun t => by
    simp only [couponBox, portPlace, Prod.mk.injEq, add_re, natCast_re, add_im, natCast_im,
      zero_add, and_true]
    field_simp [show ((Γ.size c : ℕ) : ℝ) - 1 / 4 ≠ 0 by linarith,
      show 4 * ((Γ.size c : ℕ) : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hP, hbox]
  cases b
  · obtain ⟨δ, hδ, h⟩ := Γ.arc_start ⟨c, j⟩
    have e := h _ m₁ _ m₃ 0 (by simpa using hδ)
    simp only [add_zero, mul_zero, tubeBox] at e
    simp only [tubeBox, sideArc, cond_false, sheetSign, hs]
    norm_num at e ⊢
    exact e
  · obtain ⟨δ, hδ, h⟩ := Γ.arc_end (Γ.perm.symm ⟨c, j⟩)
    have e := h _ m₁ _ m₃ 0 (by simpa using hδ)
    rw [Equiv.apply_symm_apply] at e
    simp only [add_zero, mul_zero, tubeBox] at e
    simp only [tubeBox, sideArc, cond_true, sheetSign, hs]
    norm_num at e ⊢
    exact e

/-- **The formula is continuous.** -/
theorem continuousOn_rimPoint : ContinuousOn (rimPoint Γ c b) (couponPage (Γ.size c)) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hn : ∀ j : Fin (Γ.size c), Continuous fun z : ℂ => ‖z - (j : ℕ)‖ := fun j => by fun_prop
  set D := couponPage (Γ.size c) with hD
  set P : Option (Fin (Γ.size c) × Bool) → Set ℂ := fun o => o.elim
    (D ∩ {z | ∀ j : Fin (Γ.size c), 1 / 16 ≤ ‖z - (j : ℕ)‖})
    fun p => cond p.2
      (D ∩ {z | 1 / 20 + stripWidth / 2 ≤ ‖z - (p.1 : ℕ)‖ ∧ ‖z - (p.1 : ℕ)‖ ≤ 1 / 16})
      (D ∩ {z | ‖z - (p.1 : ℕ)‖ ≤ 1 / 20 + stripWidth / 2}) with hP
  have hcov : D = ⋃ o, P o := by
    refine subset_antisymm (fun z hz => mem_iUnion.2 ?_) (iUnion_subset fun o => ?_)
    · by_cases h : ∀ j : Fin (Γ.size c), 1 / 16 ≤ ‖z - (j : ℕ)‖
      · exact ⟨none, hz, h⟩
      · push Not at h
        obtain ⟨j, hj⟩ := h
        rcases le_total ‖z - (j : ℕ)‖ (1 / 20 + stripWidth / 2) with h' | h'
        · exact ⟨some (j, false), hz, h'⟩
        · exact ⟨some (j, true), hz, h', hj.le⟩
    · rcases o with _ | ⟨j, _ | _⟩ <;> exact inter_subset_left
  have hdom : IsClosed D := by
    refine (isClosed_Icc.preimage continuous_re).inter
      ((isClosed_le (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).inter ?_)
    show IsClosed {z : ℂ | ∀ j : Fin (Γ.size c), 1 / 20 ≤ ‖z - (j : ℕ)‖}
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (hn j)
  rw [hcov]
  refine (locallyFinite_of_finite P).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · rcases o with _ | ⟨j, _ | _⟩
    · refine hdom.inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (hn j)
    · exact hdom.inter (isClosed_le (hn j) continuous_const)
    · exact hdom.inter ((isClosed_le continuous_const (hn j)).inter
        (isClosed_le (hn j) continuous_const))
  have hcoupon := continuousOn_of_isBoxEmbedding (Γ.isBoxEmbedding_coupon c)
  rcases o with _ | ⟨j, _ | _⟩
  · refine (hcoupon.comp (Continuous.continuousOn ?_)
      fun z hz => couponBox_farPush_mem (Γ.size_pos c) b hz.1).congr fun z hz => ?_
    · have := continuous_couponRamp (Γ.size c)
      exact (continuous_couponBox _).comp ((continuous_localPush _).comp (by fun_prop))
    by_cases h : ∀ j : Fin (Γ.size c), 1 / 16 < ‖z - (j : ℕ)‖
    · exact rimPoint_of_far Γ c b h
    push Not at h
    obtain ⟨j, hj⟩ := h
    have e : ‖z - (j : ℕ)‖ = 1 / 16 := le_antisymm hj (hz.2 j)
    rw [rimPoint_of_port Γ c b hj (by rw [e, hw]; norm_num), Function.comp_apply,
      farPush_eq_portPush b j e]
  · refine ((continuousOn_of_isBoxEmbedding (Γ.isBoxEmbedding_arc _)).comp ?_
      fun z hz => tubeBox_mem b (hz.1.2.2 j) hz.2).congr fun z hz => rimPoint_of_tube Γ c b hz.2
    have hsq : ContinuousOn (fun z : ℂ => squared (z - (j : ℕ)))
        (D ∩ {z | ‖z - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2}) :=
      continuousOn_squared.comp (continuousOn_id.sub continuousOn_const) fun z hz e => by
        have := hz.1.2.2 j
        rw [show z - (j : ℕ) = 0 from e, norm_zero] at this
        linarith
    have hre := continuous_re.comp_continuousOn hsq
    have him := continuous_im.comp_continuousOn hsq
    exact (continuousOn_const.add (continuousOn_const.mul hre)).prodMk
      ((continuousOn_const.add (continuousOn_const.mul
        (((hn j).continuousOn.sub continuousOn_const).div_const _))).prodMk
        (continuousOn_const.mul him))
  · refine (hcoupon.comp ?_ fun z hz =>
      couponBox_portPush_mem (Γ.size_pos c) b j hz.2.1 hz.2.2).congr fun z hz => ?_
    · refine (continuous_couponBox _).comp_continuousOn
        ((continuous_localPush _).comp_continuousOn ?_)
      refine ContinuousOn.prodMk (ContinuousOn.add continuousOn_const (ContinuousOn.smul
        (f := fun z : ℂ => (2 * ‖z - (j : ℕ)‖ - 1 / 20 - stripWidth) / ‖z - (j : ℕ)‖)
        (g := fun z : ℂ => z - (j : ℕ)) ?_
        (continuousOn_id.sub continuousOn_const))) continuousOn_const
      exact (((continuousOn_const.mul (hn j).continuousOn).sub continuousOn_const).sub
        continuousOn_const).div (hn j).continuousOn fun z hz => by linarith [hz.1.2.2 j]
    rcases hz.2.1.lt_or_eq with h | h
    · exact rimPoint_of_port Γ c b hz.2.2 h
    · rw [rimPoint_of_tube Γ c b h.ge]
      exact arc_eq_coupon_port Γ c b j h.symm

end Continuity

/-! ### The standard segment -/

/-- All slots of a row as one segment. -/
def wholeSegment {r : ℕ} (hr : 0 < r) : Segment r :=
  ⟨0, r, hr, (zero_add r).le⟩

theorem wholeSegment_centre {r : ℕ} (hr : 0 < r) :
    (wholeSegment hr).centre = ((r : ℝ) - 1) / 2 := by
  simp [wholeSegment, Segment.centre]

/-- A moved triangle of the standard segment. -/
def stdMoved {r : ℕ} (hr : 0 < r) (i : segmentTriangles r 0 r) :
    C(stdSimplex ℝ (Fin 3), page r) :=
  ⟨fun q => (wholeSegment hr).movedPoint (⟨(turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
      (i : Fin (4 * (r + 1))) q,
      ((wholeSegment hr).gauge_le_one_iff_exists [] _).2 ⟨i, i.2, q, rfl⟩⟩,
      ⟨1, zero_le_one, le_rfl⟩),
    (wholeSegment hr).continuous_movedPoint.comp
      (((((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
        (i : Fin (4 * (r + 1)))).continuous).subtype_mk _).prodMk continuous_const)⟩

theorem coe_stdMoved_mem {r : ℕ} (hr : 0 < r) (i : segmentTriangles r 0 r)
    (q : stdSimplex ℝ (Fin 3)) : (stdMoved hr i q : ℂ) ∈ couponPage r := by
  set s := wholeSegment hr with hsdef
  set x := stdMoved hr i q with hx
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hsize : (s.size : ℝ) = r := rfl
  have hle : s.rect (s.coord x) ≤ 1 := by
    rw [hx, stdMoved, ContinuousMap.coe_mk, s.coord_movedPoint]
    exact (PinchCollar.size_radialPush_one s.isSize_rect s.isSize_gauge (fun _ => s.gauge_lt_rect)
      h₀ h₁ ((s.gauge_le_one_iff_exists [] _).2 ⟨i, i.2, q, rfl⟩)).1
  obtain ⟨a, a'⟩ := max_le_iff.1 hle
  rw [div_le_one (by rw [hsize]; linarith), abs_le] at a
  rw [div_le_one (by norm_num), abs_le] at a'
  have e : (x : ℂ) = s.centre + s.coord x := by
    conv_lhs => rw [← s.straighten_coord x]
    exact DefectTQFT.SurgeryHQFT.OpenBook.Model.straighten_of_rect r (s.rectSize_le
      (abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩)
      (abs_le.2 ⟨by linarith [a'.1], by linarith [a'.2]⟩))
  have hc : s.centre = ((r : ℝ) - 1) / 2 := wholeSegment_centre hr
  refine ⟨⟨?_, ?_⟩, ?_, fun j => x.2.2 j⟩ <;>
    simp only [e, add_re, ofReal_re, add_im, ofReal_im, zero_add, hc]
  · linarith [a.1]
  · linarith [a.2]
  · exact abs_le.2 ⟨by linarith [a'.1], by linarith [a'.2]⟩

/-- **A triangle of the standard segment moved onto the rectangle of its coupon.** -/
def stdFace {r : ℕ} (hr : 0 < r) (i : segmentTriangles r 0 r) :
    C(stdSimplex ℝ (Fin 3), couponPage r) :=
  ⟨fun q => ⟨stdMoved hr i q, coe_stdMoved_mem hr i q⟩,
    (continuous_subtype_val.comp (stdMoved hr i).continuous).subtype_mk _⟩

/-- The copies of the rectangle of a coupon in the thickened graph. -/
def rimSheet {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons) (b : Bool) :
    C(couponPage (Γ.size c), W.W) :=
  ⟨fun z => rimPoint Γ c b z, (continuousOn_rimPoint Γ c b).domRestrict⟩

end FieldTheoryResults.CutExterior

end
