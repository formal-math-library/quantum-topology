/-
Where the part of a loop lies in the disc of the insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.DiscShape
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Part
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Shear

/-!
# The part of a loop in the disc

The ring between the radii `287 / 100` and `47 / 10` is the place of a loop.  In the coordinates
`(u, v)` of the disc the part of the loop meets the bands next to the two circles on the line
`u = 0` only, and its free ends lie off the ring.  Below the level `1` the sides are either on the
levels which the shear moves by one displacement or far from the insertion.

## Main results

* `DefectTQFT.FRS.LoopRibbon.radius_high`, `DefectTQFT.FRS.LoopCoupon.radius_high`: the squares of
  the radii above the level `1`.
* `DefectTQFT.FRS.LoopRibbon.arm_low`: the sides below the level `1`.
* `DefectTQFT.FRS.LoopRibbon.radius_drawn`, `DefectTQFT.FRS.LoopCoupon.radius_drawn`: the radii
  after a shear as that of a loop.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS

theorem unbend_warp_of_one_le {x y : ℝ} (h : 1 ≤ y) : unbend (warp (x, y)) = (x - 2, y) := by
  rw [warp_of_gain (warpGain_eq_zero (Or.inr (by linarith [chartEps_pos] :
    1 - 3 / 2 * chartEps ≤ (x, y).2)))]
  simp [unbend, lineShift_of_ge (show 1 / 2 ≤ y by linarith)]

namespace LoopRibbon

/-- Above the level `1` the loop is on the line or strictly between the bands. -/
theorem radius_high {r : LoopRibbon} (hr : r ∈ loop) {y : ℝ} (hy : y ∈ Icc r.loopStart r.levels.2)
    (h : 1 ≤ y) :
    r.place y = 2 ∧ (r = base .exit ∨ r = out) ∨
      (r.place y - 2) ^ 2 + y ^ 2 ∈ Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2) := by
  obtain ⟨h1, h2⟩ := loopWidth_mem y
  rcases r with b | _ | _ | _ | _ | _ | _
  case base =>
    obtain rfl := hr b rfl
    rcases le_or_gt y (59 / 20) with h' | h'
    · exact Or.inl ⟨exitPath_of_le h', Or.inl rfl⟩
    · obtain ⟨e1, e2⟩ := exitPath_mem y
      simp only [levels, mem_Icc] at hy
      refine Or.inr ?_
      show (exitPath y - 2) ^ 2 + y ^ 2 ∈ _
      constructor <;> nlinarith
  case armLeft | armRight =>
    simp only [loopStart, levels, mem_Icc] at hy
    refine Or.inr ?_
    have hsq : (293 / 100 : ℝ) ^ 2 < loopWidth y ^ 2 + y ^ 2 ∧
        loopWidth y ^ 2 + y ^ 2 < (46 / 10) ^ 2 := by
      refine ⟨?_, by nlinarith⟩
      rcases le_or_gt (14 / 5) y with h' | h'
      · rw [loopWidth_of_ge h']
        nlinarith
      obtain ⟨⟨q1, -⟩, -⟩ := loopSquare_mem y
      have hs := Real.sq_sqrt (show 0 ≤ 861 / 100 - (y ^ 2 - 1) * circleWeight y by linarith)
      obtain ⟨c0, c1⟩ := circleWeight_mem_Icc y
      have hc : 861 / 100 - y ^ 2 + 1 ≤ 861 / 100 - (y ^ 2 - 1) * circleWeight y := by
        nlinarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ y ^ 2 - 1 by nlinarith) c1]
      rw [loopWidth_eq (by linarith [chartEps_pos])]
      set q := √(861 / 100 - (y ^ 2 - 1) * circleWeight y) with hq
      set s := smoothStep (13 / 5) (14 / 5) y with hs'
      have hs0 : 0 ≤ s := smoothTransition.nonneg _
      have hs1 : s ≤ 1 := smoothTransition.le_one _
      rcases le_or_gt y (13 / 5) with h'' | h''
      · rw [hs', smoothStep_of_le (by norm_num) h'', mul_zero, add_zero]
        nlinarith
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      rcases le_or_gt q 2 with h3 | h3
      · have : q ≤ q + (2 - q) * s := by nlinarith
        nlinarith [mul_le_mul this this hq0 (by nlinarith)]
      · have : 2 ≤ q + (2 - q) * s := by nlinarith
        nlinarith
    simp only [place, mem_Ioo]
    constructor <;> nlinarith [hsq.1, hsq.2]
  case out =>
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  all_goals
    simp only [loopStart, levels, mem_Icc] at hy
    refine Or.inr ?_
    simp only [place, mem_Ioo]
    constructor <;> nlinarith

theorem unbend_warp_snd (q : ℝ × ℝ) : (unbend (warp q)).2 = q.2 :=
  rfl

/-- Below the level `1` a side lies on the levels of the displacement, or far from the axis. -/
theorem arm_low {r : LoopRibbon} (hr : r = armLeft ∨ r = armRight) {y : ℝ}
    (hy : y ∈ Icc (1 - 23 / 4 * chartEps) 1) :
    let u := (unbend (warp (r.place y, y))).1
    (y ≤ 1 - 26 / 5 * chartEps ∧ |u| ≤ 59 / 20 ∨ |u| = √(861 / 100)) ∧
      (r = armRight → 0 < u) ∧ (r = armLeft → u < 0) := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨w1, w2⟩ := loopWidth_mem y
  have hu : ∀ x, (unbend (warp (x, y))).1 = x - 2 + warpGain y * warpWeight x := fun x => by
    simp [unbend, warp, lineShift_of_ge (show 1 / 2 ≤ y by linarith [hy.1])]
    ring
  have key : ∀ x, (29 / 10 < |x - 2| → warpGain y * warpWeight x = 0) ∧
      (|x - 2| ≤ 1 / 5 → warpGain y * warpWeight x = 0) ∧
      |warpGain y * warpWeight x| ≤ 1 / 25 := by
    intro x
    obtain ⟨p1, p1'⟩ := plateau_mem_Icc 1 x
    obtain ⟨p3, p3'⟩ := plateau_mem_Icc 3 x
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · rw [(weights_of_far ?_ ?_).1, mul_zero] <;> rcases lt_abs.1 h with h | h <;>
        first | exact le_abs.2 (Or.inl (by linarith)) | exact le_abs.2 (Or.inr (by linarith))
    · obtain ⟨a, b⟩ := abs_le.1 h
      rw [(weights_of_far (le_abs.2 (Or.inl (by linarith)))
        (le_abs.2 (Or.inr (by linarith)))).1, mul_zero]
    · rw [abs_mul]
      have hw : |warpWeight x| ≤ 4 := abs_le.2 ⟨by simp [warpWeight]; linarith,
        by simp [warpWeight]; linarith⟩
      nlinarith [abs_warpGain_le y, abs_nonneg (warpGain y), abs_nonneg (warpWeight x)]
  have h29 : (29 / 10 : ℝ) < √(861 / 100) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h295 : √(861 / 100) ≤ 59 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  intro u
  rcases le_or_gt y (1 - 26 / 5 * chartEps) with h | h
  · have hsmall : ∀ t : ℝ, |t| = loopWidth y →
        |t + warpGain y * warpWeight (2 + t)| ≤ 59 / 20 ∧
          (0 < t → 0 < t + warpGain y * warpWeight (2 + t)) ∧
          (t < 0 → t + warpGain y * warpWeight (2 + t) < 0) := by
      intro t ht
      obtain ⟨k1, -, k3⟩ := key (2 + t)
      rw [add_sub_cancel_left] at k1
      obtain ⟨a1, a2⟩ := abs_le.1 k3
      refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
      · rcases le_or_gt |t| (29 / 10) with hl | hl
        · exact (abs_add_le _ _).trans (by linarith)
        · rw [k1 hl, add_zero, ht]
          exact w2
      · rw [abs_of_pos h0] at ht
        linarith
      · rw [abs_of_neg h0] at ht
        linarith
    rcases hr with rfl | rfl
    · obtain ⟨b, -, d⟩ := hsmall (-loopWidth y) (by rw [abs_neg, abs_of_pos (by linarith)])
      have e : u = -loopWidth y + warpGain y * warpWeight (2 + -loopWidth y) := by
        simp only [u, hu, place, sub_eq_add_neg]
        ring_nf
      exact ⟨Or.inl ⟨h, e ▸ b⟩, (fun h => nomatch h), fun _ => e ▸ d (by linarith)⟩
    · obtain ⟨b, c, -⟩ := hsmall (loopWidth y) (abs_of_pos (by linarith))
      have e : u = loopWidth y + warpGain y * warpWeight (2 + loopWidth y) := by
        simp only [u, hu, place]
        ring
      exact ⟨Or.inl ⟨h, e ▸ b⟩, fun _ => e ▸ c (by linarith), fun h => nomatch h⟩
  · have hw := loopWidth_of_band h.le hy.2
    rcases hr with rfl | rfl
    · have e : u = -√(861 / 100) := by
        simp only [u, hu, place, hw]
        rw [(key _).1 (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; exact h29)]
        ring
      exact ⟨Or.inr (by rw [e, abs_neg, abs_of_pos (by linarith)]), (fun h => nomatch h),
        fun _ => by rw [e]; linarith⟩
    · have e : u = √(861 / 100) := by
        simp only [u, hu, place, hw]
        rw [(key _).1 (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; exact h29)]
        ring
      exact ⟨Or.inr (by rw [e, abs_of_pos (by linarith)]), fun _ => by rw [e]; linarith,
        fun h => nomatch h⟩

/-- **After the shear** the loop is on the line or strictly between the bands. -/
theorem radius_drawn {φ : ℝ × ℝ → ℝ × ℝ} (hfix : ∀ p : ℝ × ℝ, 1 ≤ p.2 → φ p = p)
    (hfst : ∀ p, (φ p).1 = p.1)
    (hdrop : ∀ u ∈ Icc (-(295 / 100) : ℝ) (295 / 100),
      ∀ v ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps), φ (u, v) = (u, v + loopDrop))
    (hrange : ∀ u, ∀ v ∈ Icc (1 - 6 * chartEps) 1, (φ (u, v)).2 ∈ Icc (-(297 / 100)) 1)
    {r : LoopRibbon} (hr : r ∈ loop) {y : ℝ} (hy : y ∈ Icc r.loopStart r.levels.2) :
    φ (unbend (warp (r.place y, y))) = (0, y) ∧ (r = base .exit ∨ r = out) ∨
      (φ (unbend (warp (r.place y, y)))).1 ^ 2 + (φ (unbend (warp (r.place y, y)))).2 ^ 2 ∈
        Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2) := by
  have := chartEps_pos
  have := chartEps_le
  rcases le_or_gt 1 y with h | h
  · rw [unbend_warp_of_one_le h, hfix _ h]
    rcases radius_high hr hy h with ⟨e, e'⟩ | e'
    · exact Or.inl ⟨by rw [e, sub_self], e'⟩
    · exact Or.inr e'
  have harm : r = armLeft ∨ r = armRight := by
    rcases r with b | _ | _ | _ | _ | _ | _
    case armLeft => exact Or.inl rfl
    case armRight => exact Or.inr rfl
    all_goals
      exfalso
      simp only [loopStart, levels, mem_Icc] at hy
      linarith [hy.1]
  have hy' : y ∈ Icc (1 - 23 / 4 * chartEps) 1 :=
    ⟨by rcases harm with rfl | rfl <;> exact hy.1, h.le⟩
  set p := unbend (warp (r.place y, y)) with hp
  have hp2 : p.2 = y := unbend_warp_snd _
  have hq := hrange p.1 y ⟨by linarith [hy'.1], h.le⟩
  rw [← hp2, Prod.mk.eta] at hq
  refine Or.inr ?_
  rw [hfst]
  rcases (arm_low harm hy').1 with ⟨hlo, hu⟩ | hu
  · obtain ⟨u1, u2⟩ := abs_le.1 hu
    have e : φ p = (p.1, y + loopDrop) := by
      conv_lhs => rw [← Prod.mk.eta (p := p), hp2]
      exact hdrop _ ⟨by linarith, by linarith⟩ _ ⟨by linarith [hy'.1], by linarith⟩
    rw [e]
    have hv : y + loopDrop ≤ -(294 / 100) := by unfold loopDrop; linarith
    have hv' : -(295 / 100) ≤ y + loopDrop := by unfold loopDrop; linarith [hy'.1]
    constructor <;> nlinarith
  · have : p.1 ^ 2 = 861 / 100 := by rw [← sq_abs, hu, sq_sqrt (by norm_num)]
    constructor <;> nlinarith [hq.1, hq.2]

end LoopRibbon

namespace LoopCoupon

/-- The rectangles above the level `1` lie strictly between the bands. -/
theorem radius_high {c : LoopCoupon} (hc : c ∈ loop) {x y : ℝ} (hx : x ∈ Icc c.rect.1.1 c.rect.1.2)
    (hy : y ∈ Icc c.rect.2.1 c.rect.2.2) :
    c = loopPair ∨ 1 ≤ y ∧ (x - 2) ^ 2 + y ^ 2 ∈ Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2) := by
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  case loopPair => exact Or.inl rfl
  all_goals
    simp only [rect, mem_Icc] at hx hy
    refine Or.inr ⟨by linarith, ?_, ?_⟩ <;> nlinarith

/-- The lower pair lies away from the slots, on the levels of the displacement. -/
theorem loopPair_low {x y : ℝ} (hx : x ∈ Icc loopPair.rect.1.1 loopPair.rect.1.2)
    (hy : y ∈ Icc loopPair.rect.2.1 loopPair.rect.2.2) :
    unbend (warp (x, y)) = (x - 2, y) ∧ |x - 2| ≤ 1 / 4 ∧
      y ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps) := by
  have := chartEps_pos
  have := chartEps_le
  simp only [rect, mem_Icc] at hx hy
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [warp_of_weight (weights_of_far (x := x) (le_abs.2 (Or.inl (by linarith)))
    (le_abs.2 (Or.inr (by linarith)))).1]
  simp [unbend, lineShift_of_ge (show 1 / 2 ≤ y by linarith)]

/-- **After the shear** the rectangles lie strictly between the bands. -/
theorem radius_drawn {φ : ℝ × ℝ → ℝ × ℝ} (hfix : ∀ p : ℝ × ℝ, 1 ≤ p.2 → φ p = p)
    (hdrop : ∀ u ∈ Icc (-(295 / 100) : ℝ) (295 / 100),
      ∀ v ∈ Icc (1 - 6 * chartEps) (1 - 509 / 100 * chartEps), φ (u, v) = (u, v + loopDrop))
    {c : LoopCoupon} (hc : c ∈ loop) {x y : ℝ} (hx : x ∈ Icc c.rect.1.1 c.rect.1.2)
    (hy : y ∈ Icc c.rect.2.1 c.rect.2.2) :
    (φ (unbend (warp (x, y)))).1 ^ 2 + (φ (unbend (warp (x, y)))).2 ^ 2 ∈
      Ioo ((293 / 100) ^ 2 : ℝ) ((46 / 10) ^ 2) := by
  rcases radius_high hc hx hy with rfl | ⟨h, e⟩
  · obtain ⟨e, hu, hv⟩ := loopPair_low hx hy
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    rw [e, hdrop _ ⟨by linarith, by linarith⟩ _ hv]
    have := chartEps_pos
    have := chartEps_le
    simp only [rect, mem_Icc] at hy
    have h1 : y + loopDrop ≤ -(295 / 100) := by unfold loopDrop; linarith [hy.2]
    have h2 : -(296 / 100) ≤ y + loopDrop := by unfold loopDrop; linarith [hy.1]
    constructor <;> nlinarith
  · rwa [unbend_warp_of_one_le h, hfix _ h]

end LoopCoupon

end DefectTQFT.FRS

end
