/-
The fronts of the sweep rise from the face to the corner.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Linearise
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RowPlumbing
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Stretch

/-!
# The fronts of the sweep

Either coordinate of the face is read along one side of the loop of the child: the radius of the
fibres along the far half of the band and over the box, then the place along the near half.
Both rise with the push and fall with the imaginary coordinates.  The pulled front is beyond the
face and behind the front of the corner, so that the straight moves between them rise.

## Main definitions

* `DiscEmbedding.CapModel.sideFront`: one coordinate of the face.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_isRising_stretch`: the fronts rise.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.continuousOn_stretch`: they are continuous.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.stretch_ends`: their ends stay on the glued places.
-/

open Set Real

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

/-- One coordinate of the face along the loop, `ρ` being the place along the near half. -/
def sideFront (ρ : ℝ → ℝ) (e s a b : ℝ) : ℝ :=
  if arctan 4 < a then ρ (bandRe (-|bandLevel a|) (√((loopRadii s a).1 ^ 2 - b ^ 2)))
  else e * √((loopRadii s a).1 ^ 2 - b ^ 2)

theorem loopRadii_neg (s a : ℝ) : (loopRadii s (-a)).1 = (loopRadii s a).2 := by
  rcases le_or_gt |a| (arctan 4) with h | h
  · rw [loopRadii, if_pos (by rwa [abs_neg]), loopRadii, if_pos h, neg_div]
  have h4 := arctan_four_pos
  have hb : bandLevel (-a) = -bandLevel a := by
    rcases lt_abs.1 h with h' | h'
    · rw [bandLevel, if_neg (by linarith), bandLevel, if_pos (h4.trans h'), ← neg_div, neg_neg]
      ring_nf
    · rw [bandLevel, if_pos (by linarith), bandLevel, if_neg (by linarith), ← neg_div]
      ring_nf
  have hs : bandScale (-bandLevel a) = bandScale (bandLevel a) := by simp [bandScale]
  rw [loopRadii, if_neg (by rw [abs_neg]; linarith), loopRadii, if_neg (not_le.2 h), hb]
  rcases lt_abs.1 h with h' | h'
  · rw [if_neg (show ¬0 < -a by linarith), if_pos (h4.trans h'), hs]
  · rw [if_pos (show 0 < -a by linarith), if_neg (show ¬0 < a by linarith), abs_neg]

/-- The two coordinates are the two sides. -/
theorem loopFront_eq (t L e s a : ℝ) (B : ℝ × ℝ) :
    loopFront t L e s a B = (sideFront (rowCoord t L e) e s a B.1,
      sideFront (fun y => L - rowCoord t L e (-y)) e s (-a) B.2) := by
  rw [loopFront, sideFront, sideFront, loopRadii_neg]
  refine Prod.ext rfl ?_
  rcases lt_or_ge a (-arctan 4) with h | h
  · have h4 := arctan_four_pos
    have hb : bandLevel (-a) = -bandLevel a := by
      rw [bandLevel, if_pos (by linarith), bandLevel, if_neg (by linarith), ← neg_div]
      ring_nf
    simp only [if_pos h, if_pos (show arctan 4 < -a by linarith), hb, abs_neg]
  · simp only [if_neg (not_lt.2 h), if_neg (show ¬arctan 4 < -a by linarith)]

variable {ρ : ℝ → ℝ} {e s s' a c b : ℝ}

/-- Along the far half of the band. -/
theorem sideFront_far (h : a ∈ Icc (-π) (-arctan 4)) :
    sideFront ρ e s a b = e * √(pushRadius s (bandScale (leftLevel a)) ^ 2 - b ^ 2) := by
  have h4 := arctan_four_pos
  rw [sideFront, if_neg (by linarith [h.2]), (loopParts_left s h).1]

/-- Over the box. -/
theorem sideFront_box (h : a ∈ Icc (-arctan 4) (arctan 4)) :
    sideFront ρ e s a b = e * √(pushRadius s (boxRadius (a / arctan 4)) ^ 2 - b ^ 2) := by
  rw [sideFront, if_neg (not_lt.2 h.2), loopRadii, if_pos (abs_le.2 h)]

/-- Along the near half of the band. -/
theorem sideFront_near (hρ : ∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) (h : a ∈ Icc (arctan 4) π) :
    sideFront ρ e s a b =
      ρ (bandRe (rightLevel a) (√(bandGrowth (rightLevel a) ^ 2 - b ^ 2))) := by
  have hl := rightLevel_mem h
  have hab : -|rightLevel a| = rightLevel a := by rw [abs_of_nonpos hl.2, neg_neg]
  rw [sideFront, (loopParts_right s h).1, hab]
  rcases h.1.eq_or_lt with rfl | hlt
  · have hl' : rightLevel (arctan 4) = -3 := by
      rw [rightLevel, neg_div, mul_div_assoc, div_self pi_sub_arctan_four_pos.ne', mul_one]
    have hz : √((1 : ℝ) - b ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    rw [if_neg (lt_irrefl _), hl', bandGrowth_neg_three]
    simp only [bandRe, bandShift_neg_three, one_pow, sub_zero, one_mul, zero_mul, add_zero]
    rw [hρ _ (by linarith)]
    ring
  · rw [if_pos hlt, show bandLevel a = rightLevel a by
      rw [bandLevel, if_pos (arctan_four_pos.trans hlt), rightLevel], hab]

theorem exists_bandAngle {l : ℝ} (hl : l ∈ Icc (-3 : ℝ) 0) (hb : |b| ≤ 1) :
    ∃ φ, 0 ≤ cos φ ∧ bandGrowth l * sin φ = b ∧
      bandGrowth l * cos φ = √(bandGrowth l ^ 2 - b ^ 2) := by
  have hg : 1 ≤ bandGrowth l := (one_le_bandRadius hl.1).trans (bandGrowth_mem hl.1 hl.2).1
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  refine ⟨arcsin (b / bandGrowth l), cos_arcsin_nonneg _, ?_, ?_⟩
  · rw [sin_arcsin (by rw [le_div_iff₀ (by linarith)]; linarith)
      (by rw [div_le_one (by linarith)]; linarith)]
    field_simp
  · conv_lhs => rw [cos_arcsin, ← Real.sqrt_sq (show (0 : ℝ) ≤ bandGrowth l by linarith)]
    rw [← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show (0 : ℝ) ≤ bandGrowth l by linarith)]
    congr 1
    field_simp

theorem bandRe_lt {l l' : ℝ} (hl : -3 ≤ l) (hll : l < l') (hl' : l' ≤ 0) (hb : |b| ≤ 1) :
    bandRe l (√(bandGrowth l ^ 2 - b ^ 2)) < bandRe l' (√(bandGrowth l' ^ 2 - b ^ 2)) := by
  obtain ⟨φ, c1, s1, e1⟩ := exists_bandAngle ⟨hl, hll.le.trans hl'⟩ hb
  obtain ⟨ψ, c2, s2, e2⟩ := exists_bandAngle ⟨hl.trans hll.le, hl'⟩ hb
  rw [← e1, ← e2]
  exact bandPlace_lt hl hll hl' c1 c2 (s1.trans s2.symm)

theorem bandScale_mono {l l' : ℝ} (hl : 0 ≤ l) (hll : l ≤ l') (hl' : l' ≤ 3) :
    bandScale l ≤ bandScale l' := by
  rw [bandScale, bandScale, abs_of_nonneg hl, abs_of_nonneg (hl.trans hll)]
  have hR' := one_le_bandRadius (show -3 ≤ -l' by linarith)
  have hR := bandRadius_strictMonoOn.monotoneOn (show -3 ≤ -l' by linarith)
    (show -3 ≤ -l by linarith) (neg_le_neg hll)
  have h2 := bandRadius_lt_two (show -3 ≤ -l' by linarith) (by linarith)
  have hS := bandShift_mono (neg_le_neg hll)
  have hw := boxWidth_pos
  have hA : boxWidth / bandRadius (-l) ≤ boxWidth / bandRadius (-l') :=
    div_le_div_of_nonneg_left hw.le (by linarith) hR
  have hB : boxWidth / 2 ≤ boxWidth / bandRadius (-l') :=
    div_le_div_of_nonneg_left hw.le (by linarith) h2.le
  nlinarith [mul_nonneg (sub_nonneg.2 (bandShift_mem (-l)).2) (sub_nonneg.2 hA),
    mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 hB)]

theorem bandScale_zero : bandScale 0 = boxWidth / 2 := by
  simp [bandScale, show bandShift 0 = 1 from smoothTransition.one_of_one_le (by norm_num)]

theorem le_pushRadius (hs : 0 ≤ s) {r : ℝ} (hr : 0 ≤ r) : r ≤ pushRadius s r :=
  le_mul_of_one_le_left hr (le_add_of_nonneg_right (mul_nonneg hs (le_max_left _ _)))

theorem pushRadius_mono_left (hss : s ≤ s') {r : ℝ} (hr : 0 ≤ r) :
    pushRadius s r ≤ pushRadius s' r :=
  mul_le_mul_of_nonneg_right (by nlinarith [le_max_left (0 : ℝ) (1 - r)]) hr

theorem pushRadius_lt_left (hss : s < s') {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    pushRadius s r < pushRadius s' r := by
  refine mul_lt_mul_of_pos_right ?_ h0
  rw [max_eq_right (by linarith)]
  nlinarith

/-- The radius before the near half: at least half the width, below `1` before the end. -/
theorem farRadius_cases (ha : a ∈ Icc (-π) (arctan 4)) :
    ∃ r ∈ Icc (1 / 16 : ℝ) 1, (a < arctan 4 → r < 1) ∧
      ∀ ρ : ℝ → ℝ, ∀ e s b, sideFront ρ e s a b = e * √(pushRadius s r ^ 2 - b ^ 2) := by
  have h4 := arctan_four_pos
  rcases le_total a (-arctan 4) with h | h
  · obtain ⟨l1, l2⟩ := leftLevel_mem ⟨ha.1, h⟩
    have h1 := bandScale_mono le_rfl l1 l2
    have h2 := bandScale_mono l1 l2 le_rfl
    rw [bandScale_zero] at h1
    rw [bandScale_three.1] at h2
    have hw : boxWidth = 1 / 8 := rfl
    exact ⟨_, ⟨by linarith, by linarith⟩, fun _ => by linarith,
      fun ρ e s b => sideFront_far ⟨ha.1, h⟩⟩
  · have hY : |a / arctan 4| ≤ 1 := by
      rw [abs_div, abs_of_pos h4, div_le_one h4]; exact abs_le.2 ⟨h, ha.2⟩
    obtain ⟨r1, r2⟩ := boxRadius_mem hY
    refine ⟨_, ⟨?_, r2⟩, fun h' => ?_, fun ρ e s b => sideFront_box ⟨h, ha.2⟩⟩
    · norm_num [boxWidth] at r1 ⊢; linarith
    · rw [← boxRadius_one]
      exact boxRadius_strictMono ((div_lt_one h4).2 h')

theorem sqrt_pushRadius_lt (hs : s ∈ Icc (0 : ℝ) (1 / 4)) (hb : |b| ≤ 1 / 32) {r r' : ℝ}
    (hr : 1 / 16 ≤ r) (h : r < r') :
    √(pushRadius s r ^ 2 - b ^ 2) < √(pushRadius s r' ^ 2 - b ^ 2) := by
  have h1 : pushRadius s r < pushRadius s r' := strictMono_pushRadius
    ⟨hs.1, by linarith [hs.2]⟩ (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) h
  have h2 := le_pushRadius hs.1 (show 0 ≤ r by linarith)
  refine Real.sqrt_lt_sqrt ?_ ?_ <;> nlinarith [sq_abs b, abs_nonneg b]

section Side

variable (hρ : ∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) (hm : StrictMono ρ) (he : 0 < e)
  (hb : |b| ≤ 1 / 32)
include hρ hm he hb

theorem sideFront_strictMonoOn (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    StrictMonoOn (fun a => sideFront ρ e s a b) (Icc (-arctan 4) π) := by
  have h4 := arctan_four_pos
  have hπ := pi_sub_arctan_four_pos
  have hbox : StrictMonoOn (fun a => sideFront ρ e s a b) (Icc (-arctan 4) (arctan 4)) := by
    intro x hx y hy hxy
    have hX : |x / arctan 4| ≤ 1 := by
      rw [abs_div, abs_of_pos h4, div_le_one h4]; exact abs_le.2 hx
    simp only [sideFront_box hx, sideFront_box hy]
    refine mul_lt_mul_of_pos_left (sqrt_pushRadius_lt hs hb ?_
      (boxRadius_strictMono (div_lt_div_of_pos_right hxy h4))) he
    have := (boxRadius_mem hX).1
    norm_num [boxWidth] at this ⊢
    linarith
  have hnear : StrictMonoOn (fun a => sideFront ρ e s a b) (Icc (arctan 4) π) := by
    intro x hx y hy hxy
    simp only [sideFront_near hρ hx, sideFront_near hρ hy]
    refine hm (bandRe_lt (rightLevel_mem hx).1 ?_ (rightLevel_mem hy).2 (by linarith))
    rw [rightLevel, rightLevel, div_lt_div_iff_of_pos_right hπ]
    linarith
  have := hbox.union hnear (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
  rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this

theorem sideFront_monotoneOn (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    MonotoneOn (fun a => sideFront ρ e s a b) (Icc (-π) π) := by
  have h4 := arctan_four_pos
  have hπ := pi_sub_arctan_four_pos
  have hfar : MonotoneOn (fun a => sideFront ρ e s a b) (Icc (-π) (-arctan 4)) := by
    intro x hx y hy hxy
    obtain ⟨x1, x2⟩ := leftLevel_mem hx
    obtain ⟨y1, y2⟩ := leftLevel_mem hy
    simp only [sideFront_far hx, sideFront_far hy]
    have h : bandScale (leftLevel x) ≤ bandScale (leftLevel y) := bandScale_mono x1
      (by rw [leftLevel, leftLevel, div_le_div_iff_of_pos_right hπ]; linarith) y2
    have hlow : 1 / 16 ≤ bandScale (leftLevel x) := by
      have := bandScale_mono le_rfl x1 x2
      rw [bandScale_zero] at this
      norm_num [boxWidth] at this ⊢
      linarith
    rcases h.eq_or_lt with h' | h'
    · rw [h']
    · exact (mul_lt_mul_of_pos_left (sqrt_pushRadius_lt hs hb hlow h') he).le
  have := hfar.union_right (sideFront_strictMonoOn hρ hm he hb hs).monotoneOn
    (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
  rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this

theorem sideFront_lt (hs : s ∈ Icc (0 : ℝ) (1 / 4)) (ha : a ∈ Icc (-π) π) (hc : c ∈ Icc (-π) π)
    (hac : a < c) (h : -arctan 4 < c) : sideFront ρ e s a b < sideFront ρ e s c b := by
  rcases le_total (-arctan 4) a with h' | h'
  · exact sideFront_strictMonoOn hρ hm he hb hs ⟨h', ha.2⟩ ⟨h.le, hc.2⟩ hac
  · have h4 := arctan_four_pos
    have hmem : -arctan 4 ∈ Icc (-π) π :=
      ⟨by linarith [pi_sub_arctan_four_pos], by linarith [pi_pos]⟩
    exact (sideFront_monotoneOn hρ hm he hb hs ha hmem h').trans_lt
      (sideFront_strictMonoOn hρ hm he hb hs ⟨le_rfl, hmem.2⟩ ⟨h.le, hc.2⟩ h)

omit hm hb in
theorem sideFront_push_le (hs : 0 ≤ s) (hss : s ≤ s') (ha : a ∈ Icc (-π) π) :
    sideFront ρ e s a b ≤ sideFront ρ e s' a b := by
  rcases le_total (arctan 4) a with h | h
  · rw [sideFront_near hρ ⟨h, ha.2⟩, sideFront_near hρ ⟨h, ha.2⟩]
  · obtain ⟨r, ⟨r1, -⟩, -, hr⟩ := farRadius_cases ⟨ha.1, h⟩
    rw [hr, hr]
    have := pushRadius_mono_left hss (show 0 ≤ r by linarith)
    have := le_pushRadius hs (show 0 ≤ r by linarith)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) he.le

omit hρ hm in
theorem sideFront_push_lt (hs : 0 ≤ s) (hss : s < s') (ha : a ∈ Ico (-π) (arctan 4)) :
    sideFront ρ e s a b < sideFront ρ e s' a b := by
  obtain ⟨r, ⟨r1, -⟩, r2, hr⟩ := farRadius_cases (Ico_subset_Icc_self ha)
  rw [hr, hr]
  have := pushRadius_lt_left hss (show 0 < r by linarith) (r2 ha.2)
  have := le_pushRadius hs (show 0 ≤ r by linarith)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) he <;>
    nlinarith [sq_abs b, abs_nonneg b]

omit hb in
theorem sideFront_le_zero (ha : a ∈ Icc (-π) π) :
    sideFront ρ e s a b ≤ sideFront ρ e s a 0 := by
  have hz : ∀ r : ℝ, √(r ^ 2 - b ^ 2) ≤ √(r ^ 2 - 0 ^ 2) := fun r =>
    Real.sqrt_le_sqrt (by nlinarith)
  rcases le_total (arctan 4) a with h | h
  · rw [sideFront_near hρ ⟨h, ha.2⟩, sideFront_near hρ ⟨h, ha.2⟩]
    refine hm.monotone ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hz _))
      (sub_nonneg.2 (bandShift_mem _).2)) le_rfl
  · obtain ⟨r, -, -, hr⟩ := farRadius_cases ⟨ha.1, h⟩
    rw [hr, hr]
    exact mul_le_mul_of_nonneg_left (hz _) he.le

theorem sideFront_nonneg (hs : s ∈ Icc (0 : ℝ) (1 / 4)) (ha : a ∈ Icc (-π) π) :
    0 ≤ sideFront ρ e s a b := by
  have hπ := pi_pos
  refine le_trans ?_ (sideFront_monotoneOn hρ hm he hb hs ⟨le_rfl, by linarith⟩ ha ha.1)
  dsimp only
  rw [sideFront_far ⟨le_rfl, by linarith [pi_sub_arctan_four_pos]⟩]
  positivity

end Side

/-- At its last place the side is at the middle of the band. -/
theorem sideFront_pi (hρ : ∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) :
    sideFront ρ e s π b = ρ 0 := by
  rw [sideFront_near hρ ⟨by linarith [pi_sub_arctan_four_pos], le_rfl⟩]
  simp [rightLevel, bandRe, show bandShift 0 = 1 from smoothTransition.one_of_one_le (by norm_num)]

theorem sideFront_neg_pi :
    sideFront ρ e s (-π) b = e * √(pushRadius s (bandScale 0) ^ 2 - b ^ 2) := by
  rw [sideFront_far ⟨le_rfl, by linarith [pi_sub_arctan_four_pos]⟩]
  simp [leftLevel]

/-- Up to the near half the side is within the scale. -/
theorem sideFront_le_scale (he : 0 ≤ e) (hs : s ∈ Icc (0 : ℝ) (1 / 4))
    (ha : a ∈ Icc (-π) (arctan 4)) : sideFront ρ e s a 0 ≤ e := by
  obtain ⟨r, ⟨r1, r2⟩, -, hr⟩ := farRadius_cases ha
  rw [hr]
  refine mul_le_of_le_one_right he (Real.sqrt_le_one.2 ?_)
  have h1 := (strictMono_pushRadius (s := s) ⟨hs.1, by linarith [hs.2]⟩).monotoneOn
    (mem_Ici.2 (show 0 ≤ r by linarith)) (mem_Ici.2 zero_le_one) r2
  have h2 := le_pushRadius hs.1 (show 0 ≤ r by linarith)
  rw [pushRadius] at h2 ⊢
  norm_num at h1
  nlinarith

/-- Along the near half the side is behind the straight place. -/
theorem sideFront_le_straight (hρ : ∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) (hm : Monotone ρ)
    (ha : a ∈ Icc (arctan 4) π) : sideFront ρ e s a 0 ≤ ρ (2 * rightLevel a / 3) := by
  obtain ⟨l1, l2⟩ := rightLevel_mem ha
  rw [sideFront_near hρ ha]
  refine hm ?_
  have h := radial_le_straight (φ := 0) l1 l2
  rw [Real.cos_zero, mul_one] at h
  have hg : 0 ≤ bandGrowth (rightLevel a) := by
    linarith [one_le_bandRadius l1, (bandGrowth_mem l1 l2).1]
  simp only [bandRe, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hg]
  nlinarith [(bandShift_mem (rightLevel a)).2]

theorem continuousOn_sideFront (hρ : ∀ y ≤ -(5 / 2 : ℝ), ρ y = e * (y + 4)) (hc : Continuous ρ) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => sideFront ρ e q.1 q.2.1 q.2.2)
      (univ ×ˢ Icc (-π) π ×ˢ univ) := by
  have h4 := arctan_four_pos
  have hπ := pi_sub_arctan_four_pos
  have hcov : (univ : Set ℝ) ×ˢ Icc (-π) π ×ˢ (univ : Set ℝ) =
      univ ×ˢ Icc (-π) (-arctan 4) ×ˢ univ ∪ (univ ×ˢ Icc (-arctan 4) (arctan 4) ×ˢ univ ∪
        univ ×ˢ Icc (arctan 4) π ×ˢ univ) := by
    rw [← Icc_union_Icc_eq_Icc (show -π ≤ -arctan 4 by linarith) (show -arctan 4 ≤ π by linarith),
      ← Icc_union_Icc_eq_Icc (show -arctan 4 ≤ arctan 4 by linarith)
        (show arctan 4 ≤ π by linarith)]
    simp only [union_prod, prod_union]
  have hS := smoothTransition.continuous
  have hR : Continuous bandRadius := by
    have e : bandRadius = boxRadius ∘ bandHeight := funext bandRadius_eq_boxRadius
    rw [e]
    exact continuous_boxRadius.comp (by unfold bandHeight; fun_prop)
  have hsh : Continuous bandShift := hS.comp (by fun_prop)
  have hgr : Continuous bandGrowth := by unfold bandGrowth; fun_prop
  have hsc : Continuous bandScale := by
    have hne : ∀ l : ℝ, bandRadius (-|l|) ≠ 0 := fun l => by
      rw [bandRadius_eq_boxRadius]; exact (boxRadius_pos _).ne'
    unfold bandScale
    fun_prop (disch := exact hne _)
  have hlr : Continuous rightLevel := by unfold rightLevel; fun_prop
  have hll : Continuous leftLevel := by unfold leftLevel; fun_prop
  have hp : ∀ {g : ℝ × ℝ × ℝ → ℝ}, Continuous g →
      Continuous fun q : ℝ × ℝ × ℝ => e * √(pushRadius q.1 (g q) ^ 2 - q.2.2 ^ 2) := by
    intro g hg
    unfold pushRadius
    fun_prop
  have hcl : ∀ x y : ℝ, IsClosed ((univ : Set ℝ) ×ˢ Icc x y ×ˢ (univ : Set ℝ)) := fun x y =>
    isClosed_univ.prod (isClosed_Icc.prod isClosed_univ)
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
    ?_ ?_ (hcl _ _) (hcl _ _))
    (hcl _ _) ((hcl _ _).union (hcl _ _))
  · exact (hp (g := fun q => bandScale (leftLevel q.2.1)) (by fun_prop)).continuousOn.congr
      fun q hq => sideFront_far hq.2.1
  · exact (hp (g := fun q => boxRadius (q.2.1 / arctan 4))
      (continuous_boxRadius.comp (by fun_prop))).continuousOn.congr fun q hq => sideFront_box hq.2.1
  · refine Continuous.continuousOn (f := fun q : ℝ × ℝ × ℝ =>
      ρ (bandRe (rightLevel q.2.1) (√(bandGrowth (rightLevel q.2.1) ^ 2 - q.2.2 ^ 2))))
      ?_ |>.congr fun q hq => sideFront_near hρ hq.2.1
    unfold bandRe
    fun_prop

/-! ### Fronts and straight moves between them -/

/-- Straight combinations of fronts are fronts. -/
theorem IsFront.mix {I S : Set ℝ} {Γ Δ : ℝ → ℝ × ℝ} (h : IsFront I S Γ) (h' : IsFront I S Δ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    IsFront I S fun a => p • Γ a + q • Δ a := by
  have key : ∀ {x x' y y' : ℝ}, x < y → x' < y' → p * x + q * x' < p * y + q * y' :=
    fun {x x' y y'} hx hy => by
      rcases hp.eq_or_lt with e | e
      · subst e; nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hx e, mul_le_mul_of_nonneg_left hy.le hq]
  exact
    { fst_le := fun a ha b hb hab => by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h.fst_le a ha b hb hab) hp)
          (mul_le_mul_of_nonneg_left (h'.fst_le a ha b hb hab) hq)
      snd_le := fun a ha b hb hab => by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h.snd_le a ha b hb hab) hp)
          (mul_le_mul_of_nonneg_left (h'.snd_le a ha b hb hab) hq)
      fst_lt := fun a ha b hb hab hS => by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact key (h.fst_lt a ha b hb hab hS) (h'.fst_lt a ha b hb hab hS)
      snd_lt := fun a ha b hb hab hS => by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact key (h.snd_lt a ha b hb hab hS) (h'.snd_lt a ha b hb hab hS)
      mem_of_le := h.mem_of_le }

theorem monotoneOn_three {f : ℝ → ℝ} (h1 : MonotoneOn f (Icc (-1) 0))
    (h2 : MonotoneOn f (Icc 0 1)) (h3 : MonotoneOn f (Icc 1 2)) : MonotoneOn f (Icc (-1) 2) := by
  have := (h1.union_right h2 (isGreatest_Icc (by norm_num)) (isLeast_Icc zero_le_one))
  rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at this
  have := this.union_right h3 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem strictMonoOn_three {f : ℝ → ℝ} (h1 : StrictMonoOn f (Icc (-1) 0))
    (h2 : StrictMonoOn f (Icc 0 1)) (h3 : StrictMonoOn f (Icc 1 2)) :
    StrictMonoOn f (Icc (-1) 2) := by
  have := (h1.union h2 (isGreatest_Icc (by norm_num)) (isLeast_Icc zero_le_one))
  rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at this
  have := this.union h3 (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem socketParam_mem (ha : a ∈ Icc (-π) π) :
    socketParam a ∈ Icc (-13 / 64 : ℝ) (51 / 64) := by
  have hl : (-π : ℝ) ∈ Icc (-π) π := ⟨le_rfl, by linarith [pi_pos]⟩
  have hr : (π : ℝ) ∈ Icc (-π) π := ⟨by linarith [pi_pos], le_rfl⟩
  refine ⟨?_, socketParam_pi ▸ strictMonoOn_socketParam.monotoneOn ha hr ha.2⟩
  exact socketParam_neg_pi ▸ strictMonoOn_socketParam.monotoneOn hl ha ha.1

theorem socketParam_le_iff (ha : a ∈ Icc (-π) π) :
    socketParam a ≤ 5 / 8 ↔ a ≤ 2 / 3 * arctan 4 := by
  have h4 := arctan_four_pos
  have h : 2 / 3 * arctan 4 ∈ Icc (-π) π :=
    ⟨by linarith [pi_pos], by linarith [pi_sub_arctan_four_pos]⟩
  have e : socketParam (2 / 3 * arctan 4) = 5 / 8 := by
    rw [socketParam, if_neg (by linarith), if_neg (by linarith), mul_div_assoc, div_self h4.ne']
    norm_num
  rw [← e, strictMonoOn_socketParam.le_iff_le ha h]

theorem socketParam_near (ha : a ∈ Icc (arctan 4) π) :
    socketParam a = 51 / 64 + rightLevel a / 384 := by
  have h4 := arctan_four_pos
  rcases ha.1.eq_or_lt with rfl | h
  · rw [socketParam, if_neg (lt_irrefl _), if_neg (by linarith), div_self h4.ne', rightLevel,
      neg_div, mul_div_assoc, div_self pi_sub_arctan_four_pos.ne']
    norm_num
  · rw [socketParam, if_pos h, bandLevel, if_pos (h4.trans h), rightLevel]

theorem socketParam_far (ha : a ∈ Icc (-π) (-arctan 4)) :
    socketParam a = -13 / 64 + leftLevel a / 384 := by
  have h4 := arctan_four_pos
  rcases ha.2.eq_or_lt with rfl | h
  · rw [socketParam, if_neg (by linarith), if_neg (lt_irrefl _), leftLevel, neg_div,
      div_self h4.ne', ← sub_eq_add_neg, mul_div_assoc, div_self pi_sub_arctan_four_pos.ne']
    norm_num
  · rw [socketParam, if_neg (by linarith), if_pos h, bandLevel, if_neg (by linarith), leftLevel]

theorem continuousOn_socketParam : ContinuousOn socketParam (Icc (-π) π) := by
  have h4 := arctan_four_pos
  have hπ := pi_sub_arctan_four_pos
  have hcl : ∀ x y : ℝ, IsClosed (Icc x y) := fun x y => isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (show -π ≤ -arctan 4 by linarith) (show -arctan 4 ≤ π by linarith),
    ← Icc_union_Icc_eq_Icc (show -arctan 4 ≤ arctan 4 by linarith) (show arctan 4 ≤ π by linarith)]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
    ?_ ?_ (hcl _ _) (hcl _ _))
    (hcl _ _) ((hcl _ _).union (hcl _ _))
  · refine Continuous.continuousOn (f := fun a => -13 / 64 + leftLevel a / 384) ?_ |>.congr
      fun a ha => socketParam_far ha
    unfold leftLevel; fun_prop
  · refine Continuous.continuousOn (f := fun a => 19 / 64 + 63 / 128 * (a / arctan 4))
      (by fun_prop) |>.congr fun a ha => ?_
    rw [socketParam, if_neg (not_lt.2 ha.2), if_neg (not_lt.2 ha.1)]
  · refine Continuous.continuousOn (f := fun a => 51 / 64 + rightLevel a / 384) ?_ |>.congr
      fun a ha => socketParam_near ha
    unfold rightLevel; fun_prop

/-- The place along the row at the straight place, against the middle. -/
theorem rowCoord_gap {t L e l : ℝ} (ht : 0 < t) (he : 0 < e) (h6 : 6 * e ≤ t) (hL : 16 * t ≤ L)
    (hl : l ∈ Icc (-3 : ℝ) 0) :
    rowCoord t L e (2 * l / 3) ≤ 19 / 16 * t + t * l / 48 ∧
      19 / 16 * t - t * l / 48 ≤ rowCoord t L e (-(2 * l / 3)) := by
  obtain ⟨l1, l2⟩ := hl
  have hm := (strictMono_rowCoord he h6 hL).monotone
  rcases le_total (-(1 / 2)) l with h | h
  · rw [rowCoord_middle (abs_le.2 ⟨by linarith, by linarith⟩),
      rowCoord_middle (abs_le.2 ⟨by linarith, by linarith⟩)]
    constructor <;> nlinarith
  · have g1 := hm (show 2 * l / 3 ≤ -(1 / 3) by linarith)
    have g2 := hm (show (1 / 3 : ℝ) ≤ -(2 * l / 3) by linarith)
    rw [rowCoord_middle (y := -(1 / 3)) (by norm_num)] at g1
    rw [rowCoord_middle (y := 1 / 3) (by norm_num)] at g2
    constructor <;> nlinarith

/-- The two places along the near halves. -/
theorem rowCoord_ends {t L e : ℝ} :
    (∀ y ≤ -(5 / 2 : ℝ), rowCoord t L e y = e * (y + 4)) ∧
      ∀ y ≤ -(5 / 2 : ℝ), (fun y => L - rowCoord t L e (-y)) y = e * (y + 4) :=
  ⟨fun _ h => rowCoord_of_le h, fun _ h => by
    dsimp only
    rw [rowCoord_of_ge (by linarith)]
    ring⟩

theorem strictMono_rowCoord_flip {t L e : ℝ} (he : 0 < e) (h6 : 6 * e ≤ t) (hL : 16 * t ≤ L) :
    StrictMono fun y => L - rowCoord t L e (-y) :=
  fun _ _ h => sub_lt_sub_left (strictMono_rowCoord he h6 hL (neg_lt_neg h)) L

/-- The pulled front, side by side. -/
theorem pulledFront_eq (t L e δ a : ℝ) :
    pulledFront t L e δ a =
      ((1 - δ) * sideFront (rowCoord t L e) e (1 / 4) a 0 + δ * (19 / 16 * t),
        (1 - δ * ((19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) /
            (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)))) *
          sideFront (fun y => L - rowCoord t L e (-y)) e (1 / 4) (-a) 0 +
        δ * ((19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) /
            (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0))) * (L - 19 / 16 * t)) := by
  rw [pulledFront, loopFront_eq]
  refine Prod.ext ?_ ?_ <;> ring

/-- The radius at the glued end. -/
theorem pushRadius_end_mem : pushRadius (1 / 4) (bandScale 0) ∈ Icc (0 : ℝ) 1 := by
  rw [bandScale_zero, pushRadius, max_eq_right (by norm_num [boxWidth])]
  norm_num [boxWidth]

/-- The pull at the far end. -/
theorem pull_bounds {t L e δ : ℝ} (he : 0 < e) (h6 : 6 * e ≤ t) (hL : 16 * t ≤ L) (hδ : 0 ≤ δ) :
    δ * ((19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) /
        (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0))) ∈ Icc 0 δ ∧
      δ * ((19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) /
        (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0))) *
        (L - 19 / 16 * t - e * pushRadius (1 / 4) (bandScale 0)) ≤ δ * (19 / 16 * t) := by
  obtain ⟨h0, h1⟩ := pushRadius_end_mem
  set f := e * pushRadius (1 / 4) (bandScale 0)
  have f0 : 0 ≤ f := mul_nonneg he.le h0
  have f1 : f ≤ e := mul_le_of_le_one_right he.le h1
  have hd : 0 < L - 19 / 16 * t - f := by linarith
  refine ⟨⟨mul_nonneg hδ (div_nonneg (by linarith) hd.le),
    mul_le_of_le_one_right hδ ((div_le_one hd).2 (by linarith))⟩, ?_⟩
  rw [mul_assoc, div_mul_cancel₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) hδ

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {e X₀ s a u : ℝ} {B : ℝ × ℝ}

/-- The faces are fronts. -/
theorem isFront_loopFront (he : 0 < e) (h6 : 6 * e ≤ P.scale) (hs : s ∈ Icc (0 : ℝ) (1 / 4))
    (hB : |B.1| ≤ 1 / 32 ∧ |B.2| ≤ 1 / 32) :
    IsFront (Icc (-π) π) {a | socketParam a ≤ 5 / 8}
      fun a => loopFront P.scale P.len e s a B := by
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have hm := strictMono_rowCoord he h6 P.scale_pos.2.2.le
  have hm' := strictMono_rowCoord_flip he h6 P.scale_pos.2.2.le
  have hneg : ∀ a ∈ Icc (-π) π, -a ∈ Icc (-π) π := fun a ha =>
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h4 := arctan_four_pos
  exact
    { fst_le := fun a ha b hb hab => by
        simp only [loopFront_eq]
        exact sideFront_monotoneOn hρ hm he hB.1 hs ha hb hab
      snd_le := fun a ha b hb hab => by
        simp only [loopFront_eq]
        exact sideFront_monotoneOn hρ' hm' he hB.2 hs (hneg b hb) (hneg a ha) (by linarith)
      fst_lt := fun a ha b hb hab hS => by
        have : 2 / 3 * arctan 4 < b := not_le.1 fun h => hS ((socketParam_le_iff hb).2 h)
        simp only [loopFront_eq]
        exact sideFront_lt hρ hm he hB.1 hs ha hb hab (by linarith)
      snd_lt := fun a ha b hb hab hS => by
        have : a ≤ 2 / 3 * arctan 4 := (socketParam_le_iff ha).1 hS
        simp only [loopFront_eq]
        exact sideFront_lt hρ' hm' he hB.2 hs (hneg b hb) (hneg a ha) (by linarith) (by linarith)
      mem_of_le := fun a ha b hb hab hS =>
        (strictMonoOn_socketParam.monotoneOn ha hb hab).trans hS }

/-- The pulled front is a front. -/
theorem isFront_pulledFront (he : 0 < e) (h6 : 6 * e ≤ P.scale) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) :
    IsFront (Icc (-π) π) {a | socketParam a ≤ 5 / 8}
      (pulledFront P.scale P.len e δ) := by
  have h := P.isFront_loopFront he h6 (s := 1 / 4) (B := (0, 0)) (by norm_num) (by norm_num)
  obtain ⟨⟨-, r1⟩, -⟩ := pull_bounds he h6 P.scale_pos.2.2.le hδ.1
  have p1 : 0 < 1 - δ := by linarith [hδ.2]
  have p2 := sub_pos.2 (lt_of_le_of_lt r1 (show δ < 1 by linarith))
  exact
    { fst_le := fun a ha b hb hab => by
        have := h.fst_le a ha b hb hab
        simp only [loopFront_eq] at this
        simp only [pulledFront_eq]
        nlinarith
      snd_le := fun a ha b hb hab => by
        have := h.snd_le a ha b hb hab
        simp only [loopFront_eq] at this
        simp only [pulledFront_eq]
        nlinarith [mul_le_mul_of_nonneg_left this p2.le]
      fst_lt := fun a ha b hb hab hS => by
        have := h.fst_lt a ha b hb hab hS
        simp only [loopFront_eq] at this
        simp only [pulledFront_eq]
        nlinarith
      snd_lt := fun a ha b hb hab hS => by
        have := h.snd_lt a ha b hb hab hS
        simp only [loopFront_eq] at this
        simp only [pulledFront_eq]
        nlinarith [mul_lt_mul_of_pos_left this p2]
      mem_of_le := h.mem_of_le }

/-- The face is behind the pulled front, strictly but at the glued ends. -/
theorem loopFront_le_pulledFront (he : 0 < e) (h6 : 6 * e ≤ P.scale) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (ha : a ∈ Icc (-π) π) :
    (loopFront P.scale P.len e (1 / 4) a B).1 ≤ (pulledFront P.scale P.len e δ a).1 ∧
      (loopFront P.scale P.len e (1 / 4) a B).2 ≤ (pulledFront P.scale P.len e δ a).2 ∧
      (a < π → (loopFront P.scale P.len e (1 / 4) a B).1 <
        (pulledFront P.scale P.len e δ a).1) ∧
      (-π < a → (loopFront P.scale P.len e (1 / 4) a B).2 <
        (pulledFront P.scale P.len e δ a).2) := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  replace hL := hL.le
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have hm := strictMono_rowCoord he h6 hL
  have hm' := strictMono_rowCoord_flip he h6 hL
  have hs : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := by norm_num
  have h0 : |(0 : ℝ)| ≤ 1 / 32 := by norm_num
  have hπ : (π : ℝ) ∈ Icc (-π) π := ⟨by linarith [pi_pos], le_rfl⟩
  have hna : -a ∈ Icc (-π) π := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have e1 : sideFront (rowCoord P.scale P.len e) e (1 / 4) π 0 = 19 / 16 * P.scale := by
    rw [sideFront_pi hρ, rowCoord_zero]
  have e2 : sideFront (fun y => P.len - rowCoord P.scale P.len e (-y)) e (1 / 4) π 0 =
      P.len - 19 / 16 * P.scale := by
    rw [sideFront_pi hρ']
    simp only [neg_zero, rowCoord_zero]
  have m1 := sideFront_monotoneOn hρ hm he h0 hs ha hπ ha.2
  have m2 := sideFront_monotoneOn hρ' hm' he h0 hs hna hπ hna.2
  simp only [e1] at m1
  simp only [e2] at m2
  have b1 := sideFront_le_zero hρ hm he (s := 1 / 4) (b := B.1) ha
  have b2 := sideFront_le_zero hρ' hm' he (s := 1 / 4) (b := B.2) hna
  obtain ⟨⟨r0, r1⟩, -⟩ := pull_bounds he h6 hL hδ.1.le
  simp only [loopFront_eq, pulledFront_eq]
  set δ' := δ * ((19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0)) /
    (P.len - 19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0))) with hδ'
  refine ⟨by nlinarith [hδ.1], by nlinarith, fun h => ?_, fun h => ?_⟩
  · have := sideFront_lt hρ hm he h0 hs ha hπ h (by linarith [pi_pos, arctan_four_pos])
    rw [e1] at this
    nlinarith [mul_pos hδ.1 (sub_pos.2 this)]
  · have := sideFront_lt hρ' hm' he h0 hs hna hπ (by linarith)
      (by linarith [pi_pos, arctan_four_pos])
    rw [e2] at this
    have hf : e * pushRadius (1 / 4) (bandScale 0) < 19 / 16 * P.scale := by
      have h1 := pushRadius_end_mem.2
      nlinarith
    have hpos : 0 < δ' := mul_pos hδ.1 (div_pos (by linarith) (by linarith))
    nlinarith [mul_pos hpos (sub_pos.2 this)]

/-- Everywhere the front of the corner is half its place out. -/
theorem half_le_cornerPlaces {X : ℝ} (hX : 0 ≤ X) (hXt : X ≤ P.scale)
    (hs : s ∈ Icc (-13 / 64 : ℝ) (51 / 64)) :
    X / 2 ≤ (P.cornerPlaces s X).1 ∧ X / 2 ≤ (P.cornerPlaces s X).2 := by
  have ht := P.scale_pos.1
  set τ := 4 * s - 2 with hτ
  have hc := cos_cornerAngle_nonneg τ
  have hsn := sin_cornerAngle_nonneg τ
  have hhalf : √2 / 2 ≥ (1 / 2 : ℝ) := by
    linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 2 by norm_num)]
  have hmid : cornerAngle (1 / 2) = π / 4 := by
    rw [cornerAngle, show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Port.smoothTransition_half]
    ring
  have hmono : Monotone cornerAngle := fun x y h =>
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) (by positivity)
  constructor
  · simp only [cornerPlaces, ← hτ]
    have f0 := mul_nonneg ht.le (cornerFoot_nonneg τ)
    rcases le_total τ (1 / 2) with h | h
    · have : cos (π / 4) ≤ cos (cornerAngle τ) := Real.cos_le_cos_of_nonneg_of_le_pi
        (cornerAngle_mem τ).1 (by linarith [pi_pos]) (hmid ▸ hmono h)
      rw [Real.cos_pi_div_four] at this
      nlinarith
    · rw [cornerFoot_of_le (by linarith)]
      nlinarith
  · simp only [cornerPlaces, ← hτ]
    split_ifs with h4
    · have f0 := mul_nonneg ht.le (cornerFoot_nonneg (1 - τ))
      rcases le_total (1 / 2) τ with h | h
      · have : sin (π / 4) ≤ sin (cornerAngle τ) := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [pi_pos]) (cornerAngle_mem τ).2 (hmid ▸ hmono h)
        rw [Real.sin_pi_div_four] at this
        nlinarith
      · rw [cornerFoot_of_le (show 1 / 4 ≤ 1 - τ by linarith)]
        nlinarith
    · have := (P.stripPos_mem_corner ⟨hs.1, (not_le.1 h4).le⟩).2
      nlinarith

/-- **The pulled front is behind the corner.** -/
theorem pulledFront_le_cornerPlaces (he : 0 < e) (h16 : 16 * e ≤ X₀) (hX : X₀ ≤ P.scale)
    (ha : a ∈ Icc (-π) π) :
    let δ := X₀ / (8 * P.len)
    (pulledFront P.scale P.len e δ a).1 ≤ (P.cornerPlaces (socketParam a) X₀).1 ∧
      (pulledFront P.scale P.len e δ a).2 ≤ (P.cornerPlaces (socketParam a) X₀).2 ∧
      (a ≤ arctan 4 → (pulledFront P.scale P.len e δ a).1 <
        (P.cornerPlaces (socketParam a) X₀).1) ∧
      (-arctan 4 ≤ a → (pulledFront P.scale P.len e δ a).2 <
        (P.cornerPlaces (socketParam a) X₀).2) := by
  intro δ
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  replace hL := hL.le
  have h6 : 6 * e ≤ P.scale := by linarith
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have hm := strictMono_rowCoord he h6 hL
  have hm' := strictMono_rowCoord_flip he h6 hL
  have hs : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := by norm_num
  have hX0 : 0 < X₀ := by linarith
  have hδ0 : 0 ≤ δ := div_nonneg hX0.le (by linarith)
  have hδL : δ * P.len = X₀ / 8 := by
    have : P.len ≠ 0 := by linarith
    simp only [δ]
    field_simp
  have hδ1 : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hδm : δ * (19 / 16 * P.scale) ≤ X₀ / 16 := by nlinarith
  obtain ⟨⟨r0, r1⟩, r2⟩ := pull_bounds he h6 hL hδ0
  have hp := socketParam_mem ha
  obtain ⟨c1, c2⟩ := P.half_le_cornerPlaces hX0.le hX hp
  have hna : -a ∈ Icc (-π) π := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hlo : e * pushRadius (1 / 4) (bandScale 0) ≤
      sideFront (fun y => P.len - rowCoord P.scale P.len e (-y)) e (1 / 4) (-a) 0 := by
    have := sideFront_monotoneOn hρ' hm' he (b := 0) (by norm_num) hs
      ⟨le_rfl, by linarith [pi_pos]⟩ hna hna.1
    simp only [sideFront_neg_pi, zero_pow two_ne_zero, sub_zero] at this
    rwa [Real.sqrt_sq pushRadius_end_mem.1] at this
  rw [pulledFront_eq]
  dsimp only
  set δ' := δ * ((19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0)) /
    (P.len - 19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0))) with hδ'
  set F := sideFront (rowCoord P.scale P.len e) e (1 / 4) a 0 with hF
  set G := sideFront (fun y => P.len - rowCoord P.scale P.len e (-y)) e (1 / 4) (-a) 0 with hG
  have hFn : 0 ≤ F := sideFront_nonneg hρ hm he (by norm_num) hs ha
  have near : a ≤ arctan 4 →
      (1 - δ) * F + δ * (19 / 16 * P.scale) < (P.cornerPlaces (socketParam a) X₀).1 := fun h => by
    have := sideFront_le_scale (ρ := rowCoord P.scale P.len e) he.le hs ⟨ha.1, h⟩
    rw [← hF] at this
    nlinarith
  have far : -arctan 4 ≤ a →
      (1 - δ') * G + δ' * (P.len - 19 / 16 * P.scale) <
        (P.cornerPlaces (socketParam a) X₀).2 := fun h => by
    have := sideFront_le_scale (ρ := fun y => P.len - rowCoord P.scale P.len e (-y)) he.le hs
      (a := -a) ⟨hna.1, by linarith⟩
    rw [← hG] at this
    nlinarith [mul_le_mul_of_nonneg_left hlo r0]
  refine ⟨?_, ?_, near, far⟩
  · rcases le_total a (arctan 4) with h | h
    · exact (near h).le
    obtain ⟨l1, l2⟩ := rightLevel_mem ⟨h, ha.2⟩
    have hF' : F ≤ 19 / 16 * P.scale + P.scale * rightLevel a / 48 :=
      (sideFront_le_straight hρ hm.monotone ⟨h, ha.2⟩).trans
        (rowCoord_gap ht he h6 hL ⟨l1, l2⟩).1
    rw [socketParam_near ⟨h, ha.2⟩, cornerPlaces, cornerAngle_of_ge (by linarith),
      Real.cos_pi_div_two, cornerFoot_of_le (by linarith)]
    dsimp only
    nlinarith [mul_le_mul_of_nonneg_left hF' (sub_nonneg.2 (hδ1.trans one_half_lt_one.le)),
      mul_nonneg (sub_nonneg.2 hδ1) (mul_nonneg ht.le (neg_nonneg.2 l2))]
  · rcases le_total (-arctan 4) a with h | h
    · exact (far h).le
    have hl : rightLevel (-a) = -leftLevel a := by
      rw [rightLevel, leftLevel, sub_neg_eq_add, neg_div]
    obtain ⟨l1, l2⟩ := leftLevel_mem ⟨ha.1, h⟩
    have hg := (rowCoord_gap ht he h6 hL (l := -leftLevel a) ⟨by linarith, by linarith⟩).2
    have hG' : G ≤ P.len - 19 / 16 * P.scale - P.scale * leftLevel a / 48 := by
      refine (sideFront_le_straight hρ' hm'.monotone (a := -a)
        ⟨by linarith, by linarith [ha.1]⟩).trans ?_
      rw [hl]
      linarith
    rw [socketParam_far ⟨ha.1, h⟩, P.cornerPlaces_row X₀ (by linarith),
      stripPos_of_le _ _ (by linarith)]
    dsimp only
    nlinarith [mul_le_mul_of_nonneg_left hG'
        (sub_nonneg.2 (r1.trans (hδ1.trans one_half_lt_one.le))),
      mul_nonneg (sub_nonneg.2 (r1.trans hδ1)) (mul_nonneg ht.le l1)]

theorem stretch_push (hu : u ≤ 0) :
    P.stretch e X₀ u a B = loopFront P.scale P.len e ((u + 1) / 4) a B := if_pos hu

theorem stretch_pull (hu : u ∈ Icc (0 : ℝ) 1) :
    P.stretch e X₀ u a B = (1 - u) • loopFront P.scale P.len e (1 / 4) a B +
      u • pulledFront P.scale P.len e (X₀ / (8 * P.len)) a := by
  rcases hu.1.eq_or_lt with rfl | h
  · simp [stretch]
  · rw [stretch, if_neg (not_le.2 h), if_pos hu.2]

theorem stretch_open (hu : 1 ≤ u) :
    P.stretch e X₀ u a B = (2 - u) • pulledFront P.scale P.len e (X₀ / (8 * P.len)) a +
      (u - 1) • P.cornerPlaces (socketParam a) X₀ := by
  rcases hu.eq_or_lt with rfl | h
  · norm_num [stretch]
  · rw [stretch, if_neg (by linarith), if_neg (not_le.2 h)]

theorem stretch_two : P.stretch e X₀ 2 a B = P.cornerPlaces (socketParam a) X₀ := by
  rw [P.stretch_open one_le_two]
  norm_num

/-- **The fronts rise from the face to the corner.** -/
theorem exists_isRising_stretch : ∃ c > (0 : ℝ), c ≤ P.scale ∧
    ∀ X₀ ∈ Ioc (0 : ℝ) c, ∀ e, 0 < e → 16 * e ≤ X₀ →
      ∀ B : ℝ × ℝ, |B.1| ≤ 1 / 32 → |B.2| ≤ 1 / 32 →
        IsRising (Icc (-1) 2) (Icc (-π) π) {a | socketParam a ≤ 5 / 8}
            (fun u a => P.stretch e X₀ u a B) ∧
          ∀ u ∈ Icc (-1 : ℝ) 2, ∀ a ∈ Icc (-π) π,
            0 ≤ (P.stretch e X₀ u a B).1 ∧ 0 ≤ (P.stretch e X₀ u a B).2 := by
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  replace hL := hL.le
  obtain ⟨κ, hκ, hC⟩ := P.exists_isRising_cornerPlaces
  refine ⟨min κ P.scale, lt_min hκ ht, min_le_right _ _, fun X₀ hX e he h16 B hB1 hB2 => ?_⟩
  obtain ⟨hX0, hXc⟩ := hX
  obtain ⟨hXκ, hXt⟩ := le_min_iff.1 hXc
  have h6 : 6 * e ≤ P.scale := by linarith
  set δ := X₀ / (8 * P.len) with hδdef
  have hδ : δ ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hX0 (by linarith), by rw [hδdef, div_le_iff₀ (by linarith)]; linarith⟩
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have hm := strictMono_rowCoord he h6 hL
  have hm' := strictMono_rowCoord_flip he h6 hL
  have hpush : ∀ u ∈ Icc (-1 : ℝ) 0, (u + 1) / 4 ∈ Icc (0 : ℝ) (1 / 4) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hneg : ∀ a ∈ Icc (-π) π, -a ∈ Icc (-π) π := fun a ha =>
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hfront : ∀ u ∈ Icc (-1 : ℝ) 2,
      IsFront (Icc (-π) π) {a | socketParam a ≤ 5 / 8} fun a => P.stretch e X₀ u a B := by
    intro u hu
    rcases le_or_gt u 0 with h | h
    · simp only [P.stretch_push h]
      exact P.isFront_loopFront he h6 (hpush u ⟨hu.1, h⟩) ⟨hB1, hB2⟩
    rcases le_or_gt u 1 with h' | h'
    · simp only [P.stretch_pull ⟨h.le, h'⟩]
      exact (P.isFront_loopFront he h6 (by norm_num) ⟨hB1, hB2⟩).mix
        (P.isFront_pulledFront he h6 (Ioc_subset_Icc_self hδ)) (by linarith) h.le (by linarith)
    · simp only [P.stretch_open h'.le]
      refine (P.isFront_pulledFront he h6 (Ioc_subset_Icc_self hδ)).mix ?_ (by linarith [hu.2])
        (by linarith) (by linarith)
      have hc := hC.isFront X₀ ⟨by linarith, hXκ⟩
      exact
        { fst_le := fun a ha b hb hab => hc.fst_le _ (socketParam_mem ha) _ (socketParam_mem hb)
            (strictMonoOn_socketParam.monotoneOn ha hb hab)
          snd_le := fun a ha b hb hab => hc.snd_le _ (socketParam_mem ha) _ (socketParam_mem hb)
            (strictMonoOn_socketParam.monotoneOn ha hb hab)
          fst_lt := fun a ha b hb hab => hc.fst_lt _ (socketParam_mem ha) _ (socketParam_mem hb)
            (strictMonoOn_socketParam ha hb hab)
          snd_lt := fun a ha b hb hab => hc.snd_lt _ (socketParam_mem ha) _ (socketParam_mem hb)
            (strictMonoOn_socketParam ha hb hab)
          mem_of_le := fun a ha b hb hab hS =>
            (strictMonoOn_socketParam.monotoneOn ha hb hab).trans hS }
  have hfst : ∀ a ∈ Icc (-π) π, MonotoneOn (fun u => (P.stretch e X₀ u a B).1) (Icc (-1) 2) ∧
      (a ≤ 2 / 3 * arctan 4 →
        StrictMonoOn (fun u => (P.stretch e X₀ u a B).1) (Icc (-1) 2)) := by
    intro a ha
    obtain ⟨x1, -, x3, -⟩ := P.loopFront_le_pulledFront he h6 hδ (B := B) ha
    obtain ⟨y1, -, y3, -⟩ := P.pulledFront_le_cornerPlaces he h16 hXt ha
    refine ⟨monotoneOn_three (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)
      (fun u hu v hv huv => ?_), fun hS => strictMonoOn_three (fun u hu v hv huv => ?_)
      (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)⟩
    · simp only [P.stretch_push hu.2, P.stretch_push hv.2, loopFront_eq]
      exact sideFront_push_le hρ he (hpush u hu).1 (by linarith) ha
    · simp only [P.stretch_pull hu, P.stretch_pull hv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 x1)]
    · simp only [P.stretch_open hu.1, P.stretch_open hv.1, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 y1)]
    · simp only [P.stretch_push hu.2, P.stretch_push hv.2, loopFront_eq]
      exact sideFront_push_lt he hB1 (hpush u hu).1 (by linarith)
        ⟨ha.1, by linarith [arctan_four_pos]⟩
    · simp only [P.stretch_pull hu, P.stretch_pull hv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_pos (sub_pos.2 huv) (sub_pos.2 (x3 (by linarith [pi_sub_arctan_four_pos,
        arctan_four_pos])))]
    · simp only [P.stretch_open hu.1, P.stretch_open hv.1, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_pos (sub_pos.2 huv) (sub_pos.2 (y3 (by linarith [arctan_four_pos])))]
  have hsnd : ∀ a ∈ Icc (-π) π, MonotoneOn (fun u => (P.stretch e X₀ u a B).2) (Icc (-1) 2) ∧
      (2 / 3 * arctan 4 < a →
        StrictMonoOn (fun u => (P.stretch e X₀ u a B).2) (Icc (-1) 2)) := by
    intro a ha
    obtain ⟨-, x2, -, x4⟩ := P.loopFront_le_pulledFront he h6 hδ (B := B) ha
    obtain ⟨-, y2, -, y4⟩ := P.pulledFront_le_cornerPlaces he h16 hXt ha
    refine ⟨monotoneOn_three (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)
      (fun u hu v hv huv => ?_), fun hS => strictMonoOn_three (fun u hu v hv huv => ?_)
      (fun u hu v hv huv => ?_) (fun u hu v hv huv => ?_)⟩
    · simp only [P.stretch_push hu.2, P.stretch_push hv.2, loopFront_eq]
      exact sideFront_push_le hρ' he (hpush u hu).1 (by linarith) (hneg a ha)
    · simp only [P.stretch_pull hu, P.stretch_pull hv, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 x2)]
    · simp only [P.stretch_open hu.1, P.stretch_open hv.1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 y2)]
    · simp only [P.stretch_push hu.2, P.stretch_push hv.2, loopFront_eq]
      exact sideFront_push_lt he hB2 (hpush u hu).1 (by linarith)
        ⟨(hneg a ha).1, by linarith [arctan_four_pos]⟩
    · simp only [P.stretch_pull hu, P.stretch_pull hv, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_pos (sub_pos.2 huv) (sub_pos.2 (x4 (by linarith [pi_pos, arctan_four_pos])))]
    · simp only [P.stretch_open hu.1, P.stretch_open hv.1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_pos (sub_pos.2 huv) (sub_pos.2 (y4 (by linarith [arctan_four_pos])))]
  refine ⟨⟨hfront, fun u hu v hv huv a ha => (hfst a ha).1 hu hv huv,
    fun u hu v hv huv a ha => (hsnd a ha).1 hu hv huv,
    fun u hu v hv huv a ha hS => (hfst a ha).2 ((socketParam_le_iff ha).1 hS) hu hv huv,
    fun u hu v hv huv a ha hS =>
      (hsnd a ha).2 (not_le.1 fun h => hS ((socketParam_le_iff ha).2 h)) hu hv huv⟩,
    fun u hu a ha => ?_⟩
  have h1 := (hfst a ha).1 ⟨le_rfl, by norm_num⟩ hu hu.1
  have h2 := (hsnd a ha).1 ⟨le_rfl, by norm_num⟩ hu hu.1
  simp only [P.stretch_push (show (-1 : ℝ) ≤ 0 by norm_num), loopFront_eq] at h1 h2
  exact ⟨(sideFront_nonneg hρ hm he hB1 (by norm_num) ha).trans h1,
    (sideFront_nonneg hρ' hm' he hB2 (by norm_num) (hneg a ha)).trans h2⟩

/-- The fronts are continuous. -/
theorem continuousOn_stretch :
    ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => P.stretch e X₀ q.1 q.2.1 q.2.2)
      (Icc (-1) 2 ×ˢ Icc (-π) π ×ˢ univ) := by
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  have hc : Continuous (rowCoord P.scale P.len e) := continuous_rowCoord
  have hc' : Continuous fun y => P.len - rowCoord P.scale P.len e (-y) := by fun_prop
  have hF : ∀ {g : ℝ × ℝ × ℝ × ℝ → ℝ}, Continuous g →
      ∀ {b : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ}, Continuous b →
      ContinuousOn (fun q => loopFront P.scale P.len e (g q) q.2.1 (b q))
        (univ ×ˢ Icc (-π) π ×ˢ univ) := by
    intro g hg b hb
    simp only [loopFront_eq]
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuousOn_sideFront hρ hc).comp
        (f := fun q => (g q, q.2.1, (b q).1)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩
    · exact (continuousOn_sideFront hρ' hc').comp
        (f := fun q => (g q, -q.2.1, (b q).2)) (by fun_prop)
        fun q hq => ⟨mem_univ _, ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩, mem_univ _⟩
  have hP : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ =>
      pulledFront P.scale P.len e (X₀ / (8 * P.len)) q.2.1) (univ ×ˢ Icc (-π) π ×ˢ univ) := by
    have h := hF (g := fun _ => 1 / 4) continuous_const (b := fun _ => (0, 0)) continuous_const
    unfold pulledFront
    exact (h.fst.add (continuousOn_const.mul (continuousOn_const.sub h.fst))).prodMk
      (h.snd.add (continuousOn_const.mul (continuousOn_const.sub h.snd)))
  have hS : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => P.cornerPlaces (socketParam q.2.1) X₀)
      (univ ×ˢ Icc (-π) π ×ˢ univ) :=
    P.continuous_cornerPlaces.comp_continuousOn ((continuousOn_socketParam.comp
      (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2.1) (by fun_prop) fun q hq => hq.2.1).prodMk
        continuousOn_const)
  have hcl : ∀ x y : ℝ, IsClosed (Icc x y ×ˢ Icc (-π) π ×ˢ (univ : Set (ℝ × ℝ))) := fun x y =>
    isClosed_Icc.prod (isClosed_Icc.prod isClosed_univ)
  have hsub : ∀ x y : ℝ, Icc x y ×ˢ Icc (-π) π ×ˢ (univ : Set (ℝ × ℝ)) ⊆
      univ ×ˢ Icc (-π) π ×ˢ univ := fun x y => prod_mono (subset_univ _) le_rfl
  rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num),
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num),
    union_prod, union_prod]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed
    ?_ ?_ (hcl _ _) (hcl _ _))
    (hcl _ _) ((hcl _ _).union (hcl _ _))
  · exact ((hF (g := fun q => (q.1 + 1) / 4) (by fun_prop) (b := fun q => q.2.2)
      (by fun_prop)).mono (hsub _ _)).congr fun q hq => P.stretch_push hq.1.2
  · exact (((continuousOn_const.sub continuous_fst.continuousOn).smul
      (hF (g := fun _ => 1 / 4) continuous_const (b := fun q => q.2.2) (by fun_prop))).add
        (continuous_fst.continuousOn.smul hP) |>.mono (hsub _ _)).congr
      fun q hq => P.stretch_pull hq.1
  · exact (((continuousOn_const.sub continuous_fst.continuousOn).smul hP).add
      ((continuous_fst.continuousOn.sub continuousOn_const).smul hS) |>.mono (hsub _ _)).congr
      fun q hq => P.stretch_open hq.1.1

/-- **The ends stay on the glued places and correspond.** -/
theorem stretch_ends {n : ℝ} (hn : n * n = 1) (he : 0 < e) (h6 : 6 * e ≤ P.scale)
    (u : ℝ) (B : ℝ × ℝ) :
    (P.stretch e X₀ u π B).1 = P.middle ∧ (P.stretch e X₀ u (-π) B).2 = P.len - P.middle ∧
      (P.stretch e X₀ u (-π) (n * B.2, -(n * B.1))).1 = (P.stretch e X₀ u π B).2 := by
  obtain ⟨hρ, hρ'⟩ := rowCoord_ends (t := P.scale) (L := P.len) (e := e)
  obtain ⟨ht, -, hL⟩ := P.scale_pos
  replace hL := hL.le
  have hsq : (n * B.2) ^ 2 = B.2 ^ 2 := by linear_combination B.2 ^ 2 * hn
  have hf : ∀ b : ℝ, ∀ s, sideFront (rowCoord P.scale P.len e) e s (-π) b =
      sideFront (fun y => P.len - rowCoord P.scale P.len e (-y)) e s (-π) b := fun b s => by
    rw [sideFront_neg_pi, sideFront_neg_pi]
  have hz : √((pushRadius (1 / 4) (bandScale 0)) ^ 2 - 0 ^ 2) =
      pushRadius (1 / 4) (bandScale 0) := by
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq pushRadius_end_mem.1]
  have hd : P.len - 19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0) ≠ 0 := by
    have h1 := pushRadius_end_mem.2
    exact ne_of_gt (by nlinarith)
  have hc : (P.cornerPlaces (51 / 64) X₀).1 = P.middle ∧
      (P.cornerPlaces (-13 / 64) X₀).2 = P.len - P.middle ∧
      (P.cornerPlaces (-13 / 64) X₀).1 = (P.cornerPlaces (51 / 64) X₀).2 := by
    rw [P.cornerPlaces_row X₀ (show (-13 / 64 : ℝ) ≤ 1 / 4 by norm_num), cornerPlaces,
      if_pos (show (1 / 4 : ℝ) ≤ 51 / 64 by norm_num), cornerAngle_of_ge (by norm_num),
      cornerFoot_of_le (by norm_num), cornerFoot_of_nonpos (by norm_num),
      stripPos_of_le _ _ (by norm_num), middle, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact ⟨by ring, by ring, by ring⟩
  simp only [stretch, middle] at hc ⊢
  split_ifs
  · simp only [loopFront_eq, neg_neg, sideFront_pi hρ, sideFront_pi hρ', neg_zero, rowCoord_zero,
      hf, sideFront_neg_pi, hsq, and_self]
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      socketParam_pi, socketParam_neg_pi, hc, loopFront_eq, pulledFront_eq, neg_neg,
      sideFront_pi hρ, sideFront_pi hρ', neg_zero, rowCoord_zero, sideFront_neg_pi, hsq, hz]
    refine ⟨by ring, by ring, ?_⟩
  · linear_combination (-(u * (X₀ / (8 * P.len)))) *
      div_mul_cancel₀ (19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0)) hd
  · linear_combination (-((2 - u) * (X₀ / (8 * P.len)))) *
      div_mul_cancel₀ (19 / 16 * P.scale - e * pushRadius (1 / 4) (bandScale 0)) hd

end PlumbedDiscs.CornerPlan

end DiscEmbedding
