/-
The height of the core in the drawing with a valley.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyCore

/-!
# The core off the middle in the drawing with a valley

Off the middle the core is turned only about the poles, as for the other drawing, and its height
is the rise of the valley, bent into the verticals below the poles.  Towards each pole the height
grows, from the middle as from below.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.valleyRise`: the height of the core in the slab.

## Main results

* `DefectTQFT.FRS.Horseshoe.valleyPull_of_place`: the pull near the core.
* `DefectTQFT.FRS.Horseshoe.valleyPull_lowerSide`, `DefectTQFT.FRS.Horseshoe.valleyPull_upperSide`:
  the core.
* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_valleyRise_lower`: its rates.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The height of the core in the slab at the distance `w` from the nearer pole, negative beyond
it, and at the angle `u`. -/
def valleyRise (ε w u : ℝ) : ℝ :=
  (1 - lowerWeight (w / ε)) * valleyShift ε u + w * lowerWeight (w / ε)

variable {ε : ℝ}

theorem valleyRise_of_ge (hε : 0 < ε) {w : ℝ} (hw : -(ε / 16) ≤ w) (u : ℝ) :
    valleyRise ε w u = valleyShift ε u := by
  rw [valleyRise, lowerWeight_div_of_ge hε hw]
  ring

/-- Well below a pole the height is that of the vertical, and the depth is that of the centres. -/
theorem valleyRise_of_le (hε : 0 < ε) {w : ℝ} (hw : w ≤ -(ε / 4)) (u : ℝ) :
    valleyRise ε w u = w ∧ w + ε * cubeDepth (w / ε) = 0 := by
  have h1 : w / ε ≤ -(1 / 8) := by rw [div_le_iff₀ hε]; linarith
  refine ⟨?_, ?_⟩
  · rw [valleyRise, (cubeWeights_of_low h1).2]
    ring
  · rw [cubeDepth_of_le h1, mul_neg, mul_div_cancel₀ _ hε.ne', add_neg_cancel]

/-- **The pull near the core**, from the place before the shear. -/
theorem valleyPull_of_place (hε : 0 < ε) {q : ℝ × ℝ × ℝ} {h x z w u : ℝ}
    (e : polesUndo ε (spiralsUndo (tubeUndo q)) = (h, x, z))
    (hh : h ∈ Icc (-(7 / 20)) (7 / 10)) (hx : x ∈ Icc (-(1 / 20)) (π + 1 / 20))
    (hmid : ε / 20 ≤ |x - π / 2|) (hz : |z| ≤ 4 * ε) (hu : sliceAngle (h, x, 0) = u)
    (hw : (h = w ∧ (|x| ≤ 1 / 4 ∨ |x - π| ≤ 1 / 4)) ∨ (-(ε / 16) ≤ h ∧ -(ε / 16) ≤ w)) :
    valleyPull ε q = columnUndo ε
      (h + ε * cubeDepth ((z + valleyRise ε w u) / ε), x, z + valleyRise ε w u) := by
  have hc : shearCutoff ε (h, x, z) = 1 :=
    shearCutoff_eq_one hε (abs_le.2 ⟨by linarith [hh.1], hh.2⟩) hx hz
  have hturn : discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) (h, x, z) = (h, x, z) :=
    discTurn_middle_of_far (by positivity) _ (by
      show 4 * (ε / 80) ≤ |x - π / 2|
      linarith)
  have hz' : z + valleyWeight ε (h, x, z) + h * lowerWeight (h / ε) * bendCutoff x =
      z + valleyRise ε w u := by
    rcases hw with ⟨rfl, hx'⟩ | ⟨h0, w0⟩
    · rw [valleyWeight, hc, show sliceAngle (h, x, z) = u from hu, bendCutoff_of_near hx',
        valleyRise]
      ring
    · rw [valleyWeight, hc, show sliceAngle (h, x, z) = u from hu, valleyRise,
        lowerWeight_div_of_ge hε h0, lowerWeight_div_of_ge hε w0]
      ring
  simp only [valleyPull, Function.comp_apply, e, hturn, valleyShear, bendUndo, hz']

/-- **The core on the side of the lower pole.** -/
theorem valleyPull_lowerSide (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Icc (-(7 / 20)) (π / 2 - ε / 20)) :
    valleyPull ε (u, 0, 0) = columnUndo ε (poleDepth u + ε * cubeDepth (valleyRise ε u u / ε),
      π - polePlace u, valleyRise ε u u) := by
  have hπ := pi_gt_three
  have hu' : u ∈ Icc (-(7 / 20)) (π - 3 / 5) := ⟨hu.1, by linarith [hu.2]⟩
  obtain ⟨hd, hp⟩ := polePlace_mem hu'
  have hpl : polePlace u ≤ max u 0 := by
    rcases le_total u 0 with h | h
    · rw [max_eq_right h, (pole_cases.1 (abs_le.2 ⟨hu.1, by linarith⟩)).1]
    · rw [max_eq_left h]
      exact mul_le_of_le_one_right h (cos_le_one _)
  have hmax : max u 0 ≤ π / 2 - ε / 20 := max_le hu.2 (by linarith)
  rw [valleyPull_of_place hε (w := u) ((polesUndo_core hε hε1).1 hu')
    ⟨(le_min hu.1 (by norm_num)).trans hd.1, hd.2.trans (by norm_num)⟩
    ⟨by linarith [hp.2], by linarith [hp.1]⟩
    (le_abs.2 (Or.inl (by linarith))) (by rw [abs_zero]; positivity)
    (sliceAngle_core (corePlace_lower hu')) ?_, zero_add]
  rcases le_total u 0 with h | h
  · have ha : |u| ≤ 7 / 20 := abs_le.2 ⟨hu.1, by linarith⟩
    exact Or.inl ⟨(pole_cases.1 ha).2, Or.inr (by rw [(pole_cases.1 ha).1]; norm_num)⟩
  · have := hd.1
    rw [min_eq_right h] at this
    exact Or.inr ⟨by linarith, by linarith⟩

/-- **The core on the side of the upper pole.** -/
theorem valleyPull_upperSide (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Icc (π / 2 + ε / 20) (π + 7 / 20)) :
    valleyPull ε (u, 0, 0) = columnUndo ε
      (poleDepth (π - u) + ε * cubeDepth (valleyRise ε (π - u) u / ε), polePlace (π - u),
        valleyRise ε (π - u) u) := by
  have hπ := pi_gt_three
  have hu' : π - u ∈ Icc (-(7 / 20)) (π - 3 / 5) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hd, hp⟩ := polePlace_mem hu'
  have hpl : polePlace (π - u) ≤ π / 2 - ε / 20 := by
    rcases le_total (π - u) 0 with h | h
    · rw [(pole_cases.1 (abs_le.2 ⟨hu'.1, by linarith⟩)).1]
      linarith
    · exact (mul_le_of_le_one_right h (cos_le_one _)).trans (by linarith [hu.1])
  rw [valleyPull_of_place hε (w := π - u)
    ((polesUndo_core hε hε1).2 ⟨by linarith [hu.1], hu.2⟩)
    ⟨(le_min hu'.1 (by norm_num)).trans hd.1, hd.2.trans (by norm_num)⟩
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
    (le_abs.2 (Or.inr (by linarith))) (by rw [abs_zero]; positivity)
    (sliceAngle_core (corePlace_upper ⟨by linarith [hu.1], hu.2⟩)) ?_, zero_add]
  rcases le_total (π - u) 0 with h | h
  · have ha : |π - u| ≤ 7 / 20 := abs_le.2 ⟨hu'.1, by linarith⟩
    exact Or.inl ⟨(pole_cases.1 ha).2, Or.inl (by rw [(pole_cases.1 ha).1]; norm_num)⟩
  · have := hd.1
    rw [min_eq_right h] at this
    exact Or.inr ⟨by linarith, by linarith⟩

/-- The rise is the same at the two sides of the middle. -/
theorem valleyShift_pi_sub (ε u : ℝ) : valleyShift ε (π - u) = valleyShift ε u := by
  simp only [valleyShift, cos_pi_sub, flatAbs_neg]

theorem valleyShift_neg (ε u : ℝ) : valleyShift ε (-u) = valleyShift ε u := by
  simp only [valleyShift, cos_neg]

/-- **The height of the core grows towards the pole** from below and falls from it to the
middle, and it is still only at the pole and within `ε / 960` of the middle. -/
theorem exists_hasDerivAt_valleyRise_lower (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Icc (-(7 / 20)) (π / 2)) :
    ∃ d, HasDerivAt (fun y => valleyRise ε y y) d u ∧ (u < 0 → 0 < d) ∧
      (0 ≤ u → d ≤ 0) ∧ (0 < u → ε / 960 < cos u → d < 0) := by
  have hπ := pi_gt_three
  obtain ⟨l', hl', hl, hl0⟩ := exists_hasDerivAt_lowerWeight hε u
  set l := lowerWeight (u / ε) with hl1
  have h0 : 0 ≤ l := smoothTransition.nonneg _
  have h1 : l ≤ 1 := smoothTransition.le_one _
  have hS := valleyShift_ge hε u
  -- the rate of the rise, from that of the rise read from the middle
  have key : ∀ D ∈ Icc (0 : ℝ) (π / 2), ∃ c, HasDerivAt (valleyShift ε) c (π / 2 + D) ∧ 0 ≤ c ∧
      (ε / 960 < sin D → D < π / 2 → 0 < c) := by
    intro D hD
    obtain ⟨c, hc, c0, c1, -⟩ := exists_hasDerivAt_valleyShift hε hε1 hD
    refine ⟨c, ?_, c0, c1⟩
    have h := hc.comp_of_eq (π / 2 + D) ((hasDerivAt_id' (π / 2 + D)).sub_const (π / 2))
      (add_sub_cancel_left _ _).symm
    rw [mul_one] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [Function.comp_apply])
  obtain ⟨p, hp, hp0, hp1, hp2⟩ : ∃ p, HasDerivAt (valleyShift ε) p u ∧ (u < 0 → 0 < p) ∧
      (0 ≤ u → p ≤ 0) ∧ (0 < u → ε / 960 < cos u → p < 0) := by
    rcases le_or_gt 0 u with h | h
    · obtain ⟨c, hc, c0, c1⟩ := key (π / 2 - u) ⟨by linarith [hu.2], by linarith⟩
      refine ⟨-c, ?_, fun hn => absurd hn (not_lt.2 h), fun _ => neg_nonpos.2 c0, fun h' hcu => ?_⟩
      · have := hc.comp_of_eq u ((hasDerivAt_id' u).const_sub π) (by ring)
        rw [mul_neg, mul_one] at this
        exact this.congr_of_eventuallyEq
          (Eventually.of_forall fun y => (valleyShift_pi_sub ε y).symm)
      · exact neg_lt_zero.2 (c1 (by rwa [sin_pi_div_two_sub]) (by linarith))
    · obtain ⟨c, hc, c0, c1⟩ := key (π / 2 + u) ⟨by linarith [hu.1], by linarith⟩
      refine ⟨c, ?_, fun _ => c1 ?_ (by linarith), fun hn => absurd hn (not_le.2 h),
        fun hn => absurd hn (not_lt.2 h.le)⟩
      · have := hc.comp_of_eq u ((hasDerivAt_id' u).const_add π) (by ring)
        rw [mul_one] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        rw [Function.comp_apply, ← valleyShift_neg ε y, ← valleyShift_pi_sub ε (-y),
          sub_neg_eq_add]
      · rw [add_comm, sin_add_pi_div_two]
        nlinarith [one_sub_sq_div_two_le_cos (x := u), hu.1]
  refine ⟨-l' * (valleyShift ε u - u) + (1 - l) * p + l,
    (((hl.const_sub 1).mul hp).add ((hasDerivAt_id u).mul hl)).congr_deriv (by simp [hl1]; ring),
    fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · have e : 0 ≤ -l' * (valleyShift ε u - u) := mul_nonneg (neg_nonneg.2 hl') (by linarith)
    rcases eq_or_lt_of_le h1 with h2 | h2
    · rw [h2]
      linarith
    · nlinarith [mul_pos (sub_pos.2 h2) (hp0 h)]
  all_goals
    have e : l' = 0 := by
      by_contra hne
      linarith [hl0 hne]
    rw [e, hl1, lowerWeight_div_of_ge hε (by linarith)]
  · linarith [hp1 h]
  · linarith [hp2 h h']

end DefectTQFT.FRS.Horseshoe

end
