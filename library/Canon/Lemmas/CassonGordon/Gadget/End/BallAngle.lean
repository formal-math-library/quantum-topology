/-
Angle functions on the sphere without three points.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Basic

/-!
# Angle functions on the sphere without three points

For exponents of sum zero there is a map of the sphere without the three centres to the circle
which in each disc is exactly the power of the direction of the coordinate.  It is read in the
plane without `0` and `1`, where two bent coordinates have directions exact on the three discs.

## Main results

* `CassonGordon.exists_ballAngle`.
-/

open Set Function Filter Topology Knot.PretzelCover
open scoped Real

noncomputable section

namespace CassonGordon

namespace BallAngle

/-- A number moved into the interval from zero to one. -/
def clampUnit (r : ℝ) : ℝ := max 0 (min 1 r)

/-- The coordinate bent to one near `1`. -/
def bendZero (x : ℂ) : ℂ :=
  (clampUnit (4 * ‖x - 1‖ - 1) : ℂ) * x + ((1 - clampUnit (4 * ‖x - 1‖ - 1) : ℝ) : ℂ)

/-- The coordinate about `1` bent to one near `0` and to that about `0` near infinity. -/
def bendOne (x : ℂ) : ℂ :=
  Circle.exp (π * (1 - clampUnit (2 * ‖x‖ - 1 / 2))) *
    ((clampUnit (2 * ‖x‖ - 1 / 2) : ℂ) * x - (clampUnit ((4 - ‖x‖) * (4 / 11)) : ℂ))

theorem clampUnit_of_nonpos {r : ℝ} (h : r ≤ 0) : clampUnit r = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clampUnit_of_one_le {r : ℝ} (h : 1 ≤ r) : clampUnit r = 1 := by
  rw [clampUnit, min_eq_left h, max_eq_right zero_le_one]

theorem clampUnit_mem (r : ℝ) : clampUnit r ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_bendZero : Continuous bendZero := by
  unfold bendZero clampUnit
  fun_prop

theorem continuous_bendOne : Continuous bendOne := by
  unfold bendOne clampUnit
  fun_prop

/-- The bent coordinate vanishes only at `0`. -/
theorem bendZero_ne_zero {x : ℂ} (hx : x ≠ 0) : bendZero x ≠ 0 := by
  intro h
  by_cases hr : 1 / 2 ≤ ‖x - 1‖
  · rw [bendZero, clampUnit_of_one_le (by linarith)] at h
    simp at h
    exact hx h
  · have hre : 1 / 2 < x.re := by
      have h1 := (Complex.abs_re_le_norm (x - 1)).trans_lt (not_le.1 hr)
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
      linarith
    obtain ⟨h0, h1⟩ := clampUnit_mem (4 * ‖x - 1‖ - 1)
    have := congrArg Complex.re h
    simp [bendZero] at this
    nlinarith

/-- The coordinate bent twice vanishes only at `1`. -/
theorem bendOne_ne_zero {x : ℂ} (hx : x ≠ 1) : bendOne x ≠ 0 := by
  intro h
  rw [bendOne, mul_eq_zero, or_iff_right (Circle.coe_ne_zero _), sub_eq_zero] at h
  obtain ⟨ha0, ha1⟩ := clampUnit_mem (2 * ‖x‖ - 1 / 2)
  obtain ⟨hb0, hb1⟩ := clampUnit_mem ((4 - ‖x‖) * (4 / 11))
  have hn := congrArg (‖·‖) h
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0] at hn
  by_cases hr : 3 / 4 ≤ ‖x‖
  · rw [clampUnit_of_one_le (r := 2 * ‖x‖ - 1 / 2) (by linarith), one_mul] at hn
    rw [clampUnit_of_one_le (r := 2 * ‖x‖ - 1 / 2) (by linarith), Complex.ofReal_one, one_mul,
      clampUnit_of_one_le (r := (4 - ‖x‖) * (4 / 11)) (by linarith), Complex.ofReal_one] at h
    exact hx h
  · rw [clampUnit_of_one_le (r := (4 - ‖x‖) * (4 / 11)) (by linarith)] at hn
    nlinarith [norm_nonneg x]

theorem bendZero_of_le {x : ℂ} (hx : ‖x - 1‖ ≤ 1 / 4) : bendZero x = 1 := by
  rw [bendZero, clampUnit_of_nonpos (by linarith)]
  simp

theorem bendZero_of_ge {x : ℂ} (hx : 1 / 2 ≤ ‖x - 1‖) : bendZero x = x := by
  rw [bendZero, clampUnit_of_one_le (by linarith)]
  simp

theorem bendOne_of_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) : bendOne x = 1 := by
  rw [bendOne, clampUnit_of_nonpos (by linarith), clampUnit_of_one_le (by linarith)]
  simp

theorem bendOne_of_mem {x : ℂ} (hx : ‖x - 1‖ ≤ 1 / 4) : bendOne x = x - 1 := by
  have h1 := abs_le.1 ((abs_norm_sub_norm_le x 1).trans hx)
  rw [norm_one] at h1
  rw [bendOne, clampUnit_of_one_le (by linarith), clampUnit_of_one_le (by linarith)]
  simp

theorem bendOne_of_ge {x : ℂ} (hx : 4 ≤ ‖x‖) : bendOne x = x := by
  rw [bendOne, clampUnit_of_one_le (by linarith), clampUnit_of_nonpos (by linarith)]
  simp

/-- The compact middle part of the plane, a little widened. -/
def middle : Set ℂ := {x | 1 / 8 ≤ ‖x‖ ∧ 1 / 8 ≤ ‖x - 1‖ ∧ ‖x‖ ≤ 8}

theorem isCompact_middle : IsCompact middle :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le continuous_norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 8)).subset fun _ hx =>
      mem_closedBall_zero_iff.2 hx.2.2)

theorem ne_of_mem_middle {x : ℂ} (hx : x ∈ middle) : x ≠ 0 ∧ x ≠ 1 :=
  ⟨fun h => by rw [h] at hx; norm_num [middle] at hx,
    fun h => by rw [h] at hx; norm_num [middle] at hx⟩

/-- A point at distance at most `c` from an end is one with a coordinate of norm at most `c`. -/
theorem exists_point_of_not {c : ℝ} {x : ℂ} (hx : x ≠ 0 ∧ x ≠ 1) (hc : 0 < c)
    (h : ‖x‖ ≤ c ∨ ‖x - 1‖ ≤ c ∨ c⁻¹ ≤ ‖x‖) :
    ∃ (i : Fin 3) (v : ℂ), v ≠ 0 ∧ ‖v‖ ≤ c ∧ (PantsCentre.endOf i).point v = x := by
  obtain ⟨h0, h1⟩ := hx
  rcases h with h | h | h
  · exact ⟨0, x, h0, h, rfl⟩
  · exact ⟨1, x - 1, sub_ne_zero.2 h1, h, add_sub_cancel _ _⟩
  · refine ⟨2, x⁻¹, inv_ne_zero h0, ?_, inv_inv x⟩
    rw [norm_inv]
    exact inv_le_of_inv_le₀ hc h

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {k : ℂ → ℂ × ℝ} (hk : IsPantsSphere σ k)
include hσ hσ1 hk

theorem discRadius_le_of_point {i : Fin 3} {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ ≤ 1 / 4) :
    discRadius σ i (k ((PantsCentre.endOf i).point v)) = 4 * ‖v‖ := by
  have h4 : ‖4 * v‖ = 4 * ‖v‖ := by rw [norm_mul, Complex.norm_ofNat]
  have e : v = 4 * v / 4 := (mul_div_cancel_left₀ v (by norm_num)).symm
  rw [e, hk.point_eq i _ (mul_ne_zero (by norm_num) hv) (by linarith), ← e,
    discRadius_disc hσ hσ1 i (by linarith), h4]

/-- Off the closed half discs the preimage is in the middle part. -/
theorem mem_middle {x : ℂ} (hx : x ≠ 0 ∧ x ≠ 1) (h : ∀ i, 1 / 2 < discRadius σ i (k x)) :
    x ∈ middle := by
  by_contra hm
  simp only [middle, mem_ofPred_eq, not_and_or, not_le] at hm
  obtain ⟨i, v, hv, hle, rfl⟩ := exists_point_of_not hx (by norm_num : (0 : ℝ) < 1 / 8)
    (hm.imp le_of_lt (Or.imp le_of_lt fun e => by norm_num; exact e.le))
  have := h i
  rw [discRadius_le_of_point hσ hσ1 hk hv (by linarith)] at this
  linarith

/-- Near a disc the inverse is the coordinate. -/
theorem invFunOn_eq_point {i : Fin 3} {q : ℂ × ℝ} (hq : q ∈ sphereTwo) (h0 : discRadius σ i q ≠ 0)
    (hi : discRadius σ i q < 1) :
    invFunOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1} q = (PantsCentre.endOf i).point (discCoord σ i q / 4) := by
  have hn := norm_discCoord hσ hσ1 hq hi
  have hne : discCoord σ i q ≠ 0 := fun e => h0 (by rw [← hn, e, norm_zero])
  have hU : (PantsCentre.endOf i).point (discCoord σ i q / 4) ∈ {x : ℂ | x ≠ 0 ∧ x ≠ 1} :=
    PantsEnd.point_ne _ (div_ne_zero hne (by norm_num))
      (by rw [norm_div, Complex.norm_ofNat, hn]; linarith)
  have e := hk.point_eq i _ hne (hn.trans_le hi.le)
  rw [disc_discCoord hσ hq] at e
  conv_lhs => rw [← e]
  exact hk.injOn.leftInvOn_invFunOn hU

omit hσ hσ1 in
/-- On the picture of the middle part the inverse is continuous. -/
theorem continuousOn_invFunOn_middle :
    ContinuousOn (invFunOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1}) (k '' middle) := by
  have hinv : ∀ y ∈ middle, invFunOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1} (k y) = y := fun y hy =>
    hk.injOn.leftInvOn_invFunOn (ne_of_mem_middle hy)
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨k '' (t ∩ middle),
    ((isCompact_middle.inter_left ht).image_of_continuousOn
      (hk.continuousOn.mono fun y hy => ne_of_mem_middle hy.2)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, y, hy, rfl⟩
    rw [mem_preimage, hinv y hy] at hz
    exact ⟨⟨y, ⟨hz, hy⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hy, hy'⟩, rfl⟩, hz⟩
    exact ⟨by rwa [mem_preimage, hinv y hy'], hz⟩

/-- The inverse of the picture is continuous. -/
theorem continuousOn_invFunOn :
    ContinuousOn (invFunOn k {x : ℂ | x ≠ 0 ∧ x ≠ 1})
      {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0} := by
  have hsub : {q : ℂ × ℝ | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0} ⊆ sphereTwo := fun q h => h.1
  have hr : ∀ i, ContinuousOn (discRadius σ i) sphereTwo := fun i =>
    continuousOn_iff_continuous_domRestrict.2 (continuous_discRadius hσ hσ1 i)
  intro q hq
  by_cases h : ∃ i, discRadius σ i q < 1
  · obtain ⟨i, hi⟩ := h
    have hn := norm_discCoord hσ hσ1 hq.1 hi
    have h0 : discCoord σ i q / 4 ≠ 0 :=
      div_ne_zero (fun e => hq.2 i (by rw [← hn, e, norm_zero])) (by norm_num)
    have hd : ContinuousWithinAt (discCoord σ i) sphereTwo q :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hq.1).2
        (continuousAt_discCoord hσ hσ1 i (q := ⟨q, hq.1⟩) hi)
    refine (ContinuousAt.comp_continuousWithinAt
      (g := (PantsCentre.endOf i).point) (f := fun q' => discCoord σ i q' / 4)
      (PantsEnd.contDiffAt_point _ h0).continuousAt ((hd.mono hsub).div_const 4))
      |>.congr_of_eventuallyEq ?_ (invFunOn_eq_point hσ hσ1 hk hq.1 (hq.2 i) hi)
    filter_upwards [((hr i q hq.1).mono hsub).eventually_lt continuousWithinAt_const hi,
      self_mem_nhdsWithin] with q' hq' hm
    exact invFunOn_eq_point hσ hσ1 hk hm.1 (hm.2 i) hq'
  · have hK : ∀ q' ∈ {q : ℂ × ℝ | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0},
        (∀ i, 1 / 2 < discRadius σ i q') → q' ∈ k '' middle := fun q' hm h' => by
      obtain ⟨y, hy, hyq⟩ := hk.image_eq.superset hm
      exact ⟨y, mem_middle hσ hσ1 hk hy fun i => hyq ▸ h' i, hyq⟩
    have hone : ∀ i, (1 / 2 : ℝ) < discRadius σ i q := fun i =>
      (by norm_num : (1 / 2 : ℝ) < 1).trans_le (not_lt.1 fun hi => h ⟨i, hi⟩)
    refine ((continuousOn_invFunOn_middle hk).continuousWithinAt
      (hK q hq hone)).mono_of_mem_nhdsWithin ?_
    filter_upwards [eventually_all.2 fun i =>
        continuousWithinAt_const.eventually_lt ((hr i q hq.1).mono hsub) (hone i),
      self_mem_nhdsWithin] with q' h' hm
    exact hK q' hm h'

end BallAngle

open BallAngle in
/-- **An angle function**: on each disc the power of the direction of the coordinate. -/
theorem exists_ballAngle {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (k : Fin 3 → ℤ)
    (hk : k 0 + k 1 + k 2 = 0) :
    ∃ f : ℂ × ℝ → Circle, ContinuousOn f {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0} ∧
      ∀ i (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → (f (disc σ i w) : ℂ) = (w / ‖w‖) ^ k i := by
  obtain ⟨p, hp⟩ := exists_isPantsSphere hσ hσ1
  set U : Set ℂ := {x : ℂ | x ≠ 0 ∧ x ≠ 1}
  let F : ℂ → Circle := fun x => axisUnit (bendZero x) ^ k 0 * axisUnit (bendOne x) ^ k 1
  have hF : ContinuousOn F U := fun x hx =>
    ((((continuous_zpow (k 0)).continuousAt.comp
        ((continuousAt_axisUnit (bendZero_ne_zero hx.1)).comp continuous_bendZero.continuousAt)).mul
      ((continuous_zpow (k 1)).continuousAt.comp
        ((continuousAt_axisUnit (bendOne_ne_zero hx.2)).comp
          continuous_bendOne.continuousAt))).continuousWithinAt)
  have hU : ∀ q ∈ {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0}, invFunOn p U q ∈ U :=
    fun q hq => invFunOn_mem (hp.image_eq.superset hq)
  refine ⟨F ∘ invFunOn p U, hF.comp (continuousOn_invFunOn hσ hσ1 hp) hU, fun i w hw hle => ?_⟩
  have h1 : axisUnit 1 = 1 := Circle.ext (by rw [coe_axisUnit one_ne_zero]; simp)
  have hq : ‖w / 4‖ ≤ 1 / 4 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have hpos := norm_pos_iff.2 hw
  have hmem : (PantsCentre.endOf i).point (w / 4) ∈ U := by
    fin_cases i
    · refine ⟨div_ne_zero hw (by norm_num), fun h => ?_⟩
      norm_num [show w / 4 = 1 from h] at hq
    · refine ⟨fun h => ?_, fun h => hw ?_⟩
      · norm_num [show w / 4 = -1 from eq_neg_of_add_eq_zero_right h] at hq
      · simpa [PantsCentre.endOf, PantsEnd.point] using h
    · refine ⟨inv_ne_zero (div_ne_zero hw (by norm_num)), fun h => ?_⟩
      norm_num [show w / 4 = 1 from inv_eq_one.1 h] at hq
  rw [comp_apply, ← hp.point_eq i w hw hle, hp.injOn.leftInvOn_invFunOn hmem]
  have h4 : axisUnit (w / 4) = axisUnit w := by
    rw [show w / 4 = ((1 / 4 : ℝ) : ℂ) * w by push_cast; ring, axisUnit_real_mul (by norm_num)]
  fin_cases i
  · show ((axisUnit (bendZero (w / 4)) ^ k 0 * axisUnit (bendOne (w / 4)) ^ k 1 : Circle) : ℂ) = _
    rw [bendZero_of_ge ?_, bendOne_of_le hq, h4, h1, one_zpow, mul_one, Circle.coe_zpow,
      coe_axisUnit hw]
    · rfl
    · have := norm_sub_norm_le (1 : ℂ) (w / 4)
      rw [norm_one, norm_sub_rev] at this
      linarith
  · show ((axisUnit (bendZero (1 + w / 4)) ^ k 0 * axisUnit (bendOne (1 + w / 4)) ^ k 1 : Circle) :
      ℂ) = _
    have hq' : ‖1 + w / 4 - 1‖ ≤ 1 / 4 := by rwa [add_sub_cancel_left]
    rw [bendZero_of_le hq', bendOne_of_mem hq', add_sub_cancel_left, h4, h1, one_zpow, one_mul,
      Circle.coe_zpow, coe_axisUnit hw]
    rfl
  · show ((axisUnit (bendZero (w / 4)⁻¹) ^ k 0 * axisUnit (bendOne (w / 4)⁻¹) ^ k 1 : Circle) :
      ℂ) = _
    have h4le : 4 ≤ ‖(w / 4)⁻¹‖ := by
      rw [inv_div, norm_div, Complex.norm_ofNat, le_div_iff₀ hpos]
      linarith
    have hinv : axisUnit (w / 4)⁻¹ = (axisUnit w)⁻¹ := by
      rw [← h4]
      refine Circle.ext ?_
      rw [Circle.coe_inv, coe_axisUnit (div_ne_zero hw (by norm_num)),
        coe_axisUnit (inv_ne_zero (div_ne_zero hw (by norm_num))), norm_inv]
      push_cast
      rw [inv_div_inv, inv_div]
    rw [bendZero_of_ge ?_, bendOne_of_ge h4le, ← zpow_add, hinv, inv_zpow, ← zpow_neg,
      Circle.coe_zpow, coe_axisUnit hw]
    · exact congrArg (fun n : ℤ => (w / (‖w‖ : ℂ)) ^ n) (by show -(k 0 + k 1) = k 2; omega)
    · have := norm_sub_norm_le ((w / 4)⁻¹) 1
      rw [norm_one] at this
      linarith

end CassonGordon
