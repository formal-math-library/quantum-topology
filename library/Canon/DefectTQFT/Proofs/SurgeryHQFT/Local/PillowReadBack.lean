/-
Reading the pillow back into the cube.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowChart

/-!
# Reading the pillow back into the cube

Points over the pillow are given by their place in the plane and the flattened height with a sign.
One smooth map reads them back into the cube: below the top of the cube it is inverse to the
chart of the column.  The two sides of the plane go to the halves of the cube, mirror images of
each other.

## Main results

* `DefectTQFT.Pillow.columnChart_readBack`: it is inverse to the chart.
* `DefectTQFT.Pillow.hasDerivAt_readBack`: its derivative along a curve over the upper cell.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

/-- The point of the cube over the point `(A, B, G)`: `(A, B)` in the plane, `G` the flattened
height with a sign. -/
def readBack (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let z := 4 * |q.2.2| - 1
  let v := q.2.1 - skew z * q.1
  let u := v + offset z
  (1 / 2 + (q.1 + slant z * besideLoop v * u) / (2 * halfDepth z),
    (u - leftEdge z) / (rightEdge z - leftEdge z),
    1 / 2 + q.2.2 / (2 * cubeLevel))

theorem profile_readBack {q : ℝ × ℝ × ℝ} (hq : q.2.2 ≤ cubeLevel) :
    profile (readBack q).2.2 = q.2.2 := by
  have hc : (0 : ℝ) < 2 * cubeLevel := by norm_num [cubeLevel]
  show profile (1 / 2 + q.2.2 / (2 * cubeLevel)) = q.2.2
  rw [profile_of_le]
  · have : 2 * cubeLevel * (q.2.2 / (2 * cubeLevel)) = q.2.2 :=
      mul_div_cancel₀ _ hc.ne'
    linarith
  · have : q.2.2 / (2 * cubeLevel) ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]
      linarith
    linarith

/-- **The chart undoes the reading.** -/
theorem columnChart_readBack {q : ℝ × ℝ × ℝ} (hq : q.2.2 ≤ cubeLevel) :
    columnChart (readBack q) = (q.1, q.2.1, thin * q.2.2) := by
  have hp := profile_readBack hq
  have hz : modelHeight (readBack q).2.2 = 4 * |q.2.2| - 1 := by rw [modelHeight, hp]
  set z := 4 * |q.2.2| - 1
  have hW : rightEdge z - leftEdge z ≠ 0 := (sub_pos.2 (leftEdge_lt_rightEdge z)).ne'
  have hD : 2 * halfDepth z ≠ 0 :=
    mul_ne_zero two_ne_zero (lt_of_lt_of_le (by norm_num) (halfDepth_mem z).1).ne'
  simp only [columnChart, hz, hp]
  simp only [readBack]
  rw [div_mul_cancel₀ _ hW]
  set v := q.2.1 - skew z * q.1 with hv
  have e : leftEdge z + (v + offset z - leftEdge z) - offset z = v := by ring
  have e' : (2 * (1 / 2 + (q.1 + slant z * besideLoop v * (v + offset z)) / (2 * halfDepth z)) -
      1) * halfDepth z - slant z * besideLoop v * (leftEdge z + (v + offset z - leftEdge z)) =
      q.1 := by
    have hd : halfDepth z ≠ 0 := fun h => hD (by rw [h, mul_zero])
    field_simp
    ring
  rw [e, e']
  exact Prod.ext rfl (Prod.ext (by rw [hv]; ring) rfl)

theorem contDiff_comp_abs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : ∀ z ≤ (-9 / 10 : ℝ), f z = c) : ContDiff ℝ ∞ fun g : ℝ => f (4 * |g| - 1) := by
  refine contDiff_iff_contDiffAt.2 fun g => ?_
  rcases eq_or_ne g 0 with rfl | h
  · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 1 / 40 :=
      continuous_abs.continuousAt.eventually (eventually_lt_nhds (by norm_num))
    exact contDiffAt_const (c := c) |>.congr_of_eventuallyEq
      (hev.mono fun s hs => hc _ (by linarith))
  · exact hf.contDiffAt.comp g (((contDiffAt_abs h).const_smul (4 : ℝ)).sub contDiffAt_const)

theorem offset_low {z : ℝ} (h : z ≤ (-9 / 10 : ℝ)) : offset z = offsetLow :=
  offset_of_le (by norm_num [corner]; linarith)

theorem skew_of_le {z : ℝ} (h : z ≤ 3 / 40) : skew z = 1 := by
  rw [skew, smoothStep_of_le (by norm_num) h, sub_zero]

theorem skew_of_ge {z : ℝ} (h : 9 / 100 ≤ z) : skew z = 0 := by
  rw [skew, smoothStep_of_ge (by norm_num) h, sub_self]

theorem slant_of_le {z : ℝ} (h : z ≤ -9 / 100) : slant z = 2 / 5 := by
  rw [slant, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem slant_of_mem {z : ℝ} (h : z ∈ Icc (-3 / 50 : ℝ) (3 / 50)) : slant z = 1 / 2 := by
  rw [slant, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem slant_of_ge {z : ℝ} (h : 3 / 40 ≤ z) : slant z = 0 := by
  rw [slant, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

theorem leftEdge_of_le {z : ℝ} (h : z ≤ -9 / 100) : leftEdge z = -459 / 500 := by
  rw [leftEdge, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem leftEdge_of_mem {z : ℝ} (h : z ∈ Icc (-3 / 50 : ℝ) (3 / 50)) :
    leftEdge z = -77 / 100 := by
  rw [leftEdge, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem leftEdge_of_ge {z : ℝ} (h : 3 / 40 ≤ z) : leftEdge z = -31 / 50 := by
  rw [leftEdge, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

theorem rightEdge_of_le {z : ℝ} (h : z ≤ -9 / 100) : rightEdge z = 21 / 50 := by
  rw [rightEdge, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem rightEdge_of_mem {z : ℝ} (h : z ∈ Icc (-3 / 50 : ℝ) (3 / 50)) :
    rightEdge z = 43 / 100 := by
  rw [rightEdge, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem rightEdge_of_ge {z : ℝ} (h : 3 / 40 ≤ z) : rightEdge z = 2003 / 10000 := by
  rw [rightEdge, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

theorem halfDepth_of_le {z : ℝ} (h : z ≤ -1 / 5) : halfDepth z = 59 / 250 := by
  rw [halfDepth, smoothStep_of_le (by norm_num) h]
  ring

theorem halfDepth_of_ge {z : ℝ} (h : -19 / 100 ≤ z) : halfDepth z = 2 / 25 := by
  rw [halfDepth, smoothStep_of_ge (by norm_num) h]
  ring

theorem contDiff_readBack : ContDiff ℝ ∞ readBack := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hk := (contDiff_comp_abs contDiff_skew (c := 1) fun _ h => skew_of_le (by linarith)).comp hg
  have hc := (contDiff_comp_abs contDiff_offset fun _ h => offset_low h).comp hg
  have hs := (contDiff_comp_abs contDiff_slant (c := 2 / 5) fun _ h =>
    slant_of_le (by linarith)).comp hg
  have hl := (contDiff_comp_abs contDiff_leftEdge (c := -459 / 500) fun _ h =>
    leftEdge_of_le (by linarith)).comp hg
  have hr := (contDiff_comp_abs contDiff_rightEdge (c := 21 / 50) fun _ h =>
    rightEdge_of_le (by linarith)).comp hg
  have hd := (contDiff_comp_abs contDiff_halfDepth (c := 59 / 250) fun _ h =>
    halfDepth_of_le (by linarith)).comp hg
  have hv := (contDiff_fst.comp contDiff_snd).sub (hk.mul contDiff_fst)
  have hu := hv.add hc
  unfold readBack besideLoop
  exact ((contDiff_const (c := (1 / 2 : ℝ))).add ((contDiff_fst.add
      ((hs.mul ((contDiff_smoothStep (-11 / 20) (-1 / 2)).comp hv)).mul hu)).div
      ((contDiff_const (c := (2 : ℝ))).mul hd) fun q => mul_ne_zero two_ne_zero
        (lt_of_lt_of_le (by norm_num) (halfDepth_mem _).1).ne')).prodMk
    (((hu.sub hl).div (hr.sub hl) fun q => (sub_pos.2 (leftEdge_lt_rightEdge _)).ne').prodMk
      ((contDiff_const (c := (1 / 2 : ℝ))).add (hg.div_const _)))

theorem columnChart_readBack_eventuallyEq {q : ℝ × ℝ × ℝ} (hq : q.2.2 < cubeLevel) :
    columnChart ∘ readBack =ᶠ[𝓝 q] fun q => (q.1, q.2.1, thin * q.2.2) := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hq)] with q hq
  exact columnChart_readBack hq.le

/-- The derivative of the chart undoes that of the reading. -/
theorem fderiv_columnChart_readBack {q : ℝ × ℝ × ℝ} (hq : q.2.2 ≤ cubeLevel) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ columnChart (readBack q) (fderiv ℝ readBack q v) = (v.1, v.2.1, thin * v.2.2) := by
  have hF : Continuous fun q : ℝ × ℝ × ℝ =>
      fderiv ℝ columnChart (readBack q) (fderiv ℝ readBack q v) :=
    ((contDiff_columnChart.continuous_fderiv (by simp)).comp contDiff_readBack.continuous).clm_apply
      ((contDiff_readBack.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hlt : ∀ q : ℝ × ℝ × ℝ, q.2.2 < cubeLevel →
      fderiv ℝ columnChart (readBack q) (fderiv ℝ readBack q v) =
        (v.1, v.2.1, thin * v.2.2) := by
    intro q hq
    have h := ((contDiff_columnChart.differentiable (by simp) _).hasFDerivAt.comp q
      (contDiff_readBack.differentiable (by simp) q).hasFDerivAt).congr_of_eventuallyEq
        (columnChart_readBack_eventuallyEq hq).symm
    have h' : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, thin * q.2.2))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
            (thin • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        q :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
        ((hasFDerivAt_snd.comp q hasFDerivAt_snd).const_mul thin))
    exact DFunLike.congr_fun (h.unique h') v
  rcases hq.lt_or_eq with h | h
  · exact hlt q h
  · have hl : Tendsto (fun g : ℝ => ((q.1, q.2.1, g) : ℝ × ℝ × ℝ)) (𝓝[<] q.2.2) (𝓝 q) :=
      ((by fun_prop : Continuous fun g : ℝ => ((q.1, q.2.1, g) : ℝ × ℝ × ℝ)).tendsto' _ _
        rfl).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hF.tendsto q).comp hl)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with g hg
    exact (hlt (q.1, q.2.1, g) (hg.trans_le hq)).symm

/-- The two sides of the plane go to mirror images. -/
theorem readBack_neg (A B g : ℝ) :
    readBack (A, B, -g) =
      ((readBack (A, B, g)).1, (readBack (A, B, g)).2.1, 1 - (readBack (A, B, g)).2.2) := by
  simp only [readBack, abs_neg]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-! ### Along a curve over the upper cell -/

/-- The velocity of the reading of a curve with the velocity `d` at `q`, for a point over the
upper cell at which the cut-off has the constant value `σ`. -/
def readSpeed (σ : ℝ) (q d : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let z := 4 * q.2.2 - 1
  let z' := 4 * d.2.2
  let u := q.2.1 - skew z * q.1 + offset z
  let u' := d.2.1 - (deriv skew z * z' * q.1 + skew z * d.1) + deriv offset z * z'
  ((d.1 + σ * (deriv slant z * z' * u + slant z * u')) / (2 * halfDepth z) -
      (q.1 + σ * (slant z * u)) * (deriv halfDepth z * z') / (2 * halfDepth z ^ 2),
    (u' - deriv leftEdge z * z') / (rightEdge z - leftEdge z) -
      (u - leftEdge z) * ((deriv rightEdge z - deriv leftEdge z) * z') /
        (rightEdge z - leftEdge z) ^ 2,
    d.2.2 / (2 * cubeLevel))

theorem eventually_abs {g : ℝ → ℝ} {s : ℝ} (hg : ContinuousAt g s) (hs : 0 ≤ g s) :
    ∀ᶠ r in 𝓝 s, 4 * |g r| - 1 = 4 * g r - 1 ∨ 4 * |g r| - 1 ≤ -9 / 10 ∧ 4 * g r - 1 ≤ -9 / 10 := by
  rcases hs.eq_or_lt with h | h
  · filter_upwards [hg.abs.eventually (eventually_lt_nhds (b := 1 / 40)
      (by show |g s| < _; rw [← h]; norm_num))] with r hr
    obtain ⟨-, h₁⟩ := abs_lt.1 hr
    exact Or.inr ⟨by linarith, by linarith⟩
  · filter_upwards [hg.eventually (eventually_gt_nhds h)] with r hr
    exact Or.inl (by rw [abs_of_pos hr])

/-- The cut-off has the constant value `σ` near `q`, or the depth does not see it. -/
def IsUncut (σ : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  σ = 1 ∧ -1 / 2 < q.2.1 - skew (4 * q.2.2 - 1) * q.1 ∨
    σ = 0 ∧ q.2.1 - skew (4 * q.2.2 - 1) * q.1 < -11 / 20 ∨ 3 / 40 < 4 * q.2.2 - 1

/-- **The reading along a curve over the upper cell, where the cut-off is constant.** -/
theorem hasDerivAt_readBack {q : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {s : ℝ} {σ : ℝ}
    (hq : HasDerivAt q d s) (hs : 0 ≤ (q s).2.2) (hv : IsUncut σ (q s)) :
    HasDerivAt (fun r => readBack (q r)) (readSpeed σ (q s) d) s := by
  have h₂ : HasDerivAt (fun r => (q r).2) d.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q s)).comp_hasDerivAt s hq
  have hA : HasDerivAt (fun r => (q r).1) d.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q s)).comp_hasDerivAt s hq
  have hB : HasDerivAt (fun r => (q r).2.1) d.2.1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h₂ :)
  have hG : HasDerivAt (fun r => (q r).2.2) d.2.2 s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h₂ :)
  have hz : HasDerivAt (fun r => 4 * (q r).2.2 - 1) (4 * d.2.2) s :=
    (hG.const_mul (4 : ℝ)).sub_const 1
  have coef : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun r => f (4 * (q r).2.2 - 1))
        (deriv f (4 * (q s).2.2 - 1) * (4 * d.2.2)) s := fun hf =>
    ((hf.differentiable (by simp) _).hasDerivAt).comp s hz
  set z := 4 * (q s).2.2 - 1 with hzdef
  have hk := coef contDiff_skew
  have hc := coef contDiff_offset
  have hu := (hB.sub (hk.mul hA)).add hc
  have hD : 2 * halfDepth z ≠ 0 :=
    mul_ne_zero two_ne_zero (lt_of_lt_of_le (by norm_num) (halfDepth_mem z).1).ne'
  have hW : rightEdge z - leftEdge z ≠ 0 := (sub_pos.2 (leftEdge_lt_rightEdge z)).ne'
  have hx := ((hA.add (((coef contDiff_slant).mul hu).const_mul σ)).div
    ((coef contDiff_halfDepth).const_mul (2 : ℝ)) hD).const_add (1 / 2 : ℝ)
  have hy := (hu.sub (coef contDiff_leftEdge)).div
    ((coef contDiff_rightEdge).sub (coef contDiff_leftEdge)) hW
  have ht := (hG.div_const (2 * cubeLevel)).const_add (1 / 2 : ℝ)
  have key : (fun r => readBack (q r)) =ᶠ[𝓝 s] fun r =>
      (1 / 2 + ((q r).1 + σ * (slant (4 * (q r).2.2 - 1) * ((q r).2.1 -
          skew (4 * (q r).2.2 - 1) * (q r).1 + offset (4 * (q r).2.2 - 1)))) /
            (2 * halfDepth (4 * (q r).2.2 - 1)),
        ((q r).2.1 - skew (4 * (q r).2.2 - 1) * (q r).1 + offset (4 * (q r).2.2 - 1) -
            leftEdge (4 * (q r).2.2 - 1)) /
          (rightEdge (4 * (q r).2.2 - 1) - leftEdge (4 * (q r).2.2 - 1)),
        1 / 2 + (q r).2.2 / (2 * cubeLevel)) := by
    have hone : ∀ᶠ r in 𝓝 s, slant (4 * (q r).2.2 - 1) = 0 ∨
        besideLoop ((q r).2.1 - skew (4 * (q r).2.2 - 1) * (q r).1) = σ := by
      rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
      · exact ((hB.sub (hk.mul hA)).continuousAt.eventually (eventually_gt_nhds h)).mono
          fun r hr => Or.inr (smoothStep_of_ge (by norm_num) hr.le)
      · exact ((hB.sub (hk.mul hA)).continuousAt.eventually (eventually_lt_nhds h)).mono
          fun r hr => Or.inr (smoothStep_of_le (by norm_num) hr.le)
      · exact (hz.continuousAt.eventually (eventually_gt_nhds h)).mono
          fun r hr => Or.inl (slant_of_ge hr.le)
    filter_upwards [hone, eventually_abs hG.continuousAt hs] with r hr hr'
    have hsame : ∀ {f : ℝ → ℝ} {c : ℝ}, (∀ z ≤ (-9 / 10 : ℝ), f z = c) →
        f (4 * |(q r).2.2| - 1) = f (4 * (q r).2.2 - 1) := fun hf => by
      rcases hr' with e | ⟨e, e'⟩
      · rw [e]
      · rw [hf _ e, hf _ e']
    simp only [readBack]
    rw [hsame (f := skew) (fun _ h => skew_of_le (by linarith)),
      hsame (f := offset) (fun _ h => offset_low h),
      hsame (f := slant) (fun _ h => slant_of_le (by linarith)),
      hsame (f := halfDepth) (fun _ h => halfDepth_of_le (by linarith)),
      hsame (f := leftEdge) (fun _ h => leftEdge_of_le (by linarith)),
      hsame (f := rightEdge) (fun _ h => rightEdge_of_le (by linarith))]
    rcases hr with e | e <;> rw [e] <;> simp <;> ring_nf
  refine ((hx.prodMk (hy.prodMk ht)).congr_of_eventuallyEq key).congr_deriv ?_
  simp only [readSpeed, ← hzdef, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  have hD' := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 25) (halfDepth_mem z).1).ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    field_simp
  · dsimp only
    field_simp

/-- The derivative of the reading at a point over the upper cell. -/
theorem fderiv_readBack {q : ℝ × ℝ × ℝ} {σ : ℝ} (hs : 0 ≤ q.2.2) (hv : IsUncut σ q)
    (d : ℝ × ℝ × ℝ) : fderiv ℝ readBack q d = readSpeed σ q d := by
  have hline : HasDerivAt (fun r : ℝ => q + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add q
  have h := hasDerivAt_readBack hline (s := 0) (σ := σ) (by simpa using hs) (by simpa using hv)
  simp only [zero_smul, add_zero] at h
  exact ((contDiff_readBack.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    hline (by simp)).unique h

/-! ### The vertical through the barycentre -/

/-- The place across of the vertical through the barycentre of the face. -/
def axisY : ℝ :=
  (offsetHigh + 31 / 50) / (2003 / 10000 + 31 / 50)

theorem axisY_mem : axisY ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, -, -, h⟩ := offset_bounds 1
  rw [offset_of_ge (by norm_num [corner])] at h
  have h₁ := (offset_bounds 1).1
  rw [offset_of_ge (by norm_num [corner]), min_eq_right (by norm_num)] at h₁
  rw [show corner = 1 / 10000 from rfl] at h
  constructor
  · exact div_pos (by linarith) (by norm_num)
  · rw [axisY, div_lt_one (by norm_num)]
    linarith

/-- Far from the plane the reading puts the vertical on the centre line. -/
theorem readBack_axis {g : ℝ} (h : 1 / 5 + corner ≤ 4 * |g| - 1) :
    readBack (0, 0, g) = (1 / 2, axisY, 1 / 2 + g / (2 * cubeLevel)) := by
  have hz : 9 / 100 ≤ 4 * |g| - 1 := le_trans (by norm_num [corner]) h
  simp only [readBack]
  rw [slant_of_ge (by linarith), offset_of_ge h, leftEdge_of_ge (by linarith),
    rightEdge_of_ge (by linarith)]
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  simp only [axisY]
  ring

/-- Far from the plane the centre line is the vertical. -/
theorem columnChart_axis {t : ℝ} (h : 1 / 5 + corner ≤ modelHeight t) :
    columnChart (1 / 2, axisY, t) = (0, 0, thin * profile t) := by
  have hz : 9 / 100 ≤ modelHeight t := le_trans (by norm_num [corner]) h
  simp only [columnChart]
  rw [slant_of_ge (by linarith), skew_of_ge hz, offset_of_ge h, leftEdge_of_ge (by linarith),
    rightEdge_of_ge (by linarith)]
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  simp only [axisY]
  norm_num

end DefectTQFT.Pillow

end
