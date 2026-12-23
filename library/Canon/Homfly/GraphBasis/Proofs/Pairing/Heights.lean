/-
The heights of the curves of the pairing in the tilted drawing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.ClosingCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Heights along the curves of the pairing

The drawing of the pairing is seen along the normal, the height being the ordinate plus a small
multiple of the normal coordinate.  For a small tilt the legs rise, also where they pass
vertically through the sheet, and the height along a hook is convex, so that it has one lowest
point, near the middle of the hook.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.lowerLegHeight`, `upperLegHeight`, `hookHeight`.
* `SkeinStructure.GraphBasis.Pairing.IsSmallTilt`: the smallness asked of the tilt.

## Main results

* `SkeinStructure.GraphBasis.Pairing.exists_isSmallTilt`.
* `SkeinStructure.GraphBasis.Pairing.strictMonoOn_lowerLegHeight`, `strictMonoOn_upperLegHeight`.
* `SkeinStructure.GraphBasis.Pairing.exists_hookBottom`: the lowest point of a hook.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set Filter

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable (G : ℕ) (c : ℝ)

/-- The height along a leg of the lower coupon. -/
def lowerLegHeight (s : ℝ) : ℝ := lowerLegOrdinate s + c * lowerLegDepth G s

/-- The height along a leg of the upper coupon. -/
def upperLegHeight (s : ℝ) : ℝ := upperLegOrdinate G s + c * upperLegDepth G s

/-- The height along a hook. -/
def hookHeight (j : ℕ) (s : ℝ) : ℝ := hookOrdinate G j s + c * hookDepth G j s

/-- The tilt is small: it moves a point by less than the gaps between the events, it leaves the
upper legs rising and the heights along the hooks convex, and it moves their lowest points by
less than a quarter of the width of their bottoms. -/
structure IsSmallTilt : Prop where
  pos : 0 < c
  shift : c * (1 + sheetHeight G) < 1 / (800 * ((G : ℝ) + 1))
  rise : ∀ s ∈ Icc (1 / 4 : ℝ) 1, c * |deriv (upperLegDepth G) s| < upperLevel G
  bend : ∀ j : Fin G, ∀ s ∈ Icc (0 : ℝ) 1,
    c * |deriv (deriv (hookDepth G j)) s| < 8 * (upperLevel G - 1)
  slide : ∀ j : Fin G, ∀ s ∈ Icc (0 : ℝ) 1,
    c * |deriv (hookDepth G j) s| < (upperLevel G - 1) * hookWidth G

/-- The staggers of two holes differ by one step or more. -/
theorem stagger_add_le {i j : ℕ} (h : i < j) :
    stagger G i + 1 / (100 * ((G : ℝ) + 1)) ≤ stagger G j := by
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  rw [stagger, stagger, ← add_div]
  exact div_le_div_of_nonneg_right this (by positivity)

/-- A small multiple of a continuous function is small on an interval. -/
theorem eventually_mul_abs_lt {f : ℝ → ℝ} {a b A : ℝ} (hf : Continuous f) (hA : 0 < A) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, c * |f s| < A := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have h : Tendsto (fun c : ℝ => c * (|M| + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (|M| + 1)).mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually_lt_const hA, eventually_mem_nhdsWithin] with c hc hc0 s hs
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc0)) hc
  exact (hM s hs).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

/-- Small tilts exist. -/
theorem exists_isSmallTilt : ∃ c, IsSmallTilt G c := by
  have hY := four_le_upperLevel G
  have hd := contDiff_infty_iff_deriv.1 (contDiff_upperLegDepth G)
  have h1 : ∀ j : Fin G, Continuous (deriv (hookDepth G j)) ∧
      Continuous (deriv (deriv (hookDepth G j))) := fun j => by
    have h := contDiff_infty_iff_deriv.1 (contDiff_hookDepth G j)
    exact ⟨h.2.continuous, (contDiff_infty_iff_deriv.1 h.2).2.continuous⟩
  have hh : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * (1 + sheetHeight G) < 1 / (800 * ((G : ℝ) + 1)) :=
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const
      (by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc, hs, hr, hb, hl⟩ := (eventually_mem_nhdsWithin.and <| hh.and <|
    (eventually_mul_abs_lt hd.2.continuous (lt_of_lt_of_le four_pos hY)).and <|
    (eventually_all.2 fun j : Fin G =>
      eventually_mul_abs_lt (A := 8 * (upperLevel G - 1)) (h1 j).2 (by linarith)).and <|
    eventually_all.2 fun j : Fin G => eventually_mul_abs_lt
      (A := (upperLevel G - 1) * hookWidth G) (h1 j).1
      (mul_pos (by linarith) (hookWidth_pos G))).exists
  exact ⟨c, hc, hs, hr, hb, hl⟩

/-! ### The legs -/

/-- The derivative of the ordinate along a leg of the lower coupon. -/
theorem hasDerivAt_lowerLegOrdinate (s : ℝ) :
    HasDerivAt lowerLegOrdinate (3 / 2 * (1 - smoothStep (1 / 2) (3 / 4) s) +
      3 / 2 * (1 - s) * deriv (smoothStep (1 / 2) (3 / 4)) s) s := by
  have h := ((contDiff_smoothStep (1 / 2) (3 / 4)).differentiable (by simp) s).hasDerivAt
  refine ((((hasDerivAt_id' s).const_sub 1).const_mul (-(3 / 2) : ℝ)).mul
    (h.const_sub 1)).congr_deriv ?_
  ring

/-- The derivative of its normal coordinate. -/
theorem hasDerivAt_lowerLegDepth (s : ℝ) :
    HasDerivAt (lowerLegDepth G) (sheetHeight G * (smoothStep (1 / 4) (1 / 2) s +
      s * deriv (smoothStep (1 / 4) (1 / 2)) s)) s := by
  have h := ((contDiff_smoothStep (1 / 4) (1 / 2)).differentiable (by simp) s).hasDerivAt
  refine (((hasDerivAt_id' s).mul h).const_mul (sheetHeight G)).congr_deriv ?_
  ring

/-- The derivative of its height. -/
theorem deriv_lowerLegHeight (s : ℝ) :
    deriv (lowerLegHeight G c) s =
      deriv lowerLegOrdinate s + c * deriv (lowerLegDepth G) s :=
  ((hasDerivAt_lowerLegOrdinate s).differentiableAt.hasDerivAt.add
    ((hasDerivAt_lowerLegDepth G s).differentiableAt.hasDerivAt.const_mul c)).deriv

variable {c} in
/-- Along a leg of the lower coupon neither coordinate falls, and not both stand still. -/
theorem deriv_lowerLegHeight_pos (hc : 0 < c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < deriv (lowerLegHeight G c) s := by
  have hd := deriv_smoothStep_nonneg (show (1 / 2 : ℝ) < 3 / 4 by norm_num) s
  have hd' := deriv_smoothStep_nonneg (show (1 / 4 : ℝ) < 1 / 2 by norm_num) s
  have h1 := smoothStep_le_one (1 / 2) (3 / 4) s
  have h0 := smoothStep_nonneg (1 / 4) (1 / 2) s
  have hH := sheetHeight_pos G
  rw [deriv_lowerLegHeight, (hasDerivAt_lowerLegOrdinate s).deriv,
    (hasDerivAt_lowerLegDepth G s).deriv]
  have ha : 0 ≤ 3 / 2 * (1 - s) * deriv (smoothStep (1 / 2) (3 / 4)) s :=
    mul_nonneg (by linarith [hs.2]) hd
  have hb : 0 ≤ s * deriv (smoothStep (1 / 4) (1 / 2)) s := mul_nonneg hs.1 hd'
  rcases lt_or_ge s (3 / 4) with h | h
  · have : smoothStep (1 / 2) (3 / 4) s < 1 :=
      Real.smoothTransition.lt_one_of_lt_one (by rw [div_lt_one] <;> linarith)
    have : 0 ≤ c * (sheetHeight G * (smoothStep (1 / 4) (1 / 2) s +
        s * deriv (smoothStep (1 / 4) (1 / 2)) s)) := by positivity
    linarith
  · rw [smoothStep_of_ge (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ s by linarith)]
    have : 0 < c * (sheetHeight G * (1 + s * deriv (smoothStep (1 / 4) (1 / 2)) s)) := by positivity
    linarith

/-- The derivative of the ordinate along a leg of the upper coupon. -/
theorem hasDerivAt_upperLegOrdinate (s : ℝ) :
    HasDerivAt (upperLegOrdinate G) (upperLevel G * (smoothStep (1 / 8) (1 / 4) s +
      s * deriv (smoothStep (1 / 8) (1 / 4)) s)) s := by
  have h := ((contDiff_smoothStep (1 / 8) (1 / 4)).differentiable (by simp) s).hasDerivAt
  refine (((hasDerivAt_id' s).mul h).const_mul (upperLevel G)).congr_deriv ?_
  ring

/-- The derivative of the height along a leg of the upper coupon. -/
theorem deriv_upperLegHeight (s : ℝ) :
    deriv (upperLegHeight G c) s =
      deriv (upperLegOrdinate G) s + c * deriv (upperLegDepth G) s :=
  ((hasDerivAt_upperLegOrdinate G s).differentiableAt.hasDerivAt.add
    (((contDiff_upperLegDepth G).differentiable (by simp) s).hasDerivAt.const_mul c)).deriv

variable {G c}

/-- A leg of the upper coupon rises. -/
theorem IsSmallTilt.deriv_upperLegHeight_pos (hc : IsSmallTilt G c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < deriv (upperLegHeight G c) s := by
  have hd := deriv_smoothStep_nonneg (show (1 / 8 : ℝ) < 1 / 4 by norm_num) s
  have h0 := smoothStep_nonneg (1 / 8) (1 / 4) s
  have hY := four_le_upperLevel G
  rw [deriv_upperLegHeight, (hasDerivAt_upperLegOrdinate G s).deriv]
  have hb : 0 ≤ upperLevel G * (s * deriv (smoothStep (1 / 8) (1 / 4)) s) :=
    mul_nonneg (by linarith) (mul_nonneg hs.1 hd)
  rcases le_or_gt (1 / 4) s with h | h
  · rw [smoothStep_of_ge (show (1 / 8 : ℝ) < 1 / 4 by norm_num) h]
    nlinarith [hc.rise s ⟨h, hs.2⟩, hc.pos, neg_abs_le (deriv (upperLegDepth G) s)]
  · rw [deriv_upperLegDepth_of_lt G (by linarith)]
    nlinarith [mul_pos hc.pos (sheetHeight_pos G),
      mul_nonneg (show (0 : ℝ) ≤ upperLevel G by linarith) h0]

/-- For a positive tilt a leg of the lower coupon rises. -/
theorem strictMonoOn_lowerLegHeight (hc : 0 < c) :
    StrictMonoOn (lowerLegHeight G c) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_lowerLegOrdinate.continuous.add
      (continuous_const.mul (contDiff_lowerLegDepth G).continuous)).continuousOn
    fun _ hs => deriv_lowerLegHeight_pos G hc (interior_subset hs)

/-- For a small tilt a leg of the upper coupon rises strictly. -/
theorem strictMonoOn_upperLegHeight (hc : IsSmallTilt G c) :
    StrictMonoOn (upperLegHeight G c) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((contDiff_upperLegOrdinate G).continuous.add
      (continuous_const.mul (contDiff_upperLegDepth G).continuous)).continuousOn
    fun _ hs => hc.deriv_upperLegHeight_pos (interior_subset hs)

/-! ### The hooks -/

/-- The height along a hook is smooth. -/
theorem contDiff_hookHeight (j : ℕ) : ContDiff ℝ ∞ (hookHeight G c j) :=
  ContDiff.add (by unfold hookOrdinate; fun_prop) (contDiff_const.mul (contDiff_hookDepth G j))

/-- The derivative of the height along a hook. -/
theorem deriv_hookHeight (j : ℕ) :
    deriv (hookHeight G c j) = fun s =>
      4 * (upperLevel G - stagger G j) * (2 * s - 1) + c * deriv (hookDepth G j) s :=
  funext fun s => ((hasDerivAt_hookOrdinate G j s).add
    (((contDiff_hookDepth G j).differentiable (by simp) s).hasDerivAt.const_mul c)).deriv.trans
      (by ring)

/-- For a small tilt the height along a hook is strictly convex. -/
theorem IsSmallTilt.strictMonoOn_deriv_hookHeight (hc : IsSmallTilt G c) (j : Fin G) :
    StrictMonoOn (deriv (hookHeight G c j)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_infty_iff_deriv.1 (contDiff_hookHeight (j : ℕ))).2.continuous.continuousOn
    fun s hs => ?_
  have hd := ((contDiff_infty_iff_deriv.1 (contDiff_hookDepth G j)).2.differentiable (by simp)
    s).hasDerivAt
  have h1 : HasDerivAt (fun u : ℝ => 4 * (upperLevel G - stagger G j) * (2 * u - 1))
      (8 * (upperLevel G - stagger G j)) s := by
    refine ((((hasDerivAt_id' s).const_mul 2).sub_const 1).const_mul _).congr_deriv ?_
    ring
  rw [deriv_hookHeight, (h1.fun_add (hd.const_mul c)).deriv]
  nlinarith [hc.bend j s (interior_subset hs), (stagger_mem G j).2, hc.pos,
    neg_abs_le (deriv (deriv (hookDepth G j)) s)]

/-- Where the height along a hook does not follow the ordinate it is within a quarter of the
width of its bottom of the middle. -/
theorem IsSmallTilt.abs_lt_of_deriv_eq_zero (hc : IsSmallTilt G c) (j : Fin G) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : deriv (hookHeight G c j) s = 0) :
    |2 * s - 1| < hookWidth G / 4 := by
  rw [deriv_hookHeight] at h
  have hY := four_le_upperLevel G
  have hst := (stagger_mem G j).2
  have h1 : |4 * (upperLevel G - stagger G j) * (2 * s - 1)| <
      (upperLevel G - 1) * hookWidth G := by
    rw [show 4 * (upperLevel G - stagger G j) * (2 * s - 1) = -(c * deriv (hookDepth G j) s) by
      simp only at h; linarith, abs_neg, abs_mul, abs_of_pos hc.pos]
    exact hc.slide j s hs
  rw [abs_mul, abs_of_pos (show 0 < 4 * (upperLevel G - stagger G j) by linarith)] at h1
  nlinarith [abs_nonneg (2 * s - 1), hookWidth_pos G]

/-- The bottom of a hook is narrow. -/
theorem hookWidth_le : hookWidth G ≤ 1 / 4 := by
  unfold hookWidth
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) G]

/-- For a small tilt a hook has one lowest point, near its middle. -/
theorem exists_hookBottom (hc : IsSmallTilt G c) (j : Fin G) :
    ∃ m ∈ Ioo (0 : ℝ) 1, |2 * m - 1| < hookWidth G / 4 ∧
      deriv (hookHeight G c j) m = 0 ∧
      StrictAntiOn (hookHeight G c j) (Icc 0 m) ∧ StrictMonoOn (hookHeight G c j) (Icc m 1) := by
  have hY := four_le_upperLevel G
  have hst := (stagger_mem G j).2
  have hw := hookWidth_pos G
  have hw' := hookWidth_le (G := G)
  have h0 : deriv (hookHeight G c j) 0 < 0 := by
    simp only [deriv_hookHeight]
    nlinarith [hc.slide j 0 (left_mem_Icc.2 zero_le_one), hc.pos,
      le_abs_self (deriv (hookDepth G j) 0)]
  have h1 : 0 < deriv (hookHeight G c j) 1 := by
    simp only [deriv_hookHeight]
    nlinarith [hc.slide j 1 (right_mem_Icc.2 zero_le_one), hc.pos,
      neg_abs_le (deriv (hookDepth G j) 1)]
  have hcont := (contDiff_infty_iff_deriv.1 (contDiff_hookHeight (G := G) (c := c) (j : ℕ))).2
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Ioo (zero_le_one (α := ℝ))
    hcont.continuous.continuousOn ⟨h0, h1⟩
  have hmI := Ioo_subset_Icc_self hm
  have hd := hc.strictMonoOn_deriv_hookHeight j
  refine ⟨m, hm, hc.abs_lt_of_deriv_eq_zero j hmI hm0, hm0, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (contDiff_hookHeight (j : ℕ)).continuous.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    exact hm0 ▸ hd ⟨hs.1.le, hs.2.le.trans hm.2.le⟩ hmI hs.2
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (contDiff_hookHeight (j : ℕ)).continuous.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    exact hm0 ▸ hd hmI ⟨hm.1.le.trans hs.1.le, hs.2.le⟩ hs.1

end SkeinStructure.GraphBasis.Pairing

end
