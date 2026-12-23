/-
Profiles of pushes near the boundary points of a surface.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Chart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pushes near a boundary point

Every boundary point `b` of a surface with finitely many marked points has a push upwards in the
chart at `b` which moves all points near `b` that are not marked, and is conical at `b` if `b` is
marked.

## Main results

* `Export.BoundaryPush.exists_isProfile`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

/-- A bump function, times the distance to its centre or not, is Lipschitz and bounded. -/
theorem exists_lipschitz_bump {z : EuclideanSpace ℝ (Fin 2)} (β : ContDiffBump z) (cone : Bool) :
    ∃ L, 0 < L ∧ (∀ y y', |(if cone then ‖y - z‖ else 1) * β y -
      (if cone then ‖y' - z‖ else 1) * β y'| ≤ L * ‖y - y'‖) ∧
      ∀ y, (if cone then ‖y - z‖ else 1) * β y ≤ L := by
  obtain ⟨C, hC⟩ := β.contDiff (n := 1) |>.lipschitzWith_of_hasCompactSupport β.hasCompactSupport
    one_ne_zero
  have hC' : ∀ y y', |β y - β y'| ≤ C * ‖y - y'‖ := fun y y' => by
    have := hC.dist_le_mul y y'
    rwa [Real.dist_eq, dist_eq_norm] at this
  have h0 : ∀ y, β.rOut ≤ ‖y - z‖ → β y = 0 := fun y hy =>
    β.zero_of_le_dist (by rwa [dist_eq_norm])
  have hr := β.rOut_pos
  have hCn : (0 : ℝ) ≤ C := C.2
  refine ⟨1 + (1 + β.rOut) * C + β.rOut, by positivity, fun y y' => ?_, fun y => ?_⟩
  · have hn := norm_nonneg (y - y')
    have hCn' := mul_nonneg hCn hn
    have hRC := mul_nonneg hr.le hCn'
    have hRn := mul_nonneg hr.le hn
    cases cone
    · simp only [Bool.false_eq_true, if_false, one_mul]
      nlinarith [hC' y y']
    · simp only [if_true]
      rcases lt_or_ge ‖y' - z‖ β.rOut with h1 | h1
      · have e : ‖y - z‖ * β y - ‖y' - z‖ * β y' =
            (‖y - z‖ - ‖y' - z‖) * β y + ‖y' - z‖ * (β y - β y') := by ring
        have h2 : |‖y - z‖ - ‖y' - z‖| ≤ ‖y - y'‖ := by
          have := abs_norm_sub_norm_le (y - z) (y' - z)
          rwa [sub_sub_sub_cancel_right] at this
        have h3 : |(‖y - z‖ - ‖y' - z‖) * β y| ≤ ‖y - y'‖ := by
          rw [abs_mul, abs_of_nonneg β.nonneg]
          exact (mul_le_of_le_one_right (abs_nonneg _) β.le_one).trans h2
        have h4 : |‖y' - z‖ * (β y - β y')| ≤ β.rOut * (C * ‖y - y'‖) := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul h1.le (hC' y y') (abs_nonneg _) hr.le
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
        nlinarith
      · rcases lt_or_ge ‖y - z‖ β.rOut with h2 | h2
        · have e : ‖y - z‖ * β y - ‖y' - z‖ * β y' = ‖y - z‖ * (β y - β y') := by
            rw [h0 y' h1]
            ring
          rw [e, abs_mul, abs_of_nonneg (norm_nonneg _)]
          refine (mul_le_mul h2.le (hC' y y') (abs_nonneg _) hr.le).trans ?_
          nlinarith
        · rw [h0 y' h1, h0 y h2, mul_zero, mul_zero, sub_zero, abs_zero]
          positivity
  · cases cone
    · simp only [Bool.false_eq_true, if_false, one_mul]
      have := β.le_one (x := y)
      nlinarith [mul_nonneg (add_nonneg zero_le_one hr.le) hCn]
    · simp only [if_true]
      have h3 := mul_nonneg (add_nonneg zero_le_one hr.le) hCn
      rcases lt_or_ge ‖y - z‖ β.rOut with h2 | h2
      · have := mul_le_of_le_one_right (norm_nonneg (y - z)) (β.le_one (x := y))
        linarith
      · rw [h0 y h2, mul_zero]
        positivity

/-- The closed half disc of radius `r` around a point `z` of the horizontal line `y 0 = 0`. The
height of a point is its coordinate `0`, as in `EuclideanHalfSpace`. -/
def halfBall (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall z r ∩ {y | 0 ≤ y 0}

theorem isCompact_halfBall (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : IsCompact (halfBall z r) :=
  (isCompact_closedBall z r).inter_right (isClosed_le continuous_const (by fun_prop))

/-- The points below a point of a half disc are in the half disc. -/
theorem sub_mem_halfBall {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 = 0) {r : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ halfBall z r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    y - (s * y 0) • up ∈ halfBall z r := by
  have hy0 : 0 ≤ y 0 := hy.2
  have h2 : (y - (s * y 0) • up) 0 = (1 - s) * y 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    ring
  have h3 : (y - (s * y 0) • up) 1 = y 1 := by simp
  refine ⟨?_, ?_⟩
  · have h1 := hy.1
    rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two] at h1 ⊢
    refine (Real.sqrt_le_sqrt (add_le_add ?_ (le_of_eq (by rw [h3])))).trans h1
    rw [h2, hz, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, sq_abs, sq_abs, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))
  · show 0 ≤ (y - (s * y 0) • up) 0
    rw [h2]
    exact mul_nonneg (by linarith [hs.2]) hy0

/-- A small function of the plane, positive near `z` and supported near `z`, which is smooth or, if
`cone` is set, is a multiple of the distance to `z` near `z` and smooth elsewhere. -/
theorem exists_profile (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (cone : Bool) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ y, 0 ≤ χ y) ∧
      (∀ y y', |χ y - χ y'| ≤ 1 / 2 * ‖y - y'‖) ∧ (∀ y, r / 2 ≤ ‖y - z‖ → χ y = 0) ∧
      (∀ y, χ y ≤ r / 2) ∧ (∀ y, (cone = true → y ≠ z) → ContDiffAt ℝ ∞ χ y) ∧
      (cone = true → ∃ κ, 0 < κ ∧ ∀ᶠ y in 𝓝 z, χ y = κ * ‖y - z‖) ∧
      ∀ y, ‖y - z‖ < r / 4 → (cone = true → y ≠ z) → 0 < χ y := by
  set β : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩ with hβ
  have hβ0 : ∀ y, r / 2 ≤ ‖y - z‖ → β y = 0 := fun y hy =>
    β.zero_of_le_dist (by rwa [dist_eq_norm])
  have hβ1 : ∀ y, ‖y - z‖ ≤ r / 4 → β y = 1 := fun y hy =>
    β.one_of_mem_closedBall (by rwa [mem_closedBall, dist_eq_norm])
  obtain ⟨L, hL, hLip, hbd⟩ := exists_lipschitz_bump β cone
  set ε : ℝ := min (1 / (2 * L)) (r / (2 * L)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεL : ε * L ≤ 1 / 2 := by
    calc ε * L ≤ 1 / (2 * L) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
      _ = 1 / 2 := by field_simp
  have hεr : ε * L ≤ r / 2 := by
    calc ε * L ≤ r / (2 * L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      _ = r / 2 := by field_simp
  refine ⟨fun y => ε * ((if cone then ‖y - z‖ else 1) * β y), fun y => ?_, fun y y' => ?_,
    fun y hy => ?_, fun y => ?_, fun y hy => ?_, fun hc => ⟨ε, hε0, ?_⟩, fun y hy hyz => ?_⟩
  · exact mul_nonneg hε0.le (mul_nonneg (by split_ifs <;> positivity) β.nonneg)
  · rw [← mul_sub, abs_mul, abs_of_pos hε0]
    refine (mul_le_mul_of_nonneg_left (hLip y y') hε0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεL (norm_nonneg _)
  · show ε * ((if cone then ‖y - z‖ else 1) * β y) = 0
    rw [hβ0 y hy, mul_zero, mul_zero]
  · exact (mul_le_mul_of_nonneg_left (hbd y) hε0.le).trans hεr
  · refine contDiffAt_const.mul (ContDiffAt.mul ?_ β.contDiffAt)
    cases cone
    · simp only [Bool.false_eq_true, if_false]
      exact contDiffAt_const
    · simp only [if_true]
      exact (contDiffAt_norm ℝ (sub_ne_zero.2 (hy rfl))).comp y (contDiffAt_id.sub contDiffAt_const)
  · have h1 : ∀ᶠ y in 𝓝 z, ‖y - z‖ < r / 4 := by
      filter_upwards [ball_mem_nhds z (show 0 < r / 4 by positivity)] with y hy
      rwa [← dist_eq_norm]
    refine h1.mono fun y hy => ?_
    simp only [hc, if_true, hβ1 y hy.le, mul_one]
  · show 0 < ε * ((if cone then ‖y - z‖ else 1) * β y)
    rw [hβ1 y hy.le, mul_one]
    refine mul_pos hε0 ?_
    cases cone
    · exact one_pos
    · exact norm_pos_iff.2 (sub_ne_zero.2 (hyz rfl))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T1Space S]

/-- Near a boundary point the chart contains a half disc without other marked points. -/
theorem exists_halfBall {M : Set S} (hM : M.Finite) {b : S} (hb : (𝓡∂ 2).IsBoundaryPoint b) :
    extChartAt (𝓡∂ 2) b b 0 = 0 ∧ ∃ r > 0, ∀ y ∈ halfBall (extChartAt (𝓡∂ 2) b b) r,
      y ∈ (extChartAt (𝓡∂ 2) b).target ∧
        ((extChartAt (𝓡∂ 2) b).symm y ∈ M → (extChartAt (𝓡∂ 2) b).symm y = b) := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h3 : 0 ≤ extChartAt (𝓡∂ 2) b b 0 := (chartAt (EuclideanHalfSpace 2) b b).2
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((Manifold.isInteriorPoint_iff_pos _ (mem_chart_source _ _)).2 (h3.lt_of_ne' h)) hb
  · have h1 : (extChartAt (𝓡∂ 2) b).target ∩ (extChartAt (𝓡∂ 2) b).symm ⁻¹' (M \ {b})ᶜ ∈
        𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) b b) := by
      refine inter_mem (extChartAt_target_mem_nhdsWithin b) (mem_nhdsWithin_of_mem_nhds ?_)
      refine (continuousAt_extChartAt_symm (I := 𝓡∂ 2) b).preimage_mem_nhds ?_
      refine (hM.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds ?_
      rw [extChartAt_to_inv]
      simp
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    have h3 := h2 ⟨closedBall_subset_ball (half_lt_self hε) hy.1, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hy.2⟩
    exact ⟨h3.1, fun hyM => by_contra fun hyb => h3.2 ⟨hyM, hyb⟩⟩

open Classical in
/-- **The push near a boundary point.** -/
theorem exists_isProfile {M : Set S} (hM : M.Finite) {b : S} (hb : (𝓡∂ 2).IsBoundaryPoint b) :
    ∃ K χ, IsProfile M b K χ ∧
      (b ∈ M → ∃ κ, 0 < κ ∧ ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ 2) b b),
        χ y = κ * ‖y - extChartAt (𝓡∂ 2) b b‖) ∧
      ∃ T ∈ 𝓝 b, ∀ x ∈ T, x ∉ M →
        x ∈ (extChartAt (𝓡∂ 2) b).source ∧ 0 < χ (extChartAt (𝓡∂ 2) b x) := by
  obtain ⟨hz0, r, hr, hrs⟩ := exists_halfBall hM hb
  have hsz : (extChartAt (𝓡∂ 2) b).symm (extChartAt (𝓡∂ 2) b b) = b := extChartAt_to_inv b
  obtain ⟨χ, hχ0, hχL, hχz, hχr, hχs, hχc, hχp⟩ :=
    exists_profile (extChartAt (𝓡∂ 2) b b) hr (decide (b ∈ M))
  have hnn : ∀ y ∈ (extChartAt (𝓡∂ 2) b).target, 0 ≤ y 0 := fun y hy => by
    have := extChartAt_target_subset_range b hy
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  refine ⟨halfBall (extChartAt (𝓡∂ 2) b b) r, χ, ⟨isCompact_halfBall _ _,
      fun y hy => (hrs y hy).1, hχ0, hχL, fun y hy hyK => ?_, fun y hy s hs => ?_,
      fun y hy s hs => sub_mem_halfBall hz0 hy hs, fun y hy hyM => hχs y fun h => ?_,
      fun y hy hyM => ?_⟩, fun hbM => hχc (by simpa using hbM), ?_⟩
  · refine hχz y (le_of_lt (lt_of_lt_of_le (half_lt_self hr) ?_))
    by_contra h
    exact hyK ⟨by rw [mem_closedBall, dist_eq_norm]; linarith, hnn y hy⟩
  · have h1 : 0 ≤ s * χ y := mul_nonneg hs.1 (hχ0 y)
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      rcases le_or_gt (r / 2) ‖y - extChartAt (𝓡∂ 2) b b‖ with h2 | h2
      · rw [hχz y h2, mul_zero, zero_smul, add_zero, ← dist_eq_norm]
        exact hy.1
      · have h3 : s * χ y ≤ r / 2 := (mul_le_of_le_one_left (hχ0 y) hs.2).trans (hχr y)
        have h4 : ‖(s * χ y) • up‖ = s * χ y := by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg h1]
        have h5 := norm_add_le (y - extChartAt (𝓡∂ 2) b b) ((s * χ y) • up)
        rw [add_sub_right_comm]
        linarith
    · show 0 ≤ (y + (s * χ y) • up) 0
      have h2 : (y + (s * χ y) • up) 0 = y 0 + s * χ y := by simp
      rw [h2]
      exact add_nonneg hy.2 h1
  · refine fun h1 => hyM ?_
    rw [h1, hsz]
    simpa using h
  · by_cases hyb : (extChartAt (𝓡∂ 2) b).symm y = b
    · have hyz : y = extChartAt (𝓡∂ 2) b b := by
        rw [← (extChartAt (𝓡∂ 2) b).right_inv hy, hyb]
      obtain ⟨κ, hκ, hev⟩ := hχc (by rw [hyb] at hyM; simpa using hyM)
      exact ⟨κ, hκ.le, fun _ => hyb, by rwa [hyz]⟩
    · have h1 : r < ‖y - extChartAt (𝓡∂ 2) b b‖ := by
        by_contra h
        exact hyb ((hrs y ⟨by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h, hnn y hy⟩).2 hyM)
      refine ⟨0, le_rfl, fun h => absurd rfl h, ?_⟩
      have h2 : Continuous fun y' : EuclideanSpace ℝ (Fin 2) => ‖y' - extChartAt (𝓡∂ 2) b b‖ := by
        fun_prop
      filter_upwards [h2.continuousAt.eventually (lt_mem_nhds h1)] with y' hy'
      rw [zero_mul, hχz y' (le_of_lt (lt_trans (half_lt_self hr) hy'))]
  · refine ⟨(extChartAt (𝓡∂ 2) b).source ∩
      extChartAt (𝓡∂ 2) b ⁻¹' ball (extChartAt (𝓡∂ 2) b b) (r / 4),
      inter_mem (extChartAt_source_mem_nhds b)
        ((continuousAt_extChartAt b).preimage_mem_nhds (ball_mem_nhds _ (by positivity))),
      fun x hx hxM => ⟨hx.1, hχp _ (by rw [← dist_eq_norm]; exact hx.2) fun h h1 => hxM ?_⟩⟩
    rw [← (extChartAt (𝓡∂ 2) b).left_inv hx.1, h1, hsz]
    simpa using h

end Export.BoundaryPush
