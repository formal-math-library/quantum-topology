/-
The circles along which the two-handles of a balanced diagram are attached.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Side

/-!
# The attaching circles

A handle about a saddle meets the top in its two ends, and the trajectories from a point of it reach
the top or, if the point is in the middle disc, run into the saddle.  So the middle disc is bounded
by the circle of the points whose trajectories run into the saddle.

## Main results

* `Checks.Handles.IsHandles.top_iff`: the ends of the handles are at the top.
* `Checks.Handles.IsHandles.runsInto_iff`: the middle discs.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}
  {c : Fin d → Plane × ℝ → M} {r : ℝ} {τ : M → ℝ} {h : Fin d → Plane × ℝ → M}

/-- A point runs into the same point as those that it reaches. -/
theorem IsClimb.runsInto_iff_of_reaches (h : IsClimb u g) {x y p : M} {t : ℝ}
    (hxy : CurveReaches u x t y) : RunsInto u x p ↔ RunsInto u y p := by
  have key : ∀ {x y t}, CurveReaches u x t y → RunsInto u y p → RunsInto u x p := by
    rintro x _ t hxy ⟨c, hc, rfl, hlim⟩
    refine h.runsInto_of_tendsto (y := fun r => c (-t + r)) ?_
      (hlim.comp (tendsto_atTop_add_const_left _ (-t) tendsto_id))
    filter_upwards [eventually_ge_atTop t] with r hr
    have h1 := hxy.trans h.smooth (CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici
      (mem_Ici.2 (by linarith : 0 ≤ -t + r)))
    rwa [sub_zero, add_neg_cancel_left] at h1
  exact ⟨key hxy.symm, key hxy⟩

/-- A point that reaches the top does not run into another point. -/
theorem IsClimb.not_runsInto (h : IsClimb u g) {x y p : M} {t : ℝ} (ht : 0 ≤ t) (hy : g y = 1)
    (hxy : CurveReaches u x t y) : ¬ RunsInto u x p := by
  rintro ⟨c, hc, rfl, -⟩
  have h1 := CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici
    (mem_Ici.2 (by linarith : 0 ≤ t + 1))
  rw [sub_zero] at h1
  exact h.top hy (by linarith : 0 < t + 1 - t) (curveReaches_between h.smooth hxy h1)

/-- A point runs into at most one point. -/
theorem IsClimb.runsInto_unique (h : IsClimb u g) {x p q : M} (hp : RunsInto u x p)
    (hq : RunsInto u x q) : p = q := by
  obtain ⟨c, hc, rfl, hlim⟩ := hp
  obtain ⟨c', hc', h0, hlim'⟩ := hq
  refine tendsto_nhds_unique (hlim.congr' ?_) hlim'
  filter_upwards [eventually_ge_atTop 0] with r hr
  have h1 := CurveReaches.of_curve hc' ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)
  rw [h0] at h1
  exact (CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)).eq h.smooth h1

namespace IsHandles

variable (hs : IsSide u g b) (hH : IsHandles u g b c r τ h)

include hH

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The points from which the handles are reached are in boxes. -/
theorem exit_mem_box {v : Plane} {σ l : ℝ} (hv : ‖v‖ ≤ 1) (hσ : |σ| = 1) (hl : l ∈ Icc (0 : ℝ) 1) :
    ((r * (1 + l) / 2) • v, σ) ∈ box :=
  ⟨(norm_exit_le hH.radius.1.le hv hl).trans (hH.radius.2.trans one_le_two),
    hσ.le.trans one_le_two⟩

include hs

/-- **The ends of the handles** are at the top. -/
theorem top_iff {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) : g (h j p) = 1 ↔ |p.2| = 1 := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  obtain ⟨v, s⟩ := p
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩
  · rw [hH.low j v s hp.1 h1]
    refine iff_of_false (fun e => ?_) (h1.trans_lt (by norm_num)).ne
    have h2 := hs.abs_lt _ (hH.mem_interior j ((r / 2) • v, 2 * s) ⟨?_, ?_⟩)
    · rw [e, abs_one] at h2
      exact lt_irrefl _ h2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      nlinarith [show ‖v‖ ≤ 1 from hp.1, norm_nonneg v]
    · rw [abs_mul, abs_two]
      linarith
  · obtain rfl : s = _ := e
    have hl' := Ioc_subset_Icc_self hl
    obtain ⟨hτ, y, hy, hxy⟩ := hH.top j _ σ hσ (norm_exit_le hr0.le hp.1 hl')
    have h3 := hH.high j v σ l hp.1 hσ hl'
    have h4 : |σ * (1 + l) / 2| = (1 + l) / 2 := by
      rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [hl'.1]), abs_two]
    dsimp only
    rw [h4]
    rcases hl.2.eq_or_lt with rfl | hlt
    · rw [one_mul] at h3
      rw [h3.eq hs.smooth hxy, hy]
      norm_num
    · exact iff_of_false (fun e => hs.top e (by nlinarith) (curveReaches_between hs.smooth h3 hxy))
        (by linarith)

/-- The handles without their ends are in the interior. -/
theorem handle_mem_interior {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) (hp1 : |p.2| ≠ 1) :
    h j p ∈ (𝓡∂ 3).interior M := by
  have hlt : |g (h j p)| < 1 := (hs.abs_le _).lt_of_ne fun e => hp1 <| (hH.top_iff hs hp).1 <| by
    rwa [abs_of_pos (hH.handle_pos hs hp)] at e
  obtain ⟨hr0, hr1⟩ := hH.radius
  obtain ⟨v, s⟩ := p
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩
  · rw [hH.low j v s hp.1 h1]
    refine hH.mem_interior j _ ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      nlinarith [show ‖v‖ ≤ 1 from hp.1, norm_nonneg v]
    · rw [abs_mul, abs_two]
      linarith
  · obtain rfl : s = _ := e
    have hl' := Ioc_subset_Icc_self hl
    have h2 := hH.mem_interior j _ (exit_mem_box hH hp.1 hσ hl')
    exact (hs.interior_iff _ _ _ (hH.high j v σ l hp.1 hσ hl') (hs.abs_lt _ h2) hlt).1 h2

/-- Off the middle disc the trajectories reach the top. -/
theorem reaches_top {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) (hp0 : p.2 ≠ 0) :
    ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u (h j p) t y := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  obtain ⟨v, s⟩ := p
  rcases abs_le_half_or hp.2 with h1 | ⟨σ, l, hσ, hl, e⟩
  · have hs0 : 0 < 2 * |s| := mul_pos two_pos (abs_pos.2 hp0)
    have ht : 0 ≤ -Real.log (2 * |s|) := neg_nonneg.2 (Real.log_nonpos hs0.le (by linarith))
    have e1 : Real.exp (-Real.log (2 * |s|)) = (2 * |s|)⁻¹ := by rw [Real.exp_neg, Real.exp_log hs0]
    have hv : ‖(r / 2) • v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      nlinarith [show ‖v‖ ≤ 1 from hp.1, norm_nonneg v]
    have hσ : |(2 * |s|)⁻¹ * (2 * s)| = 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hs0, abs_mul, abs_two, inv_mul_cancel₀ hs0.ne']
    have hζ : ‖(2 * |s|) • (r / 2) • v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hv
    have h2 := hH.reaches j ((r / 2) • v, 2 * s) (-Real.log (2 * |s|))
      ⟨hv.trans (hr1.trans one_le_two), by rw [abs_mul, abs_two]; linarith⟩ (by
        rw [neg_neg, Real.exp_log hs0, e1]
        exact ⟨hζ.trans (hr1.trans one_le_two), hσ.le.trans one_le_two⟩)
    rw [neg_neg, Real.exp_log hs0, e1] at h2
    obtain ⟨hτ, y, hy, hxy⟩ := hH.top j _ _ hσ hζ
    rw [hH.low j v s hp.1 h1]
    exact ⟨_, y, add_nonneg ht hτ.le, hy, h2.trans hs.smooth hxy⟩
  · obtain rfl : s = _ := e
    have hl' := Ioc_subset_Icc_self hl
    obtain ⟨hτ, y, hy, hxy⟩ := hH.top j _ σ hσ (norm_exit_le hr0.le hp.1 hl')
    exact ⟨_, y, sub_nonneg.2 (mul_le_of_le_one_left hτ.le hl.2), hy,
      curveReaches_between hs.smooth (hH.high j v σ l hp.1 hσ hl') hxy⟩

/-- **The middle disc** of a handle consists of the points that run into the saddle. -/
theorem runsInto_iff {j k : Fin d} {p : Plane × ℝ} (hp : p ∈ solid) :
    RunsInto u (h j p) (b k) ↔ j = k ∧ p.2 = 0 := by
  obtain ⟨hr0, hr1⟩ := hH.radius
  have key : ∀ v : Plane, ‖v‖ ≤ 1 → RunsInto u (h j (v, 0)) (b j) := fun v hv => by
    rw [hH.low j v 0 hv (by simp), mul_zero]
    have hv' : ‖(r / 2) • v‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      nlinarith [norm_nonneg v]
    refine hs.runsInto_of_tendsto (y := fun t => c j (Real.exp (-t) • (r / 2) • v, 0)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 := hH.reaches j ((r / 2) • v, 0) t ⟨hv', by simp⟩ ⟨?_, by simp⟩
      · simpa using h1
      · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (by linarith))).trans hv'
    · rw [← hH.zero j]
      refine (hH.continuousAt j 0 (by simp [box])).tendsto.comp
        (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const ((r / 2) • v)
  refine ⟨fun h1 => ?_, ?_⟩
  · by_cases h0 : p.2 = 0
    · refine ⟨?_, h0⟩
      obtain ⟨v, s⟩ := p
      obtain rfl : s = 0 := h0
      exact hs.injective (hs.runsInto_unique (key v hp.1) h1)
    · obtain ⟨t, y, ht, hy, hxy⟩ := hH.reaches_top hs hp h0
      exact absurd h1 (hs.not_runsInto ht hy hxy)
  · rintro ⟨rfl, h0⟩
    obtain ⟨v, s⟩ := p
    obtain rfl : s = 0 := h0
    exact key v hp.1

end IsHandles

end Checks.Handles

end
