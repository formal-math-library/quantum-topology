/-
The values of a function near a closed orbit in another chart.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Values in another chart

Let some functions be given far out on the cylinder over a closed orbit that tend to zero with their
derivatives. Their graphs meet the planes across the cylinder in another chart at one point each,
and the differences of these points are nearly those of the values.

## Main definitions

* `EmbeddedContact.Ends.foot τ x w`: the coordinates on the cylinder after a change of coordinates.

## Main results

* `EmbeddedContact.Ends.IsTransition.exists_values`
-/

open Complex Filter Function Manifold3 Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- **Zeros** of maps close to the identity that depend on a parameter. -/
theorem exists_continuousOn_zero {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set X} {H : X → E → E} {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ w, ‖w‖ ≤ η → ContinuousOn (H · w) U)
    (h : ∀ x ∈ U, ∀ w w', ‖w‖ ≤ η → ‖w'‖ ≤ η → ‖H x w - H x w' - (w - w')‖ ≤ ‖w - w'‖ / 2)
    (h0 : ∀ x ∈ U, ‖H x 0‖ ≤ η / 2) :
    ∃ z : X → E, ContinuousOn z U ∧ ∀ x ∈ U, ∀ w, ‖w‖ ≤ η ∧ H x w = 0 ↔ w = z x := by
  have h1 (x : X) (hx : x ∈ U) : ∃ z, ‖z‖ ≤ η ∧ H x z = 0 := by
    have h1 : ApproximatesLinearOn (H x) (ContinuousLinearMap.id ℝ E) (closedBall 0 η) (1 / 2) :=
      fun w hw w' hw' => (h x hx w w' (by simpa using hw) (by simpa using hw')).trans_eq
        (by push_cast; ring)
    have h2 := h1.surjOn_closedBall_of_nonlinearRightInverse
      ⟨id, 1, fun y => by simp, fun y => rfl⟩ hη subset_rfl
    obtain ⟨z, hz, hz0⟩ := h2 (a := 0) (by
      rw [mem_closedBall_comm, mem_closedBall_zero_iff]
      refine (h0 x hx).trans_eq ?_
      push_cast
      ring)
    exact ⟨z, mem_closedBall_zero_iff.1 hz, hz0⟩
  choose! z hz hz0 using h1
  have h2 (x : X) (hx : x ∈ U) (w : E) (hw : ‖w‖ ≤ η) : ‖z x - w‖ ≤ 2 * ‖H x w‖ := by
    have h2 := h x hx (z x) w (hz x hx) hw
    have h3 := norm_le_norm_add_norm_sub' (z x - w) (-H x w)
    rw [norm_neg] at h3
    rw [hz0 x hx, zero_sub, norm_sub_rev] at h2
    linarith
  refine ⟨z, fun x hx => ?_, fun x hx w => ⟨fun ⟨hw, hw0⟩ => ?_, ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun x' hx' => h2 x' hx' (z x) (hz x hx)) ?_)
    simpa [hz0 x hx] using ((hc (z x) (hz x hx) x hx).norm.const_mul 2).tendsto
  · have h3 := h2 x hx w hw
    rw [hw0, norm_zero, mul_zero, norm_sub_rev] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  · rintro rfl
    exact ⟨hz x hx, hz0 x hx⟩

/-- The height and the angle in one chart of the point over `x` with the coordinate `w` in the
other. -/
def foot (τ : ℝ × ℂ → ℝ × ℝ × ℂ) (x : ℝ × ℝ) (w : ℂ) : ℝ × ℝ :=
  (x.1 + (τ (x.2, w)).1, (τ (x.2, w)).2.1)

variable {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {δ c : ℝ} {G : ℝ → ℂ}
  {τ : ℝ × ℂ → ℝ × ℝ × ℂ}

namespace IsTransition

variable (h : IsTransition K K' δ c G τ)
include h

/-- The differential of the change of coordinates is periodic. -/
theorem fderiv_add_one {q : ℝ × ℂ} (hq : ‖q.2‖ < δ) : fderiv ℝ τ (q + (1, 0)) = fderiv ℝ τ q := by
  rw [← fderiv_comp_add_right]
  have h1 : (fun q => τ (q + (1, 0))) =ᶠ[𝓝 q] fun q => τ q + (0, 1, 0) := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq] with q hq
    exact h.map_add_one q hq
  rw [h1.fderiv_eq, fderiv_add_const]

/-- **Taylor's formula** for the change of coordinates, uniformly in the angle. -/
theorem exists_norm_sub_le (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η < δ ∧ ∀ t w w',
    ‖w‖ ≤ η → ‖w'‖ ≤ η → ‖τ (t, w) - τ (t, w') - fderiv ℝ τ (t, 0) (0, w - w')‖ ≤ ε * ‖w - w'‖ := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t : ℝ, ‖w‖ < δ → ‖fderiv ℝ τ (t, w) - fderiv ℝ τ (t, 0)‖ ≤ ε := by
    refine eventually_forall_of_periodic (fun t => ?_) fun w t => ?_
    · have h1 : ContinuousAt (fderiv ℝ τ) (t, 0) :=
        (h.contDiffAt (t, 0) (by simpa using hδ)).continuousAt_fderiv (by simp)
      have h2 : ContinuousAt
          (fun x : ℂ × ℝ => fderiv ℝ τ (x.2, x.1) - fderiv ℝ τ (x.2, 0)) (0, t) :=
        (h1.comp (f := fun x : ℂ × ℝ => (x.2, x.1)) (by fun_prop)).sub
          (h1.comp (f := fun x : ℂ × ℝ => (x.2, (0 : ℂ))) (by fun_prop))
      filter_upwards [h2.norm.eventually_lt_const (by simpa using hε)] with x hx _ using hx.le
    · refine propext (forall_congr' fun hw => ?_)
      have h2 {w : ℂ} (hw : ‖w‖ < δ) : fderiv ℝ τ (t + 1, w) = fderiv ℝ τ (t, w) := by
        simpa using h.fderiv_add_one (q := (t, w)) hw
      rw [h2 hw, h2 (by simpa using hδ)]
  obtain ⟨η, hη, h1⟩ := eventually_nhds_iff_ball.1 h1
  refine ⟨min η δ / 2, by positivity, by linarith [min_le_right η δ], fun t w w' hw hw' => ?_⟩
  have h2 (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (min η δ / 2)) : ‖w‖ < η ∧ ‖w‖ < δ := by
    rw [← lt_min_iff]
    have := lt_min hη hδ
    linarith [mem_closedBall_zero_iff.1 hw]
  have h3 := (convex_closedBall (0 : ℂ) (min η δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun w => τ (t, w)) (f' := fun w => (fderiv ℝ τ (t, w)).comp (.inr ℝ ℝ ℂ))
    (φ := (fderiv ℝ τ (t, 0)).comp (.inr ℝ ℝ ℂ)) (C := ε) (fun w hw => ?_) (fun w hw => ?_)
    (mem_closedBall_zero_iff.2 hw') (mem_closedBall_zero_iff.2 hw)
  · exact h3
  · exact ((h.contDiffAt (t, w) (h2 w hw).2).differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right t w) |>.hasFDerivWithinAt
  · rw [← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)).trans
        (h1 w (mem_ball_zero_iff.2 (h2 w hw).1) t (h2 w hw).2))

/-- The differential along the orbit is a loop. -/
theorem continuous_fderiv (hδ : 0 < δ) :
    Continuous (fun t : ℝ => fderiv ℝ τ (t, 0)) ∧
      Function.Periodic (fun t : ℝ => fderiv ℝ τ (t, 0)) 1 := by
  refine ⟨continuous_iff_continuousAt.2 fun t =>
    ((h.contDiffAt (t, 0) (by simpa using hδ)).continuousAt_fderiv (by simp)).comp
      (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop), fun t => ?_⟩
  simpa using h.fderiv_add_one (q := (t, 0)) (by simpa using hδ)

/-- The factor is a loop. -/
theorem continuous_factor (hδ : 0 < δ) : Continuous G ∧ Function.Periodic G 1 := by
  have h1 (t : ℝ) : (fderiv ℝ τ (t, 0) (0, 1)).2.2 = G t := by simp [h.fderiv_zero]
  obtain ⟨h2, h3⟩ := h.continuous_fderiv hδ
  refine ⟨((h2.clm_apply continuous_const).snd.snd).congr h1, fun t => ?_⟩
  rw [← h1, ← h1]
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ => (L (0, 1)).2.2) (h3 t)

/-- **The values in the coordinates of another chart.** -/
theorem exists_values (hδ : 0 < δ) {n : ℕ} {f : Fin n → ℝ × ℝ → ℂ} {S r : ℝ} (hr : 0 < r)
    (hf : ∀ i, DifferentiableOn ℝ (f i) {x | S < x.1})
    (hf0 : ∀ i, Tendsto (f i) (comap Prod.fst atTop) (𝓝 0))
    (hf' : ∀ i, Tendsto (fderiv ℝ (f i)) (comap Prod.fst atTop) (𝓝 0)) :
    ∃ (η S' : ℝ) (z : Fin n → ℝ × ℝ → ℂ), 0 < η ∧ η < min δ r ∧
      (∀ i, ContinuousOn (z i) {x | S' < x.1}) ∧ ∀ x : ℝ × ℝ, S' < x.1 →
        (∀ w, ‖w‖ ≤ η → S < (foot τ x w).1) ∧
        (∀ w i, ‖w‖ ≤ η ∧ (τ (x.2, w)).2.2 = f i (foot τ x w) ↔ w = z i x) ∧
        ∀ i j, ‖(G x.2)⁻¹ * (f i (foot τ x (z j x)) - f j (foot τ x (z j x))) -
          (z i x - z j x)‖ ≤ ‖z i x - z j x‖ / 2 := by
  obtain ⟨hG, hGp⟩ := h.continuous_factor hδ
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic (hG.inv₀ h.ne_zero)
    fun t => congrArg (fun z : ℂ => z⁻¹) (hGp t)
  obtain ⟨L, hL⟩ := exists_norm_le_of_periodic (h.continuous_fderiv hδ).1 (h.continuous_fderiv hδ).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨η₁, hη₁, hη₁δ, h1⟩ := h.exists_norm_sub_le hδ (ε := (4 * (M + 1))⁻¹) (by positivity)
  obtain ⟨η, hη, hηη, hηr⟩ : ∃ η > 0, η ≤ η₁ ∧ η < r :=
    ⟨min η₁ (r / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  have h2 : ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∀ i,
      ‖f i x‖ ≤ η * (4 * (M + 1))⁻¹ ∧ ‖fderiv ℝ (f i) x‖ ≤ (4 * (M + 1) * (L + 1))⁻¹ := by
    refine eventually_all.2 fun i => ((hf0 i).norm.eventually_le_const ?_).and
      ((hf' i).norm.eventually_le_const ?_) <;> rw [norm_zero] <;> positivity
  obtain ⟨S₁, h2⟩ := eventually_comap_fst.1 h2
  have h3 (t : ℝ) (w w' : ℂ) (hw : ‖w‖ ≤ η) (hw' : ‖w'‖ ≤ η) :
      ‖τ (t, w) - τ (t, w')‖ ≤ (L + 1) * ‖w - w'‖ := by
    have h3 := h1 t w w' (hw.trans hηη) (hw'.trans hηη)
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ (hL t) (0, w - w')
    have h5 := norm_le_norm_add_norm_sub' (τ (t, w) - τ (t, w')) (fderiv ℝ τ (t, 0) (0, w - w'))
    have h6 : (4 * (M + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h8 : ‖((0, w - w') : ℝ × ℂ)‖ = ‖w - w'‖ := by simp [Prod.norm_def]
    rw [h8] at h4
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (w - w'))
    linarith
  have h4 (x : ℝ × ℝ) (w : ℂ) (hw : ‖w‖ ≤ η) (hx : max S S₁ + (L + 1) * η < x.1) :
      max S S₁ < (foot τ x w).1 := by
    have h4 := (norm_fst_le _).trans (h3 x.2 w 0 hw (by simpa using hη.le))
    rw [h.map_zero, sub_zero, Prod.fst_sub, sub_zero, Real.norm_eq_abs] at h4
    have h5 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ L + 1)
    change _ < x.1 + (τ (x.2, w)).1
    linarith [(abs_le.1 h4).1]
  have h5 (i : Fin n) (p p' : ℝ × ℝ) (hp : max S S₁ < p.1) (hp' : max S S₁ < p'.1) :
      ‖f i p - f i p'‖ ≤ (4 * (M + 1) * (L + 1))⁻¹ * ‖p - p'‖ := by
    have hc := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear (max S S₁)
    refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun p hp => ?_)
      (fun p hp => (h2 p ((le_max_right _ _).trans_lt hp) i).2) hp' hp
    exact (hf i).differentiableAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      ((le_max_left _ _).trans_lt hp : S < p.1))
  let H (i : Fin n) (x : ℝ × ℝ) (w : ℂ) : ℂ :=
    (G x.2)⁻¹ * ((τ (x.2, w)).2.2 - f i (foot τ x w))
  have h6 (i : Fin n) (x : ℝ × ℝ) (hx : max S S₁ + (L + 1) * η < x.1) (w w' : ℂ) (hw : ‖w‖ ≤ η)
      (hw' : ‖w'‖ ≤ η) : ‖H i x w - H i x w' - (w - w')‖ ≤ ‖w - w'‖ / 2 := by
    have h6 := (norm_snd_le _).trans ((norm_snd_le _).trans
      (h1 x.2 w w' (hw.trans hηη) (hw'.trans hηη)))
    have h7 := h5 i _ _ (h4 x w hw hx) (h4 x w' hw' hx)
    have h8 : ‖foot τ x w - foot τ x w'‖ ≤ (L + 1) * ‖w - w'‖ := by
      refine le_trans ?_ (h3 x.2 w w' hw hw')
      simp only [foot, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, add_sub_add_left_eq_sub]
      exact max_le_max le_rfl (le_max_left _ _)
    have h9 : H i x w - H i x w' - (w - w') =
        (G x.2)⁻¹ * ((τ (x.2, w) - τ (x.2, w') - fderiv ℝ τ (x.2, 0) (0, w - w')).2.2 -
          (f i (foot τ x w) - f i (foot τ x w'))) := by
      have := h.ne_zero x.2
      simp only [H, Prod.snd_sub, h.fderiv_zero]
      field_simp
      ring
    rw [h9, norm_mul]
    have h10 := (norm_sub_le _ _).trans (add_le_add h6 (h7.trans (mul_le_mul_of_nonneg_left h8
      (by positivity))))
    refine (mul_le_mul (hM x.2) h10 (norm_nonneg _) hM0).trans ?_
    have h11 : M * ((4 * (M + 1))⁻¹ * ‖w - w'‖ +
        (4 * (M + 1) * (L + 1))⁻¹ * ((L + 1) * ‖w - w'‖)) = M / (M + 1) * (‖w - w'‖ / 2) := by
      field_simp
      ring
    rw [h11]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h7 (i : Fin n) : ∃ z : ℝ × ℝ → ℂ, ContinuousOn z {x | max S S₁ + (L + 1) * η < x.1} ∧
      ∀ x : ℝ × ℝ, max S S₁ + (L + 1) * η < x.1 → ∀ w, ‖w‖ ≤ η ∧ H i x w = 0 ↔ w = z x := by
    refine exists_continuousOn_zero hη.le (fun w hw x hx => ContinuousAt.continuousWithinAt ?_)
      (h6 i) fun x hx => ?_
    · have h7 : ContinuousAt (fun x : ℝ × ℝ => τ (x.2, w)) x :=
        (h.contDiffAt (x.2, w) ((hw.trans hηη).trans_lt hη₁δ)).continuousAt.comp
          (f := fun x : ℝ × ℝ => (x.2, w)) (by fun_prop)
      have h8 : ContinuousAt (fun x : ℝ × ℝ => foot τ x w) x :=
        (continuousAt_fst.add h7.fst).prodMk h7.snd.fst
      refine ((hG.inv₀ h.ne_zero).continuousAt.comp continuousAt_snd).mul (h7.snd.snd.sub ?_)
      exact ContinuousAt.comp (f := fun x => foot τ x w) ((hf i).differentiableAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds
          ((le_max_left _ _).trans_lt (h4 x w hw hx) : S < _))).continuousAt h8
    · have h7 := (h2 _ ((le_max_right _ _).trans_lt (h4 x 0 (by simpa using hη.le) hx)) i).1
      have h8 : H i x 0 = -((G x.2)⁻¹ * f i (foot τ x 0)) := by simp [H, h.map_zero]
      rw [h8, norm_neg, norm_mul]
      refine (mul_le_mul (hM x.2) h7 (norm_nonneg _) hM0).trans ?_
      have h9 : M * (η * (4 * (M + 1))⁻¹) = M / (M + 1) * (η / 4) := by
        field_simp
      rw [h9]
      exact (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2
        (by linarith))).trans (by linarith)
  choose z hzc hz using h7
  refine ⟨η, _, z, hη, lt_min (hηη.trans_lt hη₁δ) hηr, hzc, fun x hx => ⟨fun w hw => ?_,
    fun w i => ?_, fun i j => ?_⟩⟩
  · exact (le_max_left _ _).trans_lt (h4 x w hw hx)
  · rw [← hz i x hx]
    simp [H, h.ne_zero, sub_eq_zero]
  · have h7 := h6 i x hx (z i x) (z j x) ((hz i x hx _).2 rfl).1 ((hz j x hx _).2 rfl).1
    have h8 : (τ (x.2, z j x)).2.2 = f j (foot τ x (z j x)) := by
      simpa [H, h.ne_zero, sub_eq_zero] using ((hz j x hx _).2 rfl).2
    rw [((hz i x hx _).2 rfl).2, zero_sub, ← mul_neg, neg_sub, h8] at h7
    exact h7

end IsTransition

end EmbeddedContact.Ends
