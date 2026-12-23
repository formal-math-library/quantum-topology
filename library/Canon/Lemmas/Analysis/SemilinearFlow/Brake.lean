/-
Angles which are driven to their limits at both ends.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmallAngle
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer

/-!
# Angles which are driven to their limits

A path from near `x` to near `x'` is rotated by angles which do not move while `|t| ≤ T` and are
driven to their limits late and early.

## Main definition

* `SemilinearFlow.brake J x x' T`: the path which gives the velocity of the angles.

## Main results

* `SemilinearFlow.isBddSmooth_brake`: its derivatives are bounded.
* `SemilinearFlow.IsCircleAction.exists_angle_brake`: the angles.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth isBddSmooth_of_eventually_const)
open Real (smoothTransition)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} (J : H →L[ℝ] H) (x x' : H) (T : ℝ)

/-- The path `J x'` late, `-J x` early and zero while `|t| ≤ T`. -/
def brake : ℝ →ᵇ H :=
  .ofNormedAddCommGroup
    (fun t => smoothTransition (t - T) • J x' - smoothTransition (-t - T) • J x)
    (by fun_prop) (‖J x'‖ + ‖J x‖) fun t => (norm_sub_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg _),
        Real.norm_of_nonneg (smoothTransition.nonneg _)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _))
        (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)))

theorem brake_apply (t : ℝ) : brake J x x' T t =
    smoothTransition (t - T) • J x' - smoothTransition (-t - T) • J x := rfl

/-- **The derivatives are bounded.** -/
theorem isBddSmooth_brake (j : ℕ) : IsBddSmooth j (brake J x x' T) := by
  have h1 := (isBddSmooth_of_eventually_const smoothTransition.contDiff
    (fun t ht => smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => smoothTransition.one_of_one_le ht.le) j).comp_sub_const T
  have h2 := (isBddSmooth_of_eventually_const (h := fun t => smoothTransition (-t))
    (smoothTransition.contDiff.comp contDiff_neg)
    (fun t ht => smoothTransition.one_of_one_le (by linarith))
    (fun t ht => smoothTransition.zero_of_nonpos (by linarith)) j).comp_sub_const (-T)
  have h3 := (h1.map ((ContinuousLinearMap.id ℝ ℝ).smulRight (J x'))).sub
    (h2.map ((ContinuousLinearMap.id ℝ ℝ).smulRight (J x)))
  convert h3 using 2 with t
  simp [brake_apply, sub_eq_add_neg, add_comm]

variable {J x x' T} {t : ℝ}

theorem brake_of_nonneg (hT : 0 ≤ T) (ht : 0 ≤ t) :
    brake J x x' T t = smoothTransition (|t| - T) • J x' := by
  rw [brake_apply, smoothTransition.zero_of_nonpos (by linarith : -t - T ≤ 0), zero_smul, sub_zero,
    abs_of_nonneg ht]

theorem brake_of_nonpos (hT : 0 ≤ T) (ht : t ≤ 0) :
    brake J x x' T t = -smoothTransition (|t| - T) • J x := by
  rw [brake_apply, smoothTransition.zero_of_nonpos (by linarith : t - T ≤ 0), zero_smul, zero_sub,
    abs_of_nonpos ht, neg_smul]

theorem brake_of_abs_le (ht : |t| ≤ T) : brake J x x' T t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [brake_apply, smoothTransition.zero_of_nonpos (by linarith : t - T ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : -t - T ≤ 0), zero_smul, zero_smul, sub_zero]

theorem brake_eventually_atTop : ∀ᶠ t in atTop, brake J x x' T t = J x' := by
  filter_upwards [eventually_ge_atTop (T + 1), eventually_ge_atTop (-T)] with t h1 h2
  rw [brake_apply, smoothTransition.one_of_one_le (by linarith : 1 ≤ t - T),
    smoothTransition.zero_of_nonpos (by linarith : -t - T ≤ 0), one_smul, zero_smul, sub_zero]

theorem brake_eventually_atBot : ∀ᶠ t in atBot, brake J x x' T t = -J x := by
  filter_upwards [eventually_le_atBot (-T - 1), eventually_le_atBot T] with t h1 h2
  rw [brake_apply, smoothTransition.one_of_one_le (by linarith : 1 ≤ -t - T),
    smoothTransition.zero_of_nonpos (by linarith : t - T ≤ 0), one_smul, zero_smul, zero_sub]

theorem tendsto_brake_atTop : Tendsto (brake J x x' T) atTop (𝓝 (J x')) :=
  tendsto_const_nhds.congr' (brake_eventually_atTop.mono fun _ h => h.symm)

theorem tendsto_brake_atBot : Tendsto (brake J x x' T) atBot (𝓝 (-J x)) :=
  tendsto_const_nhds.congr' (brake_eventually_atBot.mono fun _ h => h.symm)

theorem norm_brake_le (hT : 0 ≤ T) (t : ℝ) :
    ‖brake J x x' T t‖ ≤ (‖J x‖ + ‖J x'‖) * smoothTransition (|t| - T) := by
  have h1 := smoothTransition.nonneg (|t| - T)
  obtain ht | ht := le_total 0 t
  · rw [brake_of_nonneg hT ht, norm_smul, Real.norm_of_nonneg h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) h1
  · rw [brake_of_nonpos hT ht, norm_smul, norm_neg, Real.norm_of_nonneg h1, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) h1

/-- The velocity of the angles is small along a path near `x` early and near `x'` late. -/
theorem IsCircleAction.abs_inner_brake_le (hJ : IsCircleAction b lam J) (hT : 0 ≤ T) {v : ℝ → H}
    {η : ℝ} (hv' : ∀ t, T ≤ t → ‖v t - x'‖ ≤ η) (hv : ∀ t ≤ -T, ‖v t - x‖ ≤ η) (t : ℝ) :
    |⟪brake J x x' T t, v t⟫| ≤ (‖J x‖ + ‖J x'‖) * η * smoothTransition (|t| - T) := by
  obtain h | h := le_or_gt |t| T
  · rw [brake_of_abs_le h, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  have h1 (p : H) (hp : ⟪brake J x x' T t, p⟫ = 0) (hvp : ‖v t - p‖ ≤ η) :
      |⟪brake J x x' T t, v t⟫| ≤ (‖J x‖ + ‖J x'‖) * η * smoothTransition (|t| - T) := by
    rw [← sub_zero ⟪brake J x x' T t, v t⟫, ← hp, ← inner_sub_right, mul_right_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_brake_le hT t) hvp (norm_nonneg _)
      (mul_nonneg (by positivity) (smoothTransition.nonneg _)))
  obtain ht | ht := le_total 0 t
  · refine h1 x' ?_ (hv' t (by rw [abs_of_nonneg ht] at h; exact h.le))
    rw [brake_of_nonneg hT ht, real_inner_smul_left, hJ.inner_self, mul_zero]
  · refine h1 x ?_ (hv t (by rw [abs_of_nonpos ht] at h; linarith))
    rw [brake_of_nonpos hT ht, real_inner_smul_left, hJ.inner_self, mul_zero]

/-- The part of a rotated vector along a circle. -/
theorem IsCircleAction.inner_apply_rotate (hJ : IsCircleAction b lam J) (φ : ℝ) (y v : H) :
    ⟪J y, rotate J φ v⟫ = Real.cos φ * ⟪J y, v⟫ + Real.sin φ * ⟪J y, J v⟫ := by
  have h1 : ⟪J y, J (J v)⟫ = -⟪J y, v⟫ := by
    rw [← inner_neg_left, ← hJ.apply_apply_apply, hJ.inner_left (J (J y)), hJ.inner_left (J y),
      neg_neg]
  rw [rotate_apply, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    h1]
  ring

/-- **The angles.**  They are small if the path nearly has the given velocities. -/
theorem IsCircleAction.exists_angle_brake (hJ : IsCircleAction b lam J) (hx : J x ≠ 0)
    (hx' : J x' ≠ 0) : ∃ r > 0, ∃ C > 0, ∀ {T ε : ℝ} {v : ℝ →ᵇ H} {q : ℝ → ℝ}, 0 ≤ T → 0 ≤ ε →
      C * ε < 1 → Continuous q → (∀ t, T ≤ t → ‖v t - x'‖ ≤ r) → (∀ t ≤ -T, ‖v t - x‖ ≤ r) →
      (∀ t, |⟪brake J x x' T t, v t⟫ - q t| ≤ ε * smoothTransition (|t| - T)) →
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ (∀ t, |φ t| ≤ C * ε) ∧
        ∀ t, HasDerivAt φ (q t - ⟪brake J x x' T t, rotate J (φ t) (v t)⟫) t := by
  obtain ⟨β, hβ, hβx, hβx'⟩ : ∃ β > 0, 2 * β ≤ ‖J x‖ ^ 2 ∧ 2 * β ≤ ‖J x'‖ ^ 2 :=
    ⟨min (‖J x‖ ^ 2) (‖J x'‖ ^ 2) / 2, by positivity,
      (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _),
      (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right _ _)⟩
  have h1 (y : H) (hy : 2 * β ≤ ‖J y‖ ^ 2) : ∃ r > 0, ∀ v, ‖v - y‖ ≤ r →
      β ≤ ⟪J y, J v⟫ ∧ |⟪J y, v⟫| ≤ β / 4 := by
    have h2 : ∀ᶠ v in 𝓝 y, β < ⟪J y, J v⟫ :=
      (by fun_prop : Continuous fun v => ⟪J y, J v⟫).continuousAt.eventually_const_lt
        (lt_of_lt_of_eq (by linarith) (real_inner_self_eq_norm_sq (J y)).symm)
    have h3 : ∀ᶠ v in 𝓝 y, |⟪J y, v⟫| < β / 4 :=
      (by fun_prop : Continuous fun v => |⟪J y, v⟫|).continuousAt.eventually_lt_const
        (lt_of_eq_of_lt (abs_eq_zero.2 (hJ.inner_self y)) (by positivity : 0 < β / 4))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
    refine ⟨r / 2, half_pos hr, fun v hv => ?_⟩
    have h4 := h (y := v) (by
      rw [dist_eq_norm]
      exact hv.trans_lt (half_lt_self hr))
    exact ⟨h4.1.le, h4.2.le⟩
  obtain ⟨r₀, hr₀, h₀⟩ := h1 x hβx
  obtain ⟨r₁, hr₁, h₁⟩ := h1 x' hβx'
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, 2 / β, by positivity,
    fun {T ε v q} hT hε hεβ hq hv' hv hvq => ?_⟩
  set w : ℝ → ℝ := fun t => smoothTransition (|t| - T)
  replace hvq (t : ℝ) : |⟪brake J x x' T t, v t⟫ - q t| ≤ ε * w t := hvq t
  set e : ℝ →ᵇ H := brake J x x' T with he
  have hw0 (t : ℝ) : 0 ≤ w t := smoothTransition.nonneg _
  have hw1 (t : ℝ) : w t ≤ 1 := smoothTransition.le_one _
  have hwT (t : ℝ) (ht : |t| ≤ T) : w t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have hb₁ (t : ℝ) (ht : 0 ≤ t) : β * w t ≤ ⟪e t, J (v t)⟫ ∧ |⟪e t, v t⟫| ≤ β / 4 * w t := by
    rw [show e t = w t • J x' from brake_of_nonneg hT ht, real_inner_smul_left,
      real_inner_smul_left, abs_mul, abs_of_nonneg (hw0 t), mul_comm, mul_comm (β / 4)]
    rcases le_total t T with h | h
    · simp [hwT t (by rwa [abs_of_nonneg ht])]
    · obtain ⟨h2, h3⟩ := h₁ (v t) ((hv' t h).trans (min_le_right _ _))
      exact ⟨mul_le_mul_of_nonneg_left h2 (hw0 t), mul_le_mul_of_nonneg_left h3 (hw0 t)⟩
  have hb₀ (t : ℝ) (ht : t ≤ 0) : ⟪e t, J (v t)⟫ ≤ -(β * w t) ∧ |⟪e t, v t⟫| ≤ β / 4 * w t := by
    rw [show e t = -w t • J x from brake_of_nonpos hT ht, real_inner_smul_left,
      real_inner_smul_left, neg_mul, neg_mul, abs_neg, neg_le_neg_iff, abs_mul,
      abs_of_nonneg (hw0 t), mul_comm β, mul_comm (β / 4)]
    rcases le_total (-T) t with h | h
    · simp [hwT t (by rw [abs_of_nonpos ht]; linarith)]
    · obtain ⟨h2, h3⟩ := h₀ (v t) ((hv t h).trans (min_le_left _ _))
      exact ⟨mul_le_mul_of_nonneg_left h2 (hw0 t), mul_le_mul_of_nonneg_left h3 (hw0 t)⟩
  have hM := mul_nonneg (norm_nonneg e) (norm_nonneg v)
  obtain ⟨φ, hφ0, hφ⟩ := hJ.exists_angle (e := e) (y := v) (q := q) (M := ‖e‖ + ‖v‖ + ‖e‖ * ‖v‖ + ε)
    e.continuous v.continuous hq (fun t => by linarith [e.norm_coe_le_norm t, norm_nonneg v])
    (fun t => by linarith [v.norm_coe_le_norm t, norm_nonneg e]) fun t => by
      have h2 := (abs_real_inner_le_norm (e t) (v t)).trans (mul_le_mul (e.norm_coe_le_norm t)
        (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
      have h3 : ε * w t ≤ ε := mul_le_of_le_one_right hε (hw1 t)
      have h4 := abs_sub_abs_le_abs_sub (q t) ⟪e t, v t⟫
      rw [abs_sub_comm] at h4
      linarith [hvq t, norm_nonneg e, norm_nonneg v]
  refine ⟨φ, hφ0, fun t => ?_, hφ⟩
  refine (abs_le_of_hasDerivAt_angle (a := fun t => ⟪e t, v t⟫) (b := fun t => ⟪e t, J (v t)⟫) hε ?_
    (fun t => (hφ t).congr_deriv ?_) hφ0 hw0 (fun t ht => (hb₁ t ht).1) (fun t ht => (hb₀ t ht).1)
    (fun t => ?_) hvq t).trans_eq (by ring)
  · rwa [div_mul_eq_mul_div, div_lt_one hβ] at hεβ
  · rw [he, brake_apply, ← map_smul, ← map_smul, ← map_sub, hJ.inner_apply_rotate]
  · exact (le_total 0 t).elim (fun h => (hb₁ t h).2) fun h => (hb₀ t h).2

end SemilinearFlow
