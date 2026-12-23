import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisCurve
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldExtend

/-!
# Global functions with a fold along an axis

A function which near a point of an axis has derivative zero across it along it, has at the point
the signs across it and has a positive third derivative along it agrees near the point with a
function on the whole space with a fold along the axis: its restriction is extended with positive
third derivative, and what it is beyond this and its Hessian across is cut off.

## Main definitions

* `CobordismGeneral.Sites.acrossRemainder`: what is cut off.

## Main results

* `CobordismGeneral.Sites.exists_axisFunction_eventuallyEq`.
-/

open Set Filter Metric Topology
open CobordismGeneral.Generation (axisCross axisCross_apply axisCross_single axisCross_eq_self
  single_add_axisCross)
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Sites

variable {N : ℕ} {p : Fin N}

/-- A product with a vanishing factor has second derivative bounded by the bounds of the factors. -/
theorem abs_secondDeriv_mul_le {e e₁ e₂ χ χ₁ χ₂ r d C₁ C₂ δ : ℝ} (hr : 0 < r)
    (he : |e| ≤ δ * r ^ 2) (he₁ : |e₁| ≤ δ * r * d) (he₂ : |e₂| ≤ δ * d ^ 2)
    (hχ : |χ| ≤ 1) (hχ₁ : |χ₁| ≤ C₁ / r * d) (hχ₂ : |χ₂| ≤ C₂ / r ^ 2 * d ^ 2) :
    |χ₂ * e + 2 * χ₁ * e₁ + χ * e₂| ≤ (C₂ + 2 * C₁ + 1) * δ * d ^ 2 := by
  have h₁ : |χ₁| * |e₁| ≤ C₁ / r * d * (δ * r * d) :=
    mul_le_mul hχ₁ he₁ (abs_nonneg _) ((abs_nonneg _).trans hχ₁)
  have h₂ : |χ₂| * |e| ≤ C₂ / r ^ 2 * d ^ 2 * (δ * r ^ 2) :=
    mul_le_mul hχ₂ he (abs_nonneg _) ((abs_nonneg _).trans hχ₂)
  have h₀ : |χ| * |e₂| ≤ 1 * (δ * d ^ 2) :=
    mul_le_mul hχ he₂ (abs_nonneg _) zero_le_one
  have i₁ : C₁ / r * d * (δ * r * d) = C₁ * δ * d ^ 2 := by field_simp
  have i₂ : C₂ / r ^ 2 * d ^ 2 * (δ * r ^ 2) = C₂ * δ * d ^ 2 := by field_simp
  calc |χ₂ * e + 2 * χ₁ * e₁ + χ * e₂| ≤ |χ₂ * e| + |2 * χ₁ * e₁| + |χ * e₂| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |χ₂| * |e| + 2 * (|χ₁| * |e₁|) + |χ| * |e₂| := by simp [abs_mul, mul_assoc]
    _ ≤ (C₂ + 2 * C₁ + 1) * δ * d ^ 2 := by linarith

variable (p) in
/-- What a function is beyond its restriction to the axis and a form across it. -/
def acrossRemainder (f : (Fin N → ℝ) → ℝ) (H : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ)
    (y : Fin N → ℝ) : ℝ :=
  f y - axisRestriction f p (y p) - 1 / 2 * H (axisCross p y) (axisCross p y)

/-- The first two derivatives of a smooth function with compact support are bounded. -/
theorem exists_bound_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨C₁, hC₁⟩ := hd.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨C₂, hC₂⟩ := (hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hc.fderiv ℝ).fderiv ℝ)
  exact ⟨max C₁ C₂, ((norm_nonneg _).trans (hC₁ 0)).trans (le_max_left _ _),
    fun x ↦ ⟨(hC₁ x).trans (le_max_left _ _), (hC₂ x).trans (le_max_right _ _)⟩⟩

/-- Bumps with derivatives bounded by the radius. -/
theorem exists_bump_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z₀ : Fin N → ℝ) (r : ℝ), 0 < r →
    ∃ χ : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall z₀ r ∧
      χ =ᶠ[𝓝 z₀] 1 ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x v, |fderiv ℝ χ x v| ≤ C / r * ‖v‖) ∧
      ∀ x v, |fderiv ℝ (fderiv ℝ χ) x v v| ≤ C / r ^ 2 * ‖v‖ ^ 2 := by
  let ρ : ContDiffBump (0 : Fin N → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hρ : ContDiff ℝ ∞ (ρ : (Fin N → ℝ) → ℝ) := ρ.contDiff
  have hdρ : ContDiff ℝ ∞ (fderiv ℝ (ρ : (Fin N → ℝ) → ℝ)) := hρ.fderiv_right (by simp)
  obtain ⟨C, hC, hb⟩ := exists_bound_fderiv hρ ρ.hasCompactSupport
  refine ⟨C, hC, fun z₀ r hr ↦ ?_⟩
  let χ : (Fin N → ℝ) → ℝ := fun x ↦ ρ (r⁻¹ • (x - z₀))
  have hd : fderiv ℝ χ = fun x ↦ r⁻¹ • fderiv ℝ ρ (r⁻¹ • (x - z₀)) := funext fun x ↦
    (fderiv_comp_sub (f := fun y ↦ ρ (r⁻¹ • y)) z₀).trans (fderiv_comp_smul r⁻¹)
  have hd₂ : ∀ x, fderiv ℝ (fderiv ℝ χ) x =
      r⁻¹ • r⁻¹ • fderiv ℝ (fderiv ℝ ρ) (r⁻¹ • (x - z₀)) := fun x ↦ by
    have h : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ρ (r⁻¹ • (y - z₀))) x :=
      ((hdρ.differentiable (by simp)) _).comp x
        ((differentiableAt_id.sub_const z₀).const_smul r⁻¹)
    rw [hd, fderiv_fun_const_smul h r⁻¹]
    exact congrArg (r⁻¹ • ·)
      ((fderiv_comp_sub (f := fun y ↦ fderiv ℝ ρ (r⁻¹ • y)) z₀).trans (fderiv_comp_smul r⁻¹))
  have hn : ∀ v : Fin N → ℝ, ‖r⁻¹ • v‖ = ‖v‖ / r := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
  refine ⟨χ, hρ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    closure_minimal (fun x hx ↦ ?_) isClosed_closedBall, ?_,
    fun x ↦ by rw [abs_of_nonneg ρ.nonneg]; exact ρ.le_one, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · have h : r⁻¹ • (x - z₀) ∈ Function.support (ρ : (Fin N → ℝ) → ℝ) := hx
    rw [ρ.support_eq, mem_ball_zero_iff, hn, div_lt_iff₀ hr] at h
    exact mem_closedBall_iff_norm.2 (by simpa [ρ] using h.le)
  · filter_upwards [closedBall_mem_nhds z₀ (half_pos hr)] with x hx
    refine ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [hn, div_le_iff₀ hr]
    have := mem_closedBall_iff_norm.1 hx
    change ‖x - z₀‖ ≤ 1 / 2 * r
    linarith
  · have e : fderiv ℝ χ x v = r⁻¹ * fderiv ℝ ρ (r⁻¹ • (x - z₀)) v := by
      rw [congrFun hd x]
      rfl
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hr)]
    calc _ ≤ r⁻¹ * (C * ‖v‖) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (hb _).1 v
      _ = _ := by ring
  · have e : fderiv ℝ (fderiv ℝ χ) x v v =
        r⁻¹ * (r⁻¹ * fderiv ℝ (fderiv ℝ ρ) (r⁻¹ • (x - z₀)) v v) := by
      rw [hd₂]
      rfl
    rw [e, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr)]
    calc _ ≤ r⁻¹ * (r⁻¹ * (C * ‖v‖ * ‖v‖)) := by
          gcongr
          exact ((fderiv ℝ (fderiv ℝ ρ) _).le_opNorm₂ v v).trans
            (by gcongr; exact (hb _).2)
      _ = _ := by ring

variable {f : (Fin N → ℝ) → ℝ} {X₀ R δ : ℝ} {H : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}

/-- The form across the axis along a line across it. -/
theorem hasDerivAt_across_line (hsym : ∀ u v, H u v = H v u) (y v : Fin N → ℝ) (t : ℝ)
    (hv : v p = 0) : HasDerivAt
      (fun s : ℝ ↦ 1 / 2 * H (axisCross p (y + s • v)) (axisCross p (y + s • v)))
      (H (axisCross p (y + t • v)) v) t := by
  have h1 := (axisCross p).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul y v t)
  rw [axisCross_eq_self p hv] at h1
  refine (((H.hasFDerivAt.comp_hasDerivAt t h1).clm_apply h1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Function.comp_apply, hsym v]
  ring

/-- The remainder along a line across the axis. -/
theorem hasDerivAt_acrossRemainder_line (hsym : ∀ u v, H u v = H v u) {y v : Fin N → ℝ} {t : ℝ}
    (hv : v p = 0) (hf : DifferentiableAt ℝ f (y + t • v)) :
    HasDerivAt (fun s : ℝ ↦ acrossRemainder p f H (y + s • v))
      (fderiv ℝ f (y + t • v) v - H (axisCross p (y + t • v)) v) t := by
  have hg : (fun s : ℝ ↦ acrossRemainder p f H (y + s • v)) = fun s ↦ f (y + s • v) -
      axisRestriction f p (y p) -
        1 / 2 * H (axisCross p (y + s • v)) (axisCross p (y + s • v)) :=
    funext fun s ↦ by simp [acrossRemainder, hv]
  rw [hg]
  exact ((hasDerivAt_comp_add_smul hf).sub_const _).sub (hasDerivAt_across_line hsym y v t hv)

/-- A point of a ball about a point of the axis is joined to the axis within it. -/
theorem single_add_smul_mem_ball {y : Fin N → ℝ} (hy : y ∈ ball (Pi.single p X₀) R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Pi.single p (y p) + t • axisCross p y ∈ ball (Pi.single p X₀) R := by
  rw [mem_ball_iff_norm] at hy ⊢
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_) hy
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rcases eq_or_ne i p with rfl | hi
  · simp
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, axisCross_apply,
      if_neg hi, zero_add, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg ht.1, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2

/-- Near the axis the remainder and its derivative across are small. -/
theorem acrossRemainder_bounds (hsym : ∀ u v, H u v = H v u) (hδ : 0 ≤ δ)
    (hf : ∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R, ContDiffAt ℝ ∞ f y)
    (haxis : ∀ X ∈ ball X₀ R, ∀ v, v p = 0 → fderiv ℝ f (Pi.single p X) v = 0)
    (hform : ∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R, ∀ u v : Fin N → ℝ, u p = 0 → v p = 0 →
      |fderiv ℝ (fderiv ℝ f) y u v - H u v| ≤ δ * ‖u‖ * ‖v‖)
    {y : Fin N → ℝ} (hy : y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R) :
    |acrossRemainder p f H y| ≤ δ * ‖axisCross p y‖ ^ 2 ∧ ∀ v : Fin N → ℝ, v p = 0 →
      |fderiv ℝ f y v - H (axisCross p y) v| ≤ δ * ‖axisCross p y‖ * ‖v‖ := by
  have hPp : ∀ z : Fin N → ℝ, axisCross p z p = 0 := fun z ↦ by simp
  have h₁ : ∀ z ∈ ball (Pi.single p X₀ : Fin N → ℝ) R, ∀ v : Fin N → ℝ, v p = 0 →
      |fderiv ℝ f z v - H (axisCross p z) v| ≤ δ * ‖axisCross p z‖ * ‖v‖ := by
    intro z hz v hv
    set a : Fin N → ℝ := Pi.single p (z p)
    set w := axisCross p z
    have hX : z p ∈ ball X₀ R := by
      rw [mem_ball_iff_norm] at hz ⊢
      exact lt_of_le_of_lt (le_of_eq_of_le (by simp) (norm_le_pi_norm (z - Pi.single p X₀) p)) hz
    have hl : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t ↦ fderiv ℝ f (a + t • w) v - t * H w v)
        (fderiv ℝ (fderiv ℝ f) (a + t • w) w v - H w v) (Icc 0 1) t := fun t ht ↦
      ((hasDerivAt_fderiv_comp_add_smul (w := v)
        ((hf _ (single_add_smul_mem_ball hz ht)).of_le (WithTop.coe_le_coe.2 le_top))).sub
        (by simpa using (hasDerivAt_id t).mul_const (H w v))).hasDerivWithinAt
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hl fun t ht ↦
      hform _ (single_add_smul_mem_ball hz (Ico_subset_Icc_self ht)) w v (hPp z) hv
    simpa [haxis _ hX v hv, a, w, single_add_axisCross p z, Real.norm_eq_abs] using h
  refine ⟨?_, h₁ y hy⟩
  set a : Fin N → ℝ := Pi.single p (y p)
  set w := axisCross p y
  have hPa : ∀ t : ℝ, axisCross p (a + t • w) = t • w := fun t ↦ by
    simp [a, w, axisCross_eq_self p (hPp y), axisCross_single]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := δ * ‖w‖ ^ 2)
    (f := fun t : ℝ ↦ acrossRemainder p f H (a + t • w))
    (fun t ht ↦ (hasDerivAt_acrossRemainder_line hsym (hPp y)
      ((hf _ (single_add_smul_mem_ball hy ht)).differentiableAt (by simp))).hasDerivWithinAt)
    fun t ht ↦ by
      have ht' := Ico_subset_Icc_self ht
      refine (h₁ _ (single_add_smul_mem_ball hy ht') w (hPp y)).trans ?_
      rw [hPa, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      have : t * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) ht'.2
      calc δ * (t * ‖w‖) * ‖w‖ ≤ δ * ‖w‖ * ‖w‖ := by gcongr
        _ = δ * ‖w‖ ^ 2 := by ring
  have hEa : acrossRemainder p f H a = 0 := by
    simp [acrossRemainder, a, axisRestriction, axisCross_single]
  simpa [a, w, single_add_axisCross p y, hEa, Real.norm_eq_abs] using h

/-- The remainder is smooth near a point of the axis. -/
theorem contDiffAt_acrossRemainder
    (hf : ∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R, ContDiffAt ℝ ∞ f y) {y : Fin N → ℝ}
    (hy : y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R) : ContDiffAt ℝ ∞ (acrossRemainder p f H) y := by
  have hsingle : ContDiff ℝ ∞ fun X : ℝ ↦ (Pi.single p X : Fin N → ℝ) :=
    contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p
  have h0 := single_add_smul_mem_ball hy (t := 0) ⟨le_rfl, zero_le_one⟩
  simp only [zero_smul, add_zero] at h0
  exact ((hf y hy).sub (((hf _ h0).comp (y p) hsingle.contDiffAt).comp y
    (contDiff_apply ℝ ℝ p).contDiffAt)).sub
    (contDiffAt_const.mul ((contDiffAt_const.clm_apply (axisCross p).contDiff.contDiffAt
      ).clm_apply (axisCross p).contDiff.contDiffAt))

/-- The derivative of the remainder across the axis. -/
theorem fderiv_acrossRemainder (hsym : ∀ u v, H u v = H v u)
    (hf : ∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R, ContDiffAt ℝ ∞ f y) {y v : Fin N → ℝ}
    (hv : v p = 0) (hy : y ∈ ball (Pi.single p X₀ : Fin N → ℝ) R) :
    fderiv ℝ (acrossRemainder p f H) y v = fderiv ℝ f y v - H (axisCross p y) v := by
  have h := hasDerivAt_acrossRemainder_line (f := f) (y := y) (t := 0) hsym hv
    (by simpa using (hf y hy).differentiableAt (by simp))
  have h' := hasDerivAt_comp_add_smul (f := acrossRemainder p f H) (x := y) (v := v) (t := 0)
    (by simpa using (contDiffAt_acrossRemainder hf hy).differentiableAt (by simp))
  simpa using h'.unique h

/-- The remainder, cut off near a point of the axis, does not change the signs much. -/
theorem exists_acrossRemainder_cutoff (hsym : ∀ u v, H u v = H v u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (δ : ℝ), 0 ≤ δ →
    (∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) (2 * r), ContDiffAt ℝ ∞ f y) →
    (∀ X ∈ ball X₀ (2 * r), ∀ v, v p = 0 → fderiv ℝ f (Pi.single p X) v = 0) →
    (∀ y ∈ ball (Pi.single p X₀ : Fin N → ℝ) (2 * r), ∀ u v : Fin N → ℝ, u p = 0 → v p = 0 →
      |fderiv ℝ (fderiv ℝ f) y u v - H u v| ≤ δ * ‖u‖ * ‖v‖) →
    ∃ K : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ K ∧
      K =ᶠ[𝓝 (Pi.single p X₀)] acrossRemainder p f H ∧
      (∀ X, K (Pi.single p X) = 0 ∧ ∀ v, v p = 0 → fderiv ℝ K (Pi.single p X) v = 0) ∧
      ∀ x v : Fin N → ℝ, v p = 0 → |fderiv ℝ (fderiv ℝ K) x v v| ≤ C * δ * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hbump⟩ := exists_bump_bounds (N := N)
  refine ⟨C + 2 * C + 1, by positivity, fun r hr δ hδ hf haxis hform ↦ ?_⟩
  set z₀ : Fin N → ℝ := Pi.single p X₀
  obtain ⟨χ, hχc, hχsupp, hχ1, hχle, hχd, hχd₂⟩ := hbump z₀ r hr
  set E := acrossRemainder p f H
  have hEc : ∀ y ∈ ball z₀ (2 * r), ContDiffAt ℝ ∞ E y := fun y ↦ contDiffAt_acrossRemainder hf
  have hEdir : ∀ y v : Fin N → ℝ, v p = 0 → y ∈ ball z₀ (2 * r) →
      fderiv ℝ E y v = fderiv ℝ f y v - H (axisCross p y) v := fun y v ↦
    fderiv_acrossRemainder hsym hf
  let K : (Fin N → ℝ) → ℝ := fun y ↦ χ y * E y
  have hK0 : ∀ y, y ∉ closedBall z₀ r → K =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (hχsupp h)] with q hq
    simp [K, hq]
  have hsub : closedBall z₀ r ⊆ ball z₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hKd : ∀ y ∈ ball z₀ (2 * r), ∀ v, fderiv ℝ K y v =
      fderiv ℝ χ y v * E y + χ y * fderiv ℝ E y v := fun y hy v ↦ by
    rw [show fderiv ℝ K y = _ from fderiv_fun_mul ((hχc.differentiable (by simp)) _)
      ((hEc _ hy).differentiableAt (by simp))]
    simp
    ring
  have hKc : ContDiff ℝ ∞ K := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ closedBall z₀ r
    · exact hχc.contDiffAt.mul (hEc y (hsub hy))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hK0 y hy)
  refine ⟨K, hKc, hχ1.mono fun y hy ↦ by simp [K, hy], fun X ↦ ?_, fun x v hv ↦ ?_⟩
  · by_cases hX : (Pi.single p X : Fin N → ℝ) ∈ closedBall z₀ r
    · have hXb := hsub hX
      have hX' : X ∈ ball X₀ (2 * r) := by
        simpa [z₀, dist_eq_norm, ← Pi.single_sub, Pi.norm_single] using hXb
      have hE0 : E (Pi.single p X) = 0 := by
        simp [E, acrossRemainder, axisRestriction, axisCross_single]
      refine ⟨by simp [K, hE0], fun v hv ↦ ?_⟩
      rw [hKd _ hXb, hE0, hEdir _ v hv hXb, haxis X hX' v hv]
      simp [axisCross_single]
    · refine ⟨(hK0 _ hX).self_of_nhds, fun v _ ↦ ?_⟩
      rw [(hK0 _ hX).fderiv_eq]
      simp
  by_cases hx : x ∈ closedBall z₀ r
  swap
  · rw [((hK0 x hx).fderiv).fderiv_eq]
    simp
    positivity
  have hxb := hsub hx
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • v ∈ ball z₀ (2 * r) :=
    (hasDerivAt_add_smul x v 0).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simpa using hxb))
  have hEv : HasDerivAt (fun s : ℝ ↦ fderiv ℝ E (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v - H v v) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hnear.mono fun s hs ↦ hEdir _ v hv hs)
    have h2 := (H.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((axisCross p).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul x v 0))).clm_apply
        (hasDerivAt_const (0 : ℝ) v)
    have h1 := hasDerivAt_fderiv_comp_add_smul (f := f) (x := x) (v := v) (w := v) (t := 0)
      (by simpa using (hf x hxb).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
    simpa [axisCross_eq_self p hv] using h1.fun_sub h2
  have hχv := hasDerivAt_fderiv_comp_add_smul (f := χ) (x := x) (v := v) (w := v) (t := 0)
    (hχc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hE' := hasDerivAt_comp_add_smul (f := E) (x := x) (v := v) (t := 0)
    (by simpa using (hEc x hxb).differentiableAt (by simp))
  have hχ' := hasDerivAt_comp_add_smul (f := χ) (x := x) (v := v) (t := 0)
    ((hχc.differentiable (by simp)) _)
  have hmain := ((hχv.fun_mul hE').fun_add (hχ'.fun_mul hEv)).congr_of_eventuallyEq
    (f₁ := fun s : ℝ ↦ fderiv ℝ K (x + s • v) v) (hnear.mono fun s hs ↦ hKd _ hs v)
  have e := (hasDerivAt_fderiv_comp_add_smul (f := K) (x := x) (v := v) (w := v) (t := 0)
    (hKc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).unique hmain
  simp only [zero_smul, add_zero] at e
  rw [e, hEdir x v hv hxb]
  obtain ⟨hb₀, hb₁⟩ := acrossRemainder_bounds hsym hδ hf haxis hform hxb
  have hxr : ‖axisCross p x‖ ≤ r := by
    refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_).trans
      (mem_closedBall_iff_norm.1 hx)
    rcases eq_or_ne i p with rfl | hi
    · simp
    · simpa [axisCross_apply, z₀, hi] using norm_le_pi_norm (x - z₀) i
  refine le_of_eq_of_le ?_ (abs_secondDeriv_mul_le hr
    (hb₀.trans (by gcongr)) ((hb₁ v hv).trans (by gcongr))
    ((hform x hxb v v hv hv).trans (by rw [mul_assoc, sq])) (hχle x) (hχd x v) (hχd₂ x v))
  congr 1
  simp only [E]
  ring

/-- The second derivative across the axis of a function of the coordinate along it plus a form
across it plus another function. -/
theorem fderiv_profile_add_form_add (hsym : ∀ u v, H u v = H v u) {m : ℝ → ℝ}
    {K : (Fin N → ℝ) → ℝ} (hm : ContDiff ℝ ∞ m) (hK : ContDiff ℝ ∞ K) (x : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : v p = 0) :
    let F := fun y : Fin N → ℝ ↦ m (y p) + 1 / 2 * H (axisCross p y) (axisCross p y) + K y
    fderiv ℝ F x v = H (axisCross p x) v + fderiv ℝ K x v ∧
      fderiv ℝ (fderiv ℝ F) x v v = H v v + fderiv ℝ (fderiv ℝ K) x v v := by
  intro F
  have hFc : ContDiff ℝ ∞ F := ((hm.comp (contDiff_apply ℝ ℝ p)).add (contDiff_const.mul
    ((contDiff_const.clm_apply (axisCross p).contDiff).clm_apply (axisCross p).contDiff))).add hK
  have hdir : ∀ y, fderiv ℝ F y v = H (axisCross p y) v + fderiv ℝ K y v := fun y ↦ by
    have h := ((hasDerivAt_across_line hsym y v 0 hv).const_add (m (y p))).fun_add
      (hasDerivAt_comp_add_smul (f := K) (x := y) (v := v) (t := 0)
        ((hK.differentiable (by simp)) _))
    have hF := hasDerivAt_comp_add_smul (f := F) (x := y) (v := v) (t := 0)
      ((hFc.differentiable (by simp)) _)
    simp only [zero_smul, add_zero] at h hF
    exact hF.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [F, hv]))
  refine ⟨hdir x, ?_⟩
  have h1 := (H.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((axisCross p).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_add_smul x v 0))).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h2 := (h1.fun_add (hasDerivAt_fderiv_comp_add_smul (f := K) (x := x) (v := v) (w := v)
    (t := 0) (hK.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)))).congr_of_eventuallyEq
      (f₁ := fun s : ℝ ↦ fderiv ℝ F (x + s • v) v) (Eventually.of_forall fun s ↦ hdir _)
  have h3 := (hasDerivAt_fderiv_comp_add_smul (f := F) (x := x) (v := v) (w := v) (t := 0)
    (hFc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).unique h2
  simp only [zero_smul, add_zero, axisCross_eq_self p hv, map_zero] at h3
  simpa using h3

/-- **A global function with a fold along the axis.** A function which near a point of the axis has
derivative zero across it along it, has there the signs and a positive third derivative along the
axis agrees near this point with a function on the whole space with a fold along the axis. -/
theorem exists_axisFunction_eventuallyEq {D : Set (Fin N → ℝ)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (hz : Pi.single p X₀ ∈ D)
    (hsign : IsAxisSigned p (fderiv ℝ (fderiv ℝ f) (Pi.single p X₀)))
    (haxis : ∀ᶠ X in 𝓝 X₀, ∀ v, v p = 0 → fderiv ℝ f (Pi.single p X) v = 0)
    (hthird : 0 < iteratedDeriv 3 (axisRestriction f p) X₀) :
    ∃ F : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ IsAxisFunction F p ∧
      F =ᶠ[𝓝 (Pi.single p X₀)] f := by
  set z₀ : Fin N → ℝ := Pi.single p X₀ with hz₀
  set H := fderiv ℝ (fderiv ℝ f) z₀ with hH
  have hfz : ContDiffAt ℝ ∞ f z₀ := hf.contDiffAt (hD.mem_nhds hz)
  have hsym : ∀ u v, H u v = H v u :=
    (hfz.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)
  have hsingle : ContDiff ℝ ∞ fun X : ℝ ↦ (Pi.single p X : Fin N → ℝ) :=
    contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p
  obtain ⟨m, hm, hm3, hmg⟩ := CobordismLow.DimensionTwo.exists_extension_iteratedDeriv_pos
    (κ := 1) 3 (f := axisRestriction f p) (X₀ := X₀) (by
      filter_upwards [hsingle.continuous.continuousAt.preimage_mem_nhds (hD.mem_nhds hz)] with X hX
      exact (hf.contDiffAt (hD.mem_nhds hX)).comp X hsingle.contDiffAt)
    (by rwa [one_mul])
  have hcl : ∀ s : Set (Fin N), IsClosed {v : Fin N → ℝ | ∀ i ∈ s, v i = 0} := fun s ↦ by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  obtain ⟨cn, hcn, hneg⟩ := exists_pos_mul_sq_le (hcl (Ici p))
    (fun r v hv i hi ↦ by simp [hv i hi]) (-H) fun v hv h0 ↦ neg_pos.2 (hsign.1 v h0 hv)
  obtain ⟨cp, hcp, hpos⟩ := exists_pos_mul_sq_le (hcl (Iic p))
    (fun r v hv i hi ↦ by simp [hv i hi]) H fun v hv h0 ↦ hsign.2 v h0 hv
  obtain ⟨C, hC, hcut⟩ := exists_acrossRemainder_cutoff (f := f) (p := p) (X₀ := X₀) hsym
  set δ := min cn cp / (2 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  have hclose : ∀ᶠ y in 𝓝 z₀, ‖fderiv ℝ (fderiv ℝ f) y - H‖ ≤ δ :=
    ((((hfz.fderiv_right (m := ∞) (by simp)).continuousAt_fderiv (by simp)).sub
      continuousAt_const).norm).eventually (eventually_le_nhds (by simpa [hH] using hδ0))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hD.eventually_mem hz).and hclose)
  obtain ⟨η', hη', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (haxis.and hmg)
  set r := min η η' / 2 with hr
  have hr0 : 0 < r := by positivity
  have hb₁ : ball z₀ (2 * r) ⊆ ball z₀ η :=
    ball_subset_ball (by linarith [min_le_left η η'])
  have hb₂ : ball X₀ (2 * r) ⊆ ball X₀ η' :=
    ball_subset_ball (by linarith [min_le_right η η'])
  obtain ⟨K, hKc, hKev, hKaxis, hKsnd⟩ := hcut r hr0 δ hδ0.le
    (fun y hy ↦ hf.contDiffAt (hD.mem_nhds (hball y (hb₁ hy)).1))
    (fun X hX v hv ↦ (hball' X (hb₂ hX)).1 v hv) fun y hy u v hu hv ↦ by
      have h := (fderiv ℝ (fderiv ℝ f) y - H).le_opNorm₂ u v
      simp only [sub_apply, Real.norm_eq_abs] at h
      exact h.trans (by gcongr; exact (hball y (hb₁ hy)).2)
  set P := axisCross p
  let F : (Fin N → ℝ) → ℝ := fun y ↦ m (y p) + 1 / 2 * H (P y) (P y) + K y
  have hFc : ContDiff ℝ ∞ F := ((hm.comp (contDiff_apply ℝ ℝ p)).add
    (contDiff_const.mul ((contDiff_const.clm_apply P.contDiff).clm_apply P.contDiff))).add hKc
  have hFdir : ∀ y v : Fin N → ℝ, v p = 0 → fderiv ℝ F y v = H (P y) v + fderiv ℝ K y v :=
    fun y v hv ↦ (fderiv_profile_add_form_add hsym hm hKc y hv).1
  have hFsnd : ∀ x v : Fin N → ℝ, v p = 0 →
      |fderiv ℝ (fderiv ℝ F) x v v - H v v| ≤ C * δ * ‖v‖ ^ 2 := fun x v hv ↦ by
    rw [(fderiv_profile_add_form_add hsym hm hKc x hv).2, add_sub_cancel_left]
    exact hKsnd x v hv
  have hδC : C * δ = min cn cp / 2 := by
    rw [hδ]
    field_simp
  refine ⟨F, hFc, ⟨fun x v h0 hv ↦ ?_, fun x v h0 hv ↦ ?_, fun X v hv ↦ ?_, fun X ↦ ?_⟩, ?_⟩
  · have hn := hneg v hv
    have hb := (abs_le.1 (hFsnd x v (hv p le_rfl))).2
    rw [hδC] at hb
    simp only [neg_apply] at hn
    nlinarith [min_le_left cn cp, pow_pos (norm_pos_iff.2 h0) 2]
  · have hn := hpos v hv
    have hb := (abs_le.1 (hFsnd x v (hv p le_rfl))).1
    rw [hδC] at hb
    nlinarith [min_le_right cn cp, pow_pos (norm_pos_iff.2 h0) 2]
  · rw [hFdir _ v hv, (hKaxis X).2 v hv]
    simp [P, axisCross_single]
  · have e : axisRestriction F p = m := funext fun Y ↦ by
      simp [axisRestriction, F, (hKaxis Y).1, P, axisCross_single]
    rw [e]
    simpa using hm3 X
  · have hp : Tendsto (fun y : Fin N → ℝ ↦ y p) (𝓝 z₀) (𝓝 X₀) := by
      simpa [ContinuousAt, hz₀] using ((continuous_apply p).continuousAt (x := z₀))
    filter_upwards [hKev, hp.eventually hmg] with y hy hy'
    simp only [F, hy, acrossRemainder, hy', P]
    ring

end CobordismGeneral.Sites
