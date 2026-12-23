/-
Roots of curves in the plane that are holomorphic for a structure that depends on the point.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.BaseOrder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Roots

If the derivative of a smooth function of the plane is that of the power `(ζ - ζ₀) ^ (m + 1)` up to
higher terms, then the function is the power of a coordinate.  The coordinate is of class `C¹`, and
smooth off the point.  In a linear coordinate this holds for curves in the plane that are
holomorphic for a structure that depends on the point, where `m` is the order of the derivative; an
example is the base of a holomorphic curve in a flow box.

## Main results

* `EmbeddedContact.exists_root`: the root of a function.
* `CauchyTransform.IsCurveAt.eventually_eq_or_exists_root`, `EmbeddedContact.exists_root_of_field`:
  the root of a function that is holomorphic for a structure that depends on the point.
* `EmbeddedContact.IsFlowBoxCurve.exists_root`: the root of a base curve.
-/

open Complex Filter Set Topology Asymptotics
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

/-- A function is a power up to higher terms if its derivative is. -/
theorem isEquivalent_pow_of_fderiv {f : ℂ → ℂ} {ζ₀ : ℂ} {m : ℕ}
    (hf : ∀ᶠ ζ in 𝓝 ζ₀, DifferentiableAt ℝ f ζ) (h0 : f ζ₀ = 0)
    (hd : (fun ζ => fderiv ℝ f ζ - ((m + 1 : ℂ) * (ζ - ζ₀) ^ m) • ContinuousLinearMap.id ℝ ℂ)
      =o[𝓝 ζ₀] fun ζ => (ζ - ζ₀) ^ m) :
    f ~[𝓝 ζ₀] fun ζ => (ζ - ζ₀) ^ (m + 1) := by
  refine isLittleO_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (hd.bound hc))
  filter_upwards [Metric.ball_mem_nhds ζ₀ hr] with ζ hζ
  have hs : Metric.closedBall ζ₀ ‖ζ - ζ₀‖ ⊆ Metric.ball ζ₀ r :=
    Metric.closedBall_subset_ball (by rwa [← dist_eq_norm])
  have hp (w : ℂ) : HasFDerivAt (fun ζ : ℂ => (ζ - ζ₀) ^ (m + 1))
      (((m + 1 : ℂ) * (w - ζ₀) ^ m) • ContinuousLinearMap.id ℝ ℂ) w := by
    have h1 := (((hasDerivAt_id w).sub_const ζ₀).pow (m + 1)).hasFDerivAt.restrictScalars ℝ
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp [mul_comm]
  have h1 := (convex_closedBall ζ₀ ‖ζ - ζ₀‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun ζ => f ζ - (ζ - ζ₀) ^ (m + 1)) (C := c * ‖ζ - ζ₀‖ ^ m) (x := ζ₀) (y := ζ)
    (fun w hw => (hb w (hs hw)).1.sub (hp w).differentiableAt) (fun w hw => by
      rw [((hb w (hs hw)).1.hasFDerivAt.fun_sub (hp w)).fderiv]
      refine (hb w (hs hw)).2.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hw) m)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  simpa [h0, pow_succ, mul_assoc] using h1

/-- **Roots.**  A smooth function that vanishes at a point, with the derivative of a power up to
higher terms, is the power of a coordinate of class `C¹`, which is smooth off the point. -/
theorem exists_root {f : ℂ → ℂ} {ζ₀ : ℂ} {m : ℕ} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ n f ζ)
    (h0 : f ζ₀ = 0)
    (hd : (fun ζ => fderiv ℝ f ζ - ((m + 1 : ℂ) * (ζ - ζ₀) ^ m) • ContinuousLinearMap.id ℝ ℂ)
      =o[𝓝 ζ₀] fun ζ => (ζ - ζ₀) ^ m) :
    ∃ φ : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ φ.source ∧ φ ζ₀ = 0 ∧
      ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      ContDiffOn ℝ n φ (φ.source \ {ζ₀}) ∧ ContDiffOn ℝ n φ.symm (φ.target \ {0}) ∧
      ∀ ζ ∈ φ.source, f ζ = φ ζ ^ (m + 1) := by
  have hm0 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have he := isEquivalent_pow_of_fderiv
    (hf.mono fun ζ h => h.differentiableAt (one_pos.trans_le hn).ne') h0 hd
  -- the quotient by the power and its root
  let u (ζ : ℂ) : ℂ := f ζ / (ζ - ζ₀) ^ (m + 1)
  have hu : Tendsto u (𝓝[≠] ζ₀) (𝓝 1) := (isEquivalent_iff_tendsto_one (by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using pow_ne_zero _ (sub_ne_zero.2 hζ))).1
      (he.mono nhdsWithin_le_nhds)
  let r (ζ : ℂ) : ℂ := exp (log (u ζ) / (m + 1))
  have hr : Tendsto r (𝓝[≠] ζ₀) (𝓝 1) := by
    have h1 : ContinuousAt (fun w : ℂ => exp (log w / (m + 1))) 1 :=
      ((continuousAt_clog one_mem_slitPlane).div_const _).cexp
    simpa [r, Function.comp_def] using h1.tendsto.comp hu
  let φ (ζ : ℂ) : ℂ := (ζ - ζ₀) * r ζ
  have hφ0 : φ ζ₀ = 0 := by simp [φ]
  -- off the point it is smooth and a root
  have h1 : ∀ᶠ ζ in 𝓝[≠] ζ₀, ContDiffAt ℝ n φ ζ ∧ f ζ = φ ζ ^ (m + 1) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hf,
      hu.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)] with ζ hζ h2 h3
    have hz : ζ - ζ₀ ≠ 0 := sub_ne_zero.2 hζ
    have h4 : ContDiffAt ℝ n (fun ζ : ℂ => ζ - ζ₀) ζ := contDiffAt_id.sub contDiffAt_const
    refine ⟨h4.mul ?_, ?_⟩
    · have h5 : ContDiffAt ℝ n u ζ := by
        simp only [u, div_eq_mul_inv]
        exact h2.mul ((h4.pow _).inv (pow_ne_zero _ hz))
      have h6 : ContDiffAt ℝ n (fun ζ => log (u ζ)) ζ :=
        ((contDiffAt_log h3).restrict_scalars ℝ).comp ζ h5
      exact (h6.div_const _).cexp
    · have h5 : r ζ ^ (m + 1) = u ζ := by
        rw [← exp_nat_mul]
        push_cast
        rw [mul_div_cancel₀ _ hm0, exp_log (slitPlane_ne_zero h3)]
      rw [mul_pow, h5, mul_div_cancel₀ _ (pow_ne_zero _ hz)]
  have hroot : ∀ᶠ ζ in 𝓝 ζ₀, f ζ = φ ζ ^ (m + 1) := by
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with ζ hζ
    rcases eq_or_ne ζ ζ₀ with rfl | h
    · simp [h0, hφ0]
    · exact (hζ h).2
  -- the derivative at the point
  have hd0 : HasFDerivAt φ (ContinuousLinearMap.id ℝ ℂ) ζ₀ := by
    refine hasFDerivAt_iff_isLittleO.2 (isLittleO_iff.2 fun c hc => ?_)
    have h2 := eventually_nhdsWithin_iff.1 (hr.eventually (Metric.ball_mem_nhds 1 hc))
    filter_upwards [h2] with ζ hζ
    rcases eq_or_ne ζ ζ₀ with rfl | h
    · simp
    · have h3 := hζ h
      rw [dist_eq_norm] at h3
      have h4 : φ ζ - φ ζ₀ - ContinuousLinearMap.id ℝ ℂ (ζ - ζ₀) = (r ζ - 1) * (ζ - ζ₀) := by
        rw [hφ0, ContinuousLinearMap.id_apply]
        ring
      rw [h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
  -- the derivative is continuous
  have hd1 : Tendsto (fderiv ℝ φ) (𝓝[≠] ζ₀) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
    have h2 : Tendsto (fun ζ => (r ζ ^ m)⁻¹ • (ContinuousLinearMap.id ℝ ℂ + (m + 1 : ℂ)⁻¹ •
        (((ζ - ζ₀) ^ m)⁻¹ • (fderiv ℝ f ζ -
          ((m + 1 : ℂ) * (ζ - ζ₀) ^ m) • ContinuousLinearMap.id ℝ ℂ)))) (𝓝[≠] ζ₀)
        (𝓝 (((1 : ℂ) ^ m)⁻¹ • (ContinuousLinearMap.id ℝ ℂ + (m + 1 : ℂ)⁻¹ • 0))) :=
      ((hr.pow m).inv₀ (by simp)).smul (tendsto_const_nhds.add
        ((hd.mono nhdsWithin_le_nhds).tendsto_inv_smul_nhds_zero.const_smul _))
    have h3 : ((1 : ℂ) ^ m)⁻¹ • (ContinuousLinearMap.id ℝ ℂ + (m + 1 : ℂ)⁻¹ • 0) =
        ContinuousLinearMap.id ℝ ℂ := by ext; simp
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, h1, eventually_nhdsWithin_of_eventually_nhds
      hroot.eventually_nhds] with ζ hζ h3 h4
    have hz : ζ - ζ₀ ≠ 0 := sub_ne_zero.2 hζ
    have h5 : fderiv ℝ f ζ = ((m + 1 : ℂ) * φ ζ ^ m) • fderiv ℝ φ ζ := by
      rw [EventuallyEq.fderiv_eq h4]
      have h6 := ((h3.1.differentiableAt (one_pos.trans_le hn).ne').hasFDerivAt.pow (m + 1)).fderiv
      refine h6.trans (ContinuousLinearMap.ext fun a => ?_)
      simp
    have h6 : r ζ ≠ 0 := exp_ne_zero _
    rw [h5, show φ ζ ^ m = (ζ - ζ₀) ^ m * r ζ ^ m from mul_pow _ _ _]
    generalize fderiv ℝ φ ζ = D
    ext a
    simp
    field_simp
    ring
  have hd2 : ContinuousAt (fderiv ℝ φ) ζ₀ := by
    rw [continuousAt_iff_punctured_nhds, hd0.fderiv]
    exact hd1
  have hφd : ∀ᶠ ζ in 𝓝 ζ₀, DifferentiableAt ℝ φ ζ := by
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with ζ hζ
    rcases eq_or_ne ζ ζ₀ with rfl | h
    · exact hd0.differentiableAt
    · exact (hζ h).1.differentiableAt (one_pos.trans_le hn).ne'
  have hφ1 : ContDiffAt ℝ 1 φ ζ₀ := by
    refine contDiffAt_one_iff.2 ⟨fderiv ℝ φ, _, hφd.and (eventually_nhdsWithin_iff.1 h1),
      fun ζ hζ => ?_, fun ζ hζ => hζ.1.hasFDerivAt⟩
    rcases eq_or_ne ζ ζ₀ with rfl | h
    · exact hd2.continuousWithinAt
    · exact ((hζ.2 h).1.fderiv_right (m := 0) (by simpa using hn)).continuousAt.continuousWithinAt
  let ψ := hφ1.toOpenPartialHomeomorph φ (f' := ContinuousLinearEquiv.refl ℝ ℂ) hd0 one_ne_zero
  have hψ : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ φ ζ ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) :=
    hd2.eventually (by
      rw [hd0.fderiv]
      exact ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ ℂ))
  obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.1 ((hφ1.eventually (by simp)).and
    ((eventually_nhdsWithin_iff.1 h1).and (hψ.and (hroot.and hφd))))
  let χ := ψ.restrOpen s hso
  have hχ : ∀ ζ, χ ζ = φ ζ := fun _ => rfl
  have hχs {ζ} (h : ζ ∈ χ.source) : ζ ∈ s := by
    simp [χ] at h
    exact h.2
  have hsymm {n : WithTop ℕ∞} {y : ℂ} (hy : y ∈ χ.target) (h : ContDiffAt ℝ n φ (χ.symm y)) :
      ContDiffAt ℝ n χ.symm y := by
    obtain ⟨-, -, ⟨L, hL⟩, -, h2⟩ := hs _ (hχs (χ.map_target hy))
    exact χ.contDiffAt_symm hy (f₀' := L) (hL ▸ h2.hasFDerivAt) h
  refine ⟨χ, ?_, hφ0, fun ζ hζ => (hs ζ (hχs hζ)).1.contDiffWithinAt,
    fun y hy => (hsymm hy (hs _ (hχs (χ.map_target hy))).1).contDiffWithinAt,
    fun ζ hζ => ((hs ζ (hχs hζ.1)).2.1 hζ.2).1.contDiffWithinAt, fun y hy => ?_,
    fun ζ hζ => (hs ζ (hχs hζ)).2.2.2.1⟩
  · rw [ψ.restrOpen_source]
    exact ⟨hφ1.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ ℂ) hd0
      one_ne_zero, hs0⟩
  · refine (hsymm hy.1 ((hs _ (hχs (χ.map_target hy.1))).2.1 fun h => hy.2 ?_).1).contDiffWithinAt
    rw [mem_singleton_iff, ← χ.right_inv hy.1, h]
    exact hφ0

open CauchyTransform BorderedFloer.Strips.Adjunction

/-- **A root of a curve in the plane** that is holomorphic for a field of structures. -/
theorem _root_.CauchyTransform.IsCurveAt.exists_root {j : ℂ × ℂ → ℂ →L[ℝ] ℂ} {Q : ℂ → ℂ} {ζ₀ : ℂ}
    (hc : IsCurveAt j Q ζ₀) {m : ℕ} (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m)
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hQ : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ n Q ζ) :
    ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (L : ℂ ≃L[ℝ] ℂ), ζ₀ ∈ φ.source ∧ φ ζ₀ = 0 ∧
      ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      ContDiffOn ℝ n φ (φ.source \ {ζ₀}) ∧ ContDiffOn ℝ n φ.symm (φ.target \ {0}) ∧
      ∀ ζ ∈ φ.source, Q ζ = Q ζ₀ + L (φ ζ ^ (m + 1)) := by
  obtain h0 | ⟨m', q, hq, hqc, hqm, hm'⟩ := hc.eventually_eq_zero_or_exists_pow
  · obtain ⟨ζ, h1, h2⟩ := (hm.eventually_ne_zero.and
      (eventually_nhdsWithin_of_eventually_nhds h0)).exists
    exact absurd (by rw [h2]; rfl) h1
  obtain rfl : m = m' := by exact_mod_cast hm.unique hm'
  let J (ζ : ℂ) : ℂ →L[ℝ] ℂ := j (ζ, Q ζ)
  have hJ : ContinuousAt J ζ₀ := hc.contDiffAt_field.continuousAt
  -- the frame at the point
  let F : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo (frame (J ζ₀)).toLinearMap
    (frame_injective hc.positive)).toContinuousLinearEquiv
  have hF (a : ℂ) : F a = frame (J ζ₀) a := rfl
  have hm0 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  let A : ℂ := q ζ₀ / (m + 1)
  have hA : A ≠ 0 := div_ne_zero hq hm0
  let M : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 A hA)
  have hM (a : ℂ) : M a = A * a := rfl
  -- the derivative is a power up to higher terms
  have hd : (fun ζ => (F : ℂ →L[ℝ] ℂ).comp (fderiv ℝ Q ζ) -
      (q ζ₀ * (ζ - ζ₀) ^ m) • ContinuousLinearMap.id ℝ ℂ) =o[𝓝 ζ₀] fun ζ => (ζ - ζ₀) ^ m := by
    obtain ⟨K, hK, hKe⟩ := exists_le_norm_frame hJ hc.positive
    have hfr := continuousAt_frame hJ
    let ε (ζ : ℂ) : ℝ := 2 * ‖q ζ - q ζ₀‖ +
      ‖frame (J ζ₀) - frame (J ζ)‖ * (1 + ‖J ζ‖) * (K * ‖q ζ‖)
    have hε : Tendsto ε (𝓝 ζ₀) (𝓝 0) := by
      have h1 : ContinuousAt ε ζ₀ :=
        ((hqc.self_of_nhds.sub continuousAt_const).norm.const_mul 2).add
          (((continuousAt_const.sub hfr).norm.mul (continuousAt_const.add hJ.norm)).mul
            (continuousAt_const.mul hqc.self_of_nhds.norm))
      simpa [ε] using h1.tendsto
    refine isLittleO_iff.2 fun c hc' => ?_
    filter_upwards [hε.eventually (gt_mem_nhds hc'), hqm, hKe, hc.sq_field, hc.equation]
      with ζ h1 h2 h3 h4 h5
    set v := fderiv ℝ Q ζ 1
    set z := (ζ - ζ₀) ^ m
    have hv : ‖v‖ ≤ K * ‖q ζ‖ * ‖z‖ := (h3 v).trans_eq (by rw [h2, norm_mul]; ring)
    have hD (a : ℂ) : ‖frame (J ζ₀) a - frame (J ζ) a‖ ≤ ‖frame (J ζ₀) - frame (J ζ)‖ * ‖a‖ :=
      (frame (J ζ₀) - frame (J ζ)).le_opNorm a
    have e1 : ‖frame (J ζ₀) v - q ζ₀ * z‖ ≤
        (‖q ζ - q ζ₀‖ + ‖frame (J ζ₀) - frame (J ζ)‖ * (K * ‖q ζ‖)) * ‖z‖ := by
      have : frame (J ζ₀) v - q ζ₀ * z =
          (q ζ - q ζ₀) * z + (frame (J ζ₀) v - frame (J ζ) v) := by
        rw [show frame (J ζ) v = z * q ζ from h2]
        ring
      rw [this, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((hD v).trans ?_))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    have e2 : ‖frame (J ζ₀) (J ζ v) - q ζ₀ * z * I‖ ≤
        (‖q ζ - q ζ₀‖ + ‖frame (J ζ₀) - frame (J ζ)‖ * ‖J ζ‖ * (K * ‖q ζ‖)) * ‖z‖ := by
      have : frame (J ζ₀) (J ζ v) - q ζ₀ * z * I =
          (q ζ - q ζ₀) * z * I + (frame (J ζ₀) (J ζ v) - frame (J ζ) (J ζ v)) := by
        rw [frame_comm h4, show frame (J ζ) v = z * q ζ from h2]
        ring
      rw [this, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hD _).trans ?_))
      · rw [norm_mul, norm_mul, norm_I, mul_one]
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (((J ζ).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_).trans
      (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
    have h6 : ((F : ℂ →L[ℝ] ℂ).comp (fderiv ℝ Q ζ) -
        (q ζ₀ * z) • ContinuousLinearMap.id ℝ ℂ) a = a.re * (frame (J ζ₀) v - q ζ₀ * z) +
          a.im * (frame (J ζ₀) (J ζ v) - q ζ₀ * z * I) := by
      have h7 : fderiv ℝ Q ζ a = a.re • v + a.im • J ζ v := by
        rw [← h5, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one, re_add_im]
      have h8 : (F : ℂ →L[ℝ] ℂ) (fderiv ℝ Q ζ a) =
          a.re * frame (J ζ₀) v + a.im * frame (J ζ₀) (J ζ v) := by
        rw [h7, map_add, map_smul, map_smul, real_smul, real_smul]
        rfl
      have h9 : a = a.re + a.im * I := (re_add_im a).symm
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply, h8,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      linear_combination -(q ζ₀ * z) * h9
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real]
    refine (add_le_add (mul_le_mul (abs_re_le_norm a) e1 (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (abs_im_le_norm a) e2 (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    simp only [ε]
    ring
  have hfd : ∀ᶠ ζ in 𝓝 ζ₀, HasFDerivAt (fun ζ => A⁻¹ * F (Q ζ - Q ζ₀))
      (A⁻¹ • (F : ℂ →L[ℝ] ℂ).comp (fderiv ℝ Q ζ)) ζ := by
    filter_upwards [hQ] with ζ hζ
    have h1 := (hζ.differentiableAt (one_pos.trans_le hn).ne').hasFDerivAt
    exact ((F : ℂ →L[ℝ] ℂ).hasFDerivAt.comp ζ (h1.sub_const _)).const_mul _
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := EmbeddedContact.exists_root (m := m) (n := n)
    (f := fun ζ => A⁻¹ * F (Q ζ - Q ζ₀)) (ζ₀ := ζ₀) hn (hQ.mono fun ζ hζ =>
      contDiffAt_const.mul (F.contDiff.contDiffAt.comp ζ (hζ.sub contDiffAt_const))) (by simp)
    ((hd.const_smul_left A⁻¹).congr' (hfd.mono fun ζ hζ => by
      change A⁻¹ • (_ - _) = fderiv ℝ (fun ζ => A⁻¹ * F (Q ζ - Q ζ₀)) ζ - _
      rw [hζ.fderiv, smul_sub, smul_smul]
      refine congrArg (fun c : ℂ => _ - c • ContinuousLinearMap.id ℝ ℂ) ?_
      simp only [A]
      field_simp) (EventuallyEq.refl _ _))
  refine ⟨φ, M.trans F.symm, h1, h2, h3, h4, h5, h6, fun ζ hζ => ?_⟩
  have h8 : F (Q ζ - Q ζ₀) = M (φ ζ ^ (m + 1)) := by
    rw [hM, ← h7 ζ hζ, mul_inv_cancel_left₀ hA]
  rw [ContinuousLinearEquiv.trans_apply, ← h8, F.symm_apply_apply, add_sub_cancel]

/-- **A curve in the plane** that is holomorphic for a field of structures is constant or has a
root. -/
theorem _root_.CauchyTransform.IsCurveAt.eventually_eq_or_exists_root {j : ℂ × ℂ → ℂ →L[ℝ] ℂ}
    {Q : ℂ → ℂ} {ζ₀ : ℂ} (hc : IsCurveAt j Q ζ₀) (hQ : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ ∞ Q ζ) :
    (∀ᶠ ζ in 𝓝 ζ₀, Q ζ = Q ζ₀) ∨ ∃ (l : ℕ) (φ : OpenPartialHomeomorph ℂ ℂ) (L : ℂ ≃L[ℝ] ℂ),
      0 < l ∧ ζ₀ ∈ φ.source ∧ φ ζ₀ = 0 ∧ ContDiffOn ℝ 1 φ φ.source ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧ ContDiffOn ℝ ∞ φ (φ.source \ {ζ₀}) ∧
      ContDiffOn ℝ ∞ φ.symm (φ.target \ {0}) ∧ ∀ ζ ∈ φ.source, Q ζ = Q ζ₀ + L (φ ζ ^ l) := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain h0 | ⟨m, q, -, -, -, hm⟩ := hc.eventually_eq_zero_or_exists_pow
  · obtain ⟨ζ, h1, h3⟩ := ((eventually_regular hc hne).and
      (eventually_nhdsWithin_of_eventually_nhds h0)).exists
    rw [h3] at h1
    exact absurd (h1.injective (a₁ := 1) (a₂ := 0) rfl) one_ne_zero
  · obtain ⟨φ, L, h1, h3⟩ := hc.exists_root hm (n := ∞) (by simp) hQ
    exact ⟨m + 1, φ, L, m.succ_pos, h1, h3⟩

/-- **A root** of a function that is holomorphic for a structure that depends on the point. -/
theorem exists_root_of_field {j : ℂ → ℂ →L[ℝ] ℂ} {Q : ℂ → ℂ} {ζ₀ : ℂ}
    (hQ : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ ∞ Q ζ) (hj : ContDiffAt ℝ 2 j ζ₀)
    (h2 : ∀ᶠ ζ in 𝓝 ζ₀, ∀ a, j ζ (j ζ a) = -a) (hpos : ∀ a, a ≠ 0 → 0 < (conj a * j ζ₀ a).im)
    (h : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ I = j ζ (fderiv ℝ Q ζ 1)) :
    (∀ᶠ ζ in 𝓝 ζ₀, Q ζ = Q ζ₀) ∨ ∃ (l : ℕ) (φ : OpenPartialHomeomorph ℂ ℂ) (L : ℂ ≃L[ℝ] ℂ),
      0 < l ∧ ζ₀ ∈ φ.source ∧ φ ζ₀ = 0 ∧ ContDiffOn ℝ 1 φ φ.source ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧ ContDiffOn ℝ ∞ φ (φ.source \ {ζ₀}) ∧
      ContDiffOn ℝ ∞ φ.symm (φ.target \ {0}) ∧ ∀ ζ ∈ φ.source, Q ζ = Q ζ₀ + L (φ ζ ^ l) :=
  IsCurveAt.eventually_eq_or_exists_root (j := fun p => j p.1) {
    smooth := hQ.self_of_nhds.of_le ENat.LEInfty.out
    field := hj.comp (ζ₀, Q ζ₀) contDiffAt_fst
    sq := (continuousAt_fst (p := (ζ₀, Q ζ₀))).eventually h2
    positive := hpos
    equation := h } hQ

variable {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} {l : ℂ → ℂ →L[ℝ] ℝ} {W Q : ℂ → ℂ} {ζ₀ : ℂ}

/-- **A root of the base curve.** -/
theorem IsFlowBoxCurve.exists_root (h : IsFlowBoxCurve j l W Q ζ₀) {m : ℕ}
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (L : ℂ ≃L[ℝ] ℂ), ζ₀ ∈ φ.source ∧ φ ζ₀ = 0 ∧
      ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      ContDiffOn ℝ n φ (φ.source \ {ζ₀}) ∧ ContDiffOn ℝ n φ.symm (φ.target \ {0}) ∧
      ∀ ζ ∈ φ.source, Q ζ = Q ζ₀ + L (φ ζ ^ (m + 1)) :=
  h.isCurveAt.exists_root hm (by exact_mod_cast hn)
    ((h.contDiffAt_base.of_le ENat.LEInfty.out).eventually (by simp))

end EmbeddedContact
