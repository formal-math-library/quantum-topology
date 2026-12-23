/-
Values taken near a singular point whose second derivative leaves the image.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Consequences of a nondegenerate second derivative

For a map that depends on a parameter, the second order expansion holds uniformly at nearby
points.  Hence, where the second derivative along the kernel of the derivative leaves the image,
the point is isolated in its fibre, and for a map of the plane into three-space with a derivative
of rank one no three nearby points have one value.

## Main results

* `eventually_taylor_two`: the expansion.
* `eventually_eq_of_secondOrder`: the point is isolated in its fibre.
* `exists_kernelSign`, `eventually_inner_mul_pos`: the signs at two nearby points with one value;
* `eventually_not_three_of_secondOrder`: no three nearby points have one value.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the variable, at a parameter and a point. -/
def derivSnd (f : P × E → F) (q : P × E) : E →L[ℝ] F :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ P E)

/-- The second derivative in the variable, at a parameter and a point. -/
def derivSndSnd (f : P × E → F) (q : P × E) : E →L[ℝ] E →L[ℝ] F :=
  (fderiv ℝ (derivSnd f) q).comp (ContinuousLinearMap.inr ℝ P E)

variable {f : P × E → F} {q₀ : P × E} (hf : ContDiffAt ℝ 2 f q₀)

include hf

/-- The derivative in the variable is strictly differentiable. -/
theorem hasStrictFDerivAt_derivSnd :
    HasStrictFDerivAt (derivSnd f) (fderiv ℝ (derivSnd f) q₀) q₀ :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const).hasStrictFDerivAt (by simp)

/-- Near the point it is the derivative of the slice. -/
theorem eventually_hasFDerivAt_slice :
    ∀ᶠ q in 𝓝 q₀, HasFDerivAt (fun y => f (q.1, y)) (derivSnd f q) q.2 := by
  filter_upwards [hf.eventually (by simp)] with q hq
  exact (hq.differentiableAt (by simp)).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)

/-- Its derivative in the variable is that of the slice. -/
theorem derivSndSnd_eq :
    derivSndSnd f q₀ = fderiv ℝ (fderiv ℝ fun y => f (q₀.1, y)) q₀.2 := by
  have h1 : (fderiv ℝ fun y => f (q₀.1, y)) =ᶠ[𝓝 q₀.2] fun y => derivSnd f (q₀.1, y) :=
    ((Continuous.prodMk_right q₀.1).tendsto q₀.2 |>.eventually
      (eventually_hasFDerivAt_slice hf)).mono fun y hy => hy.fderiv
  rw [h1.fderiv_eq]
  exact (((hasStrictFDerivAt_derivSnd hf).hasFDerivAt.comp q₀.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀.1 q₀.2)).fderiv).symm

/-- It is symmetric. -/
theorem derivSndSnd_symm (u v : E) : derivSndSnd f q₀ u v = derivSndSnd f q₀ v u := by
  rw [derivSndSnd_eq hf]
  exact (hf.comp q₀.2 (contDiffAt_const.prodMk contDiffAt_id)).isSymmSndFDerivAt (by simp) u v

/-- **The expansion to second order**, uniform in the parameter and the base point. -/
theorem eventually_taylor_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : (P × E) × E in 𝓝 (q₀, q₀.2),
      ‖f (z.1.1, z.2) - f z.1 - derivSnd f z.1 (z.2 - z.1.2) -
          (2⁻¹ : ℝ) • derivSndSnd f q₀ (z.2 - z.1.2) (z.2 - z.1.2)‖ ≤
        ε * ‖z.2 - z.1.2‖ * ‖z.2 - z.1.2‖ := by
  have hG := hasStrictFDerivAt_iff_isLittleO.1 (hasStrictFDerivAt_derivSnd hf) |>.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hG.and
    ((continuousAt_fst.eventually (eventually_hasFDerivAt_slice hf)) :
      ∀ᶠ p : (P × E) × (P × E) in 𝓝 (q₀, q₀), HasFDerivAt (fun y => f (p.1.1, y))
        (derivSnd f p.1) p.1.2))
  filter_upwards [Metric.ball_mem_nhds ((q₀, q₀.2) : (P × E) × E) hr] with ⟨⟨p, m⟩, y⟩ hz
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
  obtain ⟨⟨hp, hm⟩, hy⟩ := hz
  set H := derivSndSnd f q₀ with hH
  let g : E → F := fun y' => f (p, y') - derivSnd f (p, m) (y' - m) -
    (2⁻¹ : ℝ) • H (y' - m) (y' - m)
  have hseg : ∀ y' ∈ segment ℝ m y, dist (((p, y'), (p, m)) : (P × E) × (P × E)) (q₀, q₀) < r :=
    fun y' hy' => by
      have := (convex_ball q₀.2 r).segment_subset hm hy hy'
      simp only [Prod.dist_eq, max_lt_iff]
      exact ⟨⟨hp, this⟩, hp, hm⟩
  have hd : ∀ y' ∈ segment ℝ m y, HasFDerivAt g
      (derivSnd f (p, y') - derivSnd f (p, m) - H (y' - m)) y' := by
    intro y' hy'
    have h1 : HasFDerivAt (fun y' => f (p, y')) (derivSnd f (p, y')) y' :=
      (hball (hseg y' hy')).2
    have h2 : HasFDerivAt (fun y' => derivSnd f (p, m) (y' - m)) (derivSnd f (p, m)) y' :=
      (derivSnd f (p, m)).hasFDerivAt.comp y' ((hasFDerivAt_id y').sub_const m)
    have h3 : HasFDerivAt (fun y' => (2⁻¹ : ℝ) • H (y' - m) (y' - m)) (H (y' - m)) y' := by
      have h := ((H.hasFDerivAt.comp y' ((hasFDerivAt_id y').sub_const m)).clm_apply
        ((hasFDerivAt_id y').sub_const m)).const_smul (2⁻¹ : ℝ)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      simp [hH, derivSndSnd_symm hf u, smul_add, ← add_smul]
      norm_num
    exact (h1.sub h2).sub h3
  have hmv := (convex_segment m y).norm_image_sub_le_of_norm_fderiv_le (f := g)
    (fun y' hy' => (hd y' hy').differentiableAt) (C := ε * ‖y - m‖) (fun y' hy' => by
      rw [(hd y' hy').fderiv]
      have h := (hball (hseg y' hy')).1
      rw [show ((p, y') : P × E) - (p, m) = (0, y' - m) by simp] at h
      have hn : ‖((0 : P), y' - m)‖ ≤ ‖y - m‖ := by
        simp only [Prod.norm_def, norm_zero]
        exact max_le (norm_nonneg _) (norm_sub_le_of_mem_segment hy')
      exact h.trans (mul_le_mul_of_nonneg_left hn hε.le))
    (left_mem_segment ℝ m y) (right_mem_segment ℝ m y)
  refine le_trans (le_of_eq (congrArg norm ?_)) hmv
  simp only [g, sub_self, map_zero, smul_zero, sub_zero]
  abel

/-- Two nearby points with one value differ in a direction in which the derivative is small. -/
theorem eventually_eq_of_direction {u₀ : E} (hu₀ : derivSnd f q₀ u₀ ≠ 0) :
    ∀ᶠ z : ((P × E) × E) × E in 𝓝 ((q₀, q₀.2), u₀), ‖z.2‖ = 1 →
      f (z.1.1.1, z.1.2) = f z.1.1 → z.1.2 - z.1.1.2 = ‖z.1.2 - z.1.1.2‖ • z.2 →
        z.1.2 = z.1.1.2 := by
  set H := derivSndSnd f q₀ with hH
  have hGc : ContinuousAt (fun z : ((P × E) × E) × E => derivSnd f z.1.1 z.2)
      ((q₀, q₀.2), u₀) :=
    ((hasStrictFDerivAt_derivSnd hf).continuousAt.comp_of_eq
      (continuous_fst.fst.continuousAt) rfl).clm_apply continuousAt_snd
  have hlt : ∀ᶠ z : ((P × E) × E) × E in 𝓝 ((q₀, q₀.2), u₀),
      ‖z.1.2 - z.1.1.2‖ * (1 + ‖H‖) < ‖derivSnd f z.1.1 z.2‖ :=
    (((continuous_fst.snd.sub continuous_fst.fst.snd).norm.mul
      continuous_const).continuousAt).eventually_lt hGc.norm (by simpa using hu₀)
  filter_upwards [hlt, continuousAt_fst.eventually (eventually_taylor_two hf one_pos)]
    with z hlt hz hu hfz hdir
  by_contra hne
  set ρ := ‖z.1.2 - z.1.1.2‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [hfz, sub_self, zero_sub, hdir] at hz
  have h1 : ‖derivSnd f z.1.1 (ρ • z.2)‖ ≤ 1 * ρ * ρ + 2⁻¹ * (‖H‖ * ρ * ρ) := by
    have h2 := norm_sub_norm_le (-derivSnd f z.1.1 (ρ • z.2))
      ((2⁻¹ : ℝ) • H (ρ • z.2) (ρ • z.2))
    have h3 := H.le_opNorm₂ (ρ • z.2) (ρ • z.2)
    rw [norm_smul ρ, Real.norm_of_nonneg hρ0.le, hu, mul_one] at h3
    rw [norm_neg, norm_smul (2⁻¹ : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at h2
    linarith
  rw [map_smul, norm_smul, Real.norm_of_nonneg hρ0.le] at h1
  nlinarith [mul_lt_mul_of_pos_left hlt hρ0, mul_nonneg (norm_nonneg H) (mul_nonneg hρ0.le hρ0.le)]

variable [FiniteDimensional ℝ E]

/-- **An isolated point of a fibre.**  If along the kernel of the derivative the second derivative
leaves the image, the point is isolated in its fibre. -/
theorem eventually_eq_of_secondOrder [FiniteDimensional ℝ F]
    (h : ∀ w, w ≠ 0 → derivSnd f q₀ w = 0 → ∀ z, derivSnd f q₀ z + derivSndSnd f q₀ w w ≠ 0) :
    ∀ᶠ y in 𝓝 q₀.2, f (q₀.1, y) = f q₀ → y = q₀.2 := by
  set G := derivSnd f q₀ with hG
  set H := derivSndSnd f q₀ with hH
  have key : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ᶠ z : E × E in 𝓝 (q₀.2, u),
      f (q₀.1, z.1) = f q₀ → z.1 - q₀.2 = ‖z.1 - q₀.2‖ • z.2 → z.1 = q₀.2 := by
    intro u hu
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
    have hin : Tendsto (fun z : E × E => (q₀, z.1)) (𝓝 (q₀.2, u)) (𝓝 (q₀, q₀.2)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_fst
    by_cases hGu : G u = 0
    swap
    · have ht : Tendsto (fun z : E × E => ((q₀, z.1), z.2)) (𝓝 (q₀.2, u))
          (𝓝 ((q₀, q₀.2), u)) :=
        (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
      filter_upwards [ht.eventually (eventually_eq_of_direction hf hGu)] with z hz hfz hdir
      rcases eq_or_ne z.1 q₀.2 with h | h
      · exact h
      · refine hz ?_ hfz hdir
        have hn := congrArg norm hdir
        rw [norm_smul, norm_norm] at hn
        exact (mul_right_eq_self₀.1 hn.symm).resolve_right (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
    -- a functional that kills the part of first order but not the expansion at `u`
    obtain ⟨φ, hφG, hφ⟩ : ∃ φ : F →L[ℝ] ℝ, φ ∘L G = 0 ∧ φ (H u u) ≠ 0 := by
      have hnot : H u u ∉ LinearMap.range (G : E →ₗ[ℝ] F) := fun ⟨z, hz⟩ =>
        h u hu0 hGu (-z) (by rw [map_neg]; exact neg_add_eq_zero.2 hz)
      obtain ⟨ψ, hψ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
      exact ⟨LinearMap.toContinuousLinearMap ψ,
        ContinuousLinearMap.ext fun x => hker ⟨x, rfl⟩, hψ⟩
    set k := |φ (H u u)| with hk
    have hk0 : 0 < k := abs_pos.2 hφ
    have hc : ∀ᶠ z : E × E in 𝓝 (q₀.2, u), k / 2 < |φ (H z.2 z.2)| := by
      refine continuousAt_const.eventually_lt
        (φ.continuous.comp ((H.continuous.comp continuous_snd).clm_apply continuous_snd)
          ).abs.continuousAt ?_
      show k / 2 < |φ (H u u)|
      linarith
    have hε : 0 < k / (8 * (‖φ‖ + 1)) := by positivity
    filter_upwards [hin.eventually (eventually_taylor_two hf hε), hc] with z hz hlt hfz hdir
    by_contra hne
    set ρ := ‖z.1 - q₀.2‖ with hρ
    have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    simp only [hfz, sub_self, zero_sub] at hz
    rw [hdir] at hz
    have h1 := φ.le_opNorm (-G (ρ • z.2) - (2⁻¹ : ℝ) • H (ρ • z.2) (ρ • z.2))
    have h0 : φ (G (ρ • z.2)) = 0 := DFunLike.congr_fun hφG _
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg φ))
    rw [map_sub, map_neg, h0, neg_zero, zero_sub, map_smul, norm_neg] at h2
    simp only [map_smul, smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hρ0, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h2
    have h3 : ‖φ‖ * (k / (8 * (‖φ‖ + 1))) ≤ k / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg φ]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hρ0.le hρ0.le),
      mul_lt_mul_of_pos_right hlt (mul_pos hρ0 hρ0)]
  have h' : ∀ᶠ y in 𝓝 q₀.2, ∀ u ∈ Metric.sphere (0 : E) 1,
      f (q₀.1, y) = f q₀ → y - q₀.2 = ‖y - q₀.2‖ • u → y = q₀.2 :=
    (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually key
  filter_upwards [h'] with y hy hfy
  by_contra hne
  have hn : (0 : ℝ) < ‖y - q₀.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine hne (hy (‖y - q₀.2‖⁻¹ • (y - q₀.2)) ?_ hfy ?_)
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

omit hf

variable {f : P × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
  {q₀ : P × EuclideanSpace ℝ (Fin 2)}

/-- In the plane a unit vector and its quarter turn are an orthonormal frame. -/
theorem exists_quarterTurn {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ∀ x, x = ⟪w, x⟫ • w + ⟪v, x⟫ • v ∧
      ⟪w, x⟫ ^ 2 + ⟪v, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : v 0 * v 0 + v 1 * v 1 = 1 := by
    have h := real_inner_self_eq_norm_sq v
    rw [hv, PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [sq] using h
  refine ⟨!₂[-v 1, v 0], ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp
    linarith
  · ext i
    fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
    · linear_combination -(x 0) * h1
    · linear_combination -(x 1) * h1
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * h1

/-- Two nearby points with one value differ along the kernel in the sense given by a functional
that kills the image and is positive on the second derivative. -/
theorem eventually_inner_mul_neg (hf : ContDiffAt ℝ 2 f q₀) {v w u : EuclideanSpace ℝ (Fin 2)}
    {lam : P × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hframe : ∀ x, x = ⟪w, x⟫ • w + ⟪v, x⟫ • v ∧ ⟪w, x⟫ ^ 2 + ⟪v, x⟫ ^ 2 = ‖x‖ ^ 2)
    (hGv : derivSnd f q₀ v = 0) (hd : derivSnd f q₀ w ≠ 0) (hlamc : ContinuousAt lam q₀)
    (hlamw : ∀ᶠ q in 𝓝 q₀, lam q (derivSnd f q w) = 0)
    (hlamH : lam q₀ (derivSndSnd f q₀ v v) = 1) (hu : ‖u‖ = 1) :
    ∀ᶠ z : ((P × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) in 𝓝 ((q₀, q₀.2), u), ‖z.2‖ = 1 →
      f (z.1.1.1, z.1.2) = f z.1.1 → z.1.2 ≠ z.1.1.2 →
        z.1.2 - z.1.1.2 = ‖z.1.2 - z.1.1.2‖ • z.2 →
          ⟪v, z.2⟫ * lam z.1.1 (derivSnd f z.1.1 v) < 0 := by
  set H := derivSndSnd f q₀ with hH
  by_cases hGu : derivSnd f q₀ u = 0
  swap
  · exact (eventually_eq_of_direction hf hGu).mono fun z hz h1 h2 h3 h4 =>
      absurd (hz h1 h2 h4) h3
  have hwu : ⟪w, u⟫ = 0 := by
    have h0 := hGu
    rw [(hframe u).1, map_add, map_smul, map_smul, hGv, smul_zero, add_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_right hd
  have huH : lam q₀ (H u u) = 1 := by
    have hb : ⟪v, u⟫ ^ 2 = 1 := by
      have := (hframe u).2
      rw [hwu, hu] at this
      linarith
    have hu' : u = ⟪v, u⟫ • v := by simpa [hwu] using (hframe u).1
    rw [hu']
    simp [hlamH, ← sq, hb]
  set L := ‖lam q₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hε : 0 < 1 / (8 * L) := by positivity
  have hl : ContinuousAt (fun z : ((P × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) => lam z.1.1) ((q₀, q₀.2), u) :=
    hlamc.comp_of_eq continuous_fst.fst.continuousAt rfl
  have hc1 := continuousAt_const.eventually_lt (hl.clm_apply
    ((H.continuous.comp continuous_snd).clm_apply continuous_snd).continuousAt)
    (show (1 : ℝ) / 2 < lam q₀ (H u u) by rw [huH]; norm_num)
  have hc2 := hl.norm.eventually_lt continuousAt_const (show ‖lam q₀‖ < L from lt_add_one _)
  have hc3 := (continuous_fst.fst.tendsto ((q₀, q₀.2), u)).eventually hlamw
  filter_upwards [hc1, hc2, hc3, continuousAt_fst.eventually (eventually_taylor_two hf hε)]
    with z hz1 hz2 hz3 hz hu' hfz hne hdir
  set ρ := ‖z.1.2 - z.1.1.2‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [hfz, sub_self, zero_sub, hdir] at hz
  have hkill : lam z.1.1 (derivSnd f z.1.1 z.2) =
      ⟪v, z.2⟫ * lam z.1.1 (derivSnd f z.1.1 v) := by
    conv_lhs => rw [(hframe z.2).1]
    simp [hz3]
  have h1 := ((lam z.1.1).le_opNorm _).trans
    (mul_le_mul hz2.le hz (norm_nonneg _) hL0.le)
  simp only [map_sub, map_neg, map_smul, smul_apply, smul_eq_mul, hkill, Real.norm_eq_abs] at h1
  have h2 : L * (1 / (8 * L) * ρ * ρ) = ρ * ρ / 8 := by field_simp
  rw [h2] at h1
  have h3 : ρ * ρ * (1 / 2) < ρ * ρ * lam z.1.1 (H z.2 z.2) :=
    mul_lt_mul_of_pos_left hz1 (mul_pos hρ0 hρ0)
  by_contra hcon
  have h5 := mul_nonneg hρ0.le (not_lt.1 hcon)
  linarith [(abs_le.1 h1).1, mul_self_nonneg ρ]

/-- **Two points with one value near a fold.**  At a point at which the derivative has rank one
and the second derivative along its kernel leaves its image, some function with non-zero
derivative along the kernel takes opposite signs at two nearby points with one value, negative at
the one that is further along the kernel. -/
theorem exists_kernelSign (hf : ContDiffAt ℝ 2 f q₀) (hD : derivSnd f q₀ ≠ 0)
    (hinj : ¬ Function.Injective (derivSnd f q₀))
    (h : ∀ v, v ≠ 0 → derivSnd f q₀ v = 0 → ∀ z, derivSnd f q₀ z ≠ derivSndSnd f q₀ v v) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (φ : P × EuclideanSpace ℝ (Fin 2) → ℝ),
      ‖v‖ = 1 ∧ derivSnd f q₀ v = 0 ∧ φ q₀ = 0 ∧ ContDiffAt ℝ 1 φ q₀ ∧
      fderiv ℝ φ q₀ (0, v) = 1 ∧
      ∀ᶠ z : (P × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) in 𝓝 (q₀, q₀.2),
        f (z.1.1, z.2) = f z.1 → z.2 ≠ z.1.2 → ⟪v, z.2 - z.1.2⟫ * φ z.1 < 0 := by
  set G := derivSnd f with hG
  set H := derivSndSnd f q₀ with hH
  obtain ⟨v₁, hv₁0, hv₁⟩ : ∃ v, v ≠ 0 ∧ G q₀ v = 0 := by
    by_contra! hcon
    exact hinj ((injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => hcon x h0 hx)
  set v := ‖v₁‖⁻¹ • v₁ with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₁0)]
  have hGv : G q₀ v = 0 := by rw [hvdef, map_smul, hv₁, smul_zero]
  obtain ⟨w, hw, hframe⟩ := exists_quarterTurn hv
  set d := G q₀ w with hd_def
  have hd : d ≠ 0 := fun h0 => hD (ContinuousLinearMap.ext fun x => by
    rw [(hframe x).1, map_add, map_smul, map_smul, ← hd_def, h0, hGv, smul_zero, smul_zero,
      add_zero, zero_apply])
  set k := H v v - (⟪d, H v v⟫ / ⟪d, d⟫) • d with hk_def
  have hk : k ≠ 0 := fun h0 => h v (fun h1 => by simp [h1] at hv) hGv
    ((⟪d, H v v⟫ / ⟪d, d⟫) • w) (by rw [map_smul]; exact (sub_eq_zero.1 h0).symm)
  have hdk : ⟪k, d⟫ = 0 := by
    rw [hk_def, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.2 hd),
      real_inner_comm, sub_self]
  set ℓ₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ⟪d, d⟫⁻¹ • innerSL ℝ d with hℓ₁
  set ℓ₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ⟪k, k⟫⁻¹ • innerSL ℝ k with hℓ₂
  have h₁ : ℓ₁ d = 1 := by
    simp only [hℓ₁, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (inner_self_ne_zero.2 hd)
  have h₂ : ℓ₂ d = 0 := by simp [hℓ₂, hdk]
  have h₂H : ℓ₂ (H v v) = 1 := by
    have e : H v v = k + (⟪d, H v v⟫ / ⟪d, d⟫) • d := by rw [hk_def]; abel
    rw [e, map_add, map_smul, h₂, smul_zero, add_zero]
    simp only [hℓ₂, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (inner_self_ne_zero.2 hk)
  let lam : P × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun q =>
    ℓ₂ - (ℓ₂ (G q w) / ℓ₁ (G q w)) • ℓ₁
  have hGc : ContinuousAt G q₀ := (hasStrictFDerivAt_derivSnd hf).continuousAt
  have ha : ∀ (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ContinuousAt (fun q => ℓ (G q x)) q₀ := fun ℓ x =>
    ℓ.continuous.continuousAt.comp (hGc.clm_apply continuousAt_const)
  have hlamc : ContinuousAt lam q₀ := by
    have hr : ContinuousAt (fun q => ℓ₂ (G q w) / ℓ₁ (G q w)) q₀ :=
      (ha ℓ₂ w).div (ha ℓ₁ w) (by rw [← hd_def, h₁]; exact one_ne_zero)
    exact ContinuousAt.sub continuousAt_const (hr.smul continuousAt_const)
  have hlam0 : lam q₀ = ℓ₂ := by simp [lam, ← hd_def, h₂]
  -- the sign of the coordinate along the kernel
  have hlamw : ∀ᶠ q in 𝓝 q₀, lam q (G q w) = 0 := by
    filter_upwards [continuousAt_const.eventually_lt (ha ℓ₁ w)
      (show (0 : ℝ) < ℓ₁ (G q₀ w) by rw [← hd_def, h₁]; exact one_pos)] with q hq
    simp only [lam, sub_apply, smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hq.ne', sub_self]
  have key := fun u (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
    eventually_inner_mul_neg hf hframe hGv hd hlamc hlamw (by rw [hlam0]; exact h₂H)
      (mem_sphere_zero_iff_norm.1 hu)
  have pair : ∀ᶠ z : (P × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) in 𝓝 (q₀, q₀.2),
      f (z.1.1, z.2) = f z.1 → z.2 ≠ z.1.2 →
        ⟪v, z.2 - z.1.2⟫ * lam z.1 (G z.1 v) < 0 := by
    have h' : ∀ᶠ z : (P × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) in 𝓝 (q₀, q₀.2),
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u‖ = 1 →
          f (z.1.1, z.2) = f z.1 → z.2 ≠ z.1.2 → z.2 - z.1.2 = ‖z.2 - z.1.2‖ • u →
            ⟪v, u⟫ * lam z.1 (G z.1 v) < 0 :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).eventually_forall_of_forall_eventually key
    filter_upwards [h'] with z hz hfz hne
    have hn : (0 : ℝ) < ‖z.2 - z.1.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hu : ‖‖z.2 - z.1.2‖⁻¹ • (z.2 - z.1.2)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have := hz _ (mem_sphere_zero_iff_norm.2 hu) hu hfz hne
      (by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul])
    rw [real_inner_smul_right, mul_assoc] at this
    by_contra hcon
    exact this.not_ge (mul_nonneg (inv_nonneg.2 hn.le) (not_lt.1 hcon))
  refine ⟨v, fun q => lam q (G q v), hv, hGv, by simp [hGv], ?_, ?_, pair⟩
  all_goals
    have hG1 : ContDiffAt ℝ 1 G q₀ :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const
    have hℓ : ∀ (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        ContDiffAt ℝ 1 (fun q => ℓ (G q x)) q₀ := fun ℓ x =>
      ℓ.contDiff.contDiffAt.comp q₀ (hG1.clm_apply contDiffAt_const)
    have hr : ContDiffAt ℝ 1 (fun q => ℓ₂ (G q w) / ℓ₁ (G q w)) q₀ :=
      (hℓ ℓ₂ w).div (hℓ ℓ₁ w) (by rw [← hd_def, h₁]; exact one_ne_zero)
    have hφ : (fun q => lam q (G q v)) =
        fun q => ℓ₂ (G q v) - ℓ₂ (G q w) / ℓ₁ (G q w) * ℓ₁ (G q v) := by
      funext q
      simp [lam]
    rw [hφ]
  · exact (hℓ ℓ₂ v).sub (hr.mul (hℓ ℓ₁ v))
  · have hGd : HasFDerivAt G (fderiv ℝ G q₀) q₀ :=
      (hG1.differentiableAt one_ne_zero).hasFDerivAt
    have ha' := fun ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      ℓ.hasFDerivAt.comp q₀ (hGd.clm_apply (hasFDerivAt_const v q₀))
    have hd' : HasFDerivAt (fun q => ℓ₂ (G q v) - ℓ₂ (G q w) / ℓ₁ (G q w) * ℓ₁ (G q v)) _ q₀ :=
      (ha' ℓ₂).sub ((hr.differentiableAt one_ne_zero).hasFDerivAt.mul (ha' ℓ₁))
    rw [hd'.fderiv]
    simp only [← hd_def, hGv, map_zero, h₂, zero_div, zero_smul, add_zero, zero_add, sub_zero,
      ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
      zero_apply]
    exact h₂H

/-- Two nearby points with one value differ along the kernel, so a function whose derivative there
is not zero takes different values at them, the greater at the one further along. -/
theorem eventually_inner_mul_pos (hf : ContDiffAt ℝ 2 f q₀) (hD : derivSnd f q₀ ≠ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) (hGv : derivSnd f q₀ v = 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hg : HasStrictFDerivAt g g' q₀.2) (hgv : g' v ≠ 0) :
    ∀ᶠ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in 𝓝 (q₀.2, q₀.2),
      f (q₀.1, z.2) = f (q₀.1, z.1) → z.2 ≠ z.1 →
        0 < ⟪v, z.2 - z.1⟫ * (g z.2 - g z.1) * g' v := by
  obtain ⟨w, -, hframe⟩ := exists_quarterTurn hv
  have hd : derivSnd f q₀ w ≠ 0 := fun h0 => hD (ContinuousLinearMap.ext fun x => by
    rw [(hframe x).1, map_add, map_smul, map_smul, h0, hGv, smul_zero, smul_zero, add_zero,
      zero_apply])
  have key : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ᶠ z : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) in
        𝓝 ((q₀.2, q₀.2), u), ‖z.2‖ = 1 → f (q₀.1, z.1.2) = f (q₀.1, z.1.1) → z.1.2 ≠ z.1.1 →
          z.1.2 - z.1.1 = ‖z.1.2 - z.1.1‖ • z.2 →
            0 < ⟪v, z.2⟫ * (g z.1.2 - g z.1.1) * g' v := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    by_cases hGu : derivSnd f q₀ u = 0
    swap
    · have ht : Tendsto (fun z : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 2) => (((q₀.1, z.1.1), z.1.2), z.2)) (𝓝 ((q₀.2, q₀.2), u))
          (𝓝 ((q₀, q₀.2), u)) :=
        ((((continuous_const.prodMk continuous_fst.fst).prodMk continuous_fst.snd).prodMk
          continuous_snd)).tendsto _
      exact (ht.eventually (eventually_eq_of_direction hf hGu)).mono fun z hz h1 h2 h3 h4 =>
        absurd (hz h1 h2 h4) h3
    have hwu : ⟪w, u⟫ = 0 := by
      have h0 := hGu
      rw [(hframe u).1, map_add, map_smul, map_smul, hGv, smul_zero, add_zero] at h0
      exact (smul_eq_zero.1 h0).resolve_right hd
    have hb : ⟪v, u⟫ ^ 2 = 1 := by
      have := (hframe u).2
      rw [hwu, hu] at this
      linarith
    have hgu : g' u = ⟪v, u⟫ * g' v := by
      conv_lhs => rw [(hframe u).1, hwu, zero_smul, zero_add, map_smul, smul_eq_mul]
    have hc : 0 < ⟪v, u⟫ * g' u * g' v := by
      rw [hgu, show ⟪v, u⟫ * (⟪v, u⟫ * g' v) * g' v = ⟪v, u⟫ ^ 2 * (g' v * g' v) by ring, hb,
        one_mul]
      exact mul_self_pos.2 hgv
    set ε := ⟪v, u⟫ * g' u * g' v / (4 * |g' v|) with hε_def
    have hε : 0 < ε := div_pos hc (by positivity)
    have hlo := continuous_fst.tendsto ((q₀.2, q₀.2), u) |>.eventually
      ((hasStrictFDerivAt_iff_isLittleO.1 hg).def hε)
    have hcont : ∀ᶠ z : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) in 𝓝 ((q₀.2, q₀.2), u),
        ⟪v, u⟫ * g' u * g' v / 2 < ⟪v, z.2⟫ * g' z.2 * g' v :=
      continuousAt_const.eventually_lt (by fun_prop) (by linarith)
    have hnear : ∀ᶠ z : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) in 𝓝 ((q₀.2, q₀.2), u), |⟪v, z.2⟫| < 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
        show |⟪v, u⟫| < 2
        nlinarith [sq_abs ⟪v, u⟫, abs_nonneg ⟪v, u⟫])
    filter_upwards [hlo, hcont, hnear] with z hz hpos hbd hu' _ hne hdir
    set ρ := ‖z.1.2 - z.1.1‖ with hρ
    have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [← norm_neg, show -(g z.1.1 - g z.1.2 - g' (z.1.1 - z.1.2)) =
      g z.1.2 - g z.1.1 - g' (z.1.2 - z.1.1) by simp only [map_sub]; ring,
      norm_sub_rev z.1.1, hdir, map_smul, norm_smul, norm_norm, hu', mul_one, smul_eq_mul,
      Real.norm_eq_abs] at hz
    have h1 : |⟪v, z.2⟫ * g' v * (g z.1.2 - g z.1.1 - ρ * g' z.2)| ≤ 2 * |g' v| * (ε * ρ) := by
      rw [abs_mul, abs_mul]
      gcongr
    have h2 : 2 * |g' v| * (ε * ρ) = ρ * (⟪v, u⟫ * g' u * g' v / 2) := by
      have : |g' v| ≠ 0 := abs_ne_zero.2 hgv
      rw [hε_def]
      field_simp
      ring
    nlinarith [(abs_le.1 h1).1, mul_lt_mul_of_pos_left hpos hρ0]
  have h' : ∀ᶠ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in 𝓝 (q₀.2, q₀.2),
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u‖ = 1 →
        f (q₀.1, z.2) = f (q₀.1, z.1) → z.2 ≠ z.1 → z.2 - z.1 = ‖z.2 - z.1‖ • u →
          0 < ⟪v, u⟫ * (g z.2 - g z.1) * g' v :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).eventually_forall_of_forall_eventually key
  filter_upwards [h'] with z hz hfz hne
  have hn : (0 : ℝ) < ‖z.2 - z.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hu : ‖‖z.2 - z.1‖⁻¹ • (z.2 - z.1)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h0 := hz _ (mem_sphere_zero_iff_norm.2 hu) hu hfz hne
    (by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul])
  rw [real_inner_smul_right] at h0
  calc (0 : ℝ) < ‖z.2 - z.1‖ *
        (‖z.2 - z.1‖⁻¹ * ⟪v, z.2 - z.1⟫ * (g z.2 - g z.1) * g' v) := mul_pos hn h0
    _ = _ := by field_simp

/-- **No three points with one value.**  Near a point at which the derivative has rank one and the
second derivative along its kernel leaves its image, no three points have one value. -/
theorem eventually_not_three_of_secondOrder (hf : ContDiffAt ℝ 2 f q₀) (hD : derivSnd f q₀ ≠ 0)
    (hinj : ¬ Function.Injective (derivSnd f q₀))
    (h : ∀ v, v ≠ 0 → derivSnd f q₀ v = 0 → ∀ z, derivSnd f q₀ z ≠ derivSndSnd f q₀ v v) :
    ∀ᶠ z : P × (Fin 3 → EuclideanSpace ℝ (Fin 2)) in 𝓝 (q₀.1, fun _ => q₀.2),
      (∀ i j, f (z.1, z.2 i) = f (z.1, z.2 j)) → ¬ Function.Injective z.2 := by
  obtain ⟨v, φ, -, -, -, -, -, pair⟩ := exists_kernelSign hf hD hinj h
  -- one of three is between the others
  have hpair : ∀ i j : Fin 3, ∀ᶠ z : P × (Fin 3 → EuclideanSpace ℝ (Fin 2)) in
      𝓝 (q₀.1, fun _ => q₀.2), f (z.1, z.2 j) = f (z.1, z.2 i) → z.2 j ≠ z.2 i →
        ⟪v, z.2 j - z.2 i⟫ * φ (z.1, z.2 i) < 0 := fun i j => by
    have ht : Tendsto (fun z : P × (Fin 3 → EuclideanSpace ℝ (Fin 2)) => ((z.1, z.2 i), z.2 j))
        (𝓝 (q₀.1, fun _ => q₀.2)) (𝓝 (q₀, q₀.2)) :=
      ((continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).prodMk
        ((continuous_apply j).comp continuous_snd)).tendsto _
    exact ht.eventually pair
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hpair i)] with z hz heq hinj'
  have main : ∀ i j l : Fin 3, i ≠ j → j ≠ l → ⟪v, z.2 i⟫ ≤ ⟪v, z.2 j⟫ →
      ⟪v, z.2 j⟫ ≤ ⟪v, z.2 l⟫ → False := fun i j l hij hjl h1 h2 => by
    have a := hz j i (heq i j) fun h => hij (hinj' h)
    have b := hz j l (heq l j) fun h => hjl (hinj' h).symm
    rw [inner_sub_right] at a b
    rcases le_total 0 (φ (z.1, z.2 j)) with h | h
    · exact b.not_ge (mul_nonneg (sub_nonneg.2 h2) h)
    · exact a.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h1) h)
  rcases le_total ⟪v, z.2 0⟫ ⟪v, z.2 1⟫ with h01 | h01 <;>
    rcases le_total ⟪v, z.2 1⟫ ⟪v, z.2 2⟫ with h12 | h12 <;>
      rcases le_total ⟪v, z.2 0⟫ ⟪v, z.2 2⟫ with h02 | h02
  · exact main 0 1 2 (by decide) (by decide) h01 h12
  · exact main 0 1 2 (by decide) (by decide) h01 h12
  · exact main 0 2 1 (by decide) (by decide) h02 h12
  · exact main 2 0 1 (by decide) (by decide) h02 h01
  · exact main 1 0 2 (by decide) (by decide) h01 h02
  · exact main 1 2 0 (by decide) (by decide) h12 h02
  · exact main 2 1 0 (by decide) (by decide) h12 h01
  · exact main 2 1 0 (by decide) (by decide) h12 h01
