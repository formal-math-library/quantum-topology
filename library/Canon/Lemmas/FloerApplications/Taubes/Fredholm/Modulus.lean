/-
Functions of two variables with bounded Cauchy-Riemann derivative are equicontinuous.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The modulus of continuity of fields with bounded Cauchy-Riemann derivative

By the formula of Cauchy and Pompeiu a function of compact support on the plane is the convolution
of its Cauchy-Riemann derivative with the kernel `1 / (2 π u)`.  So it is Hölder continuous with the
exponent `1 / 2` and a constant that depends on a bound of the derivative and on the support.

## Main results

* `FarFloer.Taubes.exists_norm_sub_le_sqrt`: the Hölder bound on the plane.
* `FarFloer.Taubes.exists_dist_lt_norm_sub_le`: fields on an open set are equicontinuous on compact
  subsets.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- The kernel `|u| ^ (-3 / 2)`, cut off. -/
private def halfKernel (r : ℝ) : ℂ → ℝ := (closedBall 0 r).indicator fun u => (√‖u‖ ^ 3)⁻¹

private theorem integrable_halfKernel (r : ℝ) : Integrable (halfKernel r) := by
  refine (integrable_indicator_iff measurableSet_closedBall).2
    ((locallyIntegrable_of_norm_le_rpow (C := 1) (α := 3 / 2) (by simp [finrank_real_complex])
      (by norm_num [finrank_real_complex]) (ae_of_all _ fun u => ?_) ?_).integrableOn_isCompact
        (isCompact_closedBall 0 r))
  · rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg u),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg u)]
    norm_num
  · exact ((measurable_norm.sqrt.pow_const 3).inv).aestronglyMeasurable

/-- The difference of two values of the kernel `1 / u`. -/
private theorem norm_inv_sub_inv_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹ - b⁻¹‖ ≤ 2 * √‖a - b‖ * ((√‖a‖ ^ 3)⁻¹ + (√‖b‖ ^ 3)⁻¹) := by
  set s := √‖a‖
  set t := √‖b‖
  set d := √‖a - b‖
  have hs : 0 < s := Real.sqrt_pos.2 (norm_pos_iff.2 ha)
  have ht : 0 < t := Real.sqrt_pos.2 (norm_pos_iff.2 hb)
  have hs2 : ‖a‖ = s ^ 2 := (Real.sq_sqrt (norm_nonneg a)).symm
  have ht2 : ‖b‖ = t ^ 2 := (Real.sq_sqrt (norm_nonneg b)).symm
  have hd2 : ‖a - b‖ = d ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d ≤ s + t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := norm_sub_le a b
    nlinarith
  have h1 : ‖a⁻¹ - b⁻¹‖ = d ^ 2 / (s ^ 2 * t ^ 2) := by
    rw [inv_sub_inv ha hb, norm_div, norm_mul, ← hs2, ← ht2, ← hd2, norm_sub_rev]
  rw [h1, div_le_iff₀ (by positivity)]
  have h2 : 2 * d * ((s ^ 3)⁻¹ + (t ^ 3)⁻¹) * (s ^ 2 * t ^ 2) =
      d * (2 * (s ^ 3 + t ^ 3) / (s * t)) := by
    field_simp
    ring
  rw [h2, sq]
  refine mul_le_mul_of_nonneg_left (hd.trans ((le_div_iff₀ (by positivity)).2 ?_)) hd0
  nlinarith [mul_nonneg (add_pos hs ht).le (sq_nonneg (s - t))]

/-- **The Hölder bound.**  A function supported in a disc is Hölder continuous with the exponent
`1 / 2`, with a constant that depends on its Cauchy-Riemann derivative and on the disc. -/
theorem exists_norm_sub_le_sqrt (R : ℝ) : ∃ L, 0 ≤ L ∧ ∀ (φ : ℂ → ℂ) (C : ℝ), ContDiff ℝ 1 φ →
    tsupport φ ⊆ closedBall 0 R → (∀ z, ‖fderiv ℝ φ z 1 + I * fderiv ℝ φ z I‖ ≤ C) →
      ∀ w ∈ closedBall (0 : ℂ) R, ∀ w' ∈ closedBall (0 : ℂ) R,
        ‖φ w - φ w'‖ ≤ L * C * √‖w - w'‖ := by
  have hk := integrable_halfKernel (2 * R)
  refine ⟨∫ u, halfKernel (2 * R) u, integral_nonneg fun u => indicator_nonneg
    (fun u _ => by positivity) u, fun φ C hφ hs hC w hw w' hw' => ?_⟩
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport φ) hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set g : ℂ → ℂ := fun z => fderiv ℝ φ z 1 + I * fderiv ℝ φ z I
  have hg0 (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) R) : g z = 0 := by
    have h1 : fderiv ℝ φ z = 0 := by
      have h2 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
      rw [h2.fderiv_eq]
      exact fderiv_const_apply 0
    simp [g, h1]
  have hgc : Continuous g := ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (continuous_const.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hgs : HasCompactSupport g := .intro (isCompact_closedBall 0 R) hg0
  have hi (w : ℂ) : Integrable fun x => (w - x)⁻¹ * g x := by
    have h1 := FloerAnalysis.locallyIntegrable_inv.integrable_smul_right_of_hasCompactSupport
      (hgc.comp (continuous_const.sub continuous_id : Continuous fun u : ℂ => w - u))
        (hgs.comp_homeomorph (Homeomorph.subLeft w))
    simpa using h1.comp_sub_left w
  have hint (w : ℂ) : ∫ x, (w - x)⁻¹ * g x = 2 * Real.pi * φ w := by
    rw [← FloerAnalysis.integral_inv_mul_dbar hφ hc w, ← integral_sub_left_eq_self _ volume w]
    simp [g]
  set k := halfKernel (2 * R)
  have hk' (w x : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) (hx : x ∈ closedBall (0 : ℂ) R) :
      k (w - x) = (√‖w - x‖ ^ 3)⁻¹ := indicator_of_mem (by
        rw [mem_closedBall_zero_iff] at hw hx ⊢
        linarith [norm_sub_le w x]) _
  have h1 : ‖∫ x, ((w - x)⁻¹ * g x - (w' - x)⁻¹ * g x)‖ ≤
      ∫ x, 2 * √‖w - w'‖ * C * (k (w - x) + k (w' - x)) := by
    refine norm_integral_le_of_norm_le
      (((hk.comp_sub_left w).add (hk.comp_sub_left w')).const_mul _) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton w),
      compl_mem_ae_iff.2 (measure_singleton w')] with x hx hx'
    by_cases hxR : x ∈ closedBall (0 : ℂ) R
    · rw [← sub_mul, norm_mul, hk' w x hw hxR, hk' w' x hw' hxR]
      have h2 := norm_inv_sub_inv_le (sub_ne_zero.2 (Ne.symm hx)) (sub_ne_zero.2 (Ne.symm hx'))
      rw [sub_sub_sub_cancel_right] at h2
      calc _ ≤ 2 * √‖w - w'‖ * ((√‖w - x‖ ^ 3)⁻¹ + (√‖w' - x‖ ^ 3)⁻¹) * C :=
            mul_le_mul h2 (hC x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hg0 x hxR, mul_zero, mul_zero, sub_zero, norm_zero]
      have h3 (u : ℂ) : 0 ≤ k u := indicator_nonneg (fun u _ => by positivity) u
      have := add_nonneg (h3 (w - x)) (h3 (w' - x))
      positivity
  rw [integral_sub (hi w) (hi w'), hint, hint, ← mul_sub, norm_mul, integral_const_mul,
    integral_add (hk.comp_sub_left w) (hk.comp_sub_left w'), integral_sub_left_eq_self k,
    integral_sub_left_eq_self k] at h1
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_ofNat]
  rw [h2] at h1
  nlinarith [Real.pi_gt_three, norm_nonneg (φ w - φ w')]

/-- The Cauchy-Riemann derivative in terms of the total derivative. -/
theorem dbarField_eq {f : ℝ → ℝ → ℂ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) q) : dbarField f q.1 q.2 =
      fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (1, 0) +
        I * fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (0, 1) := by
  have h1 := (hf.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, q.2)) q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h2 := (hf.hasFDerivAt.comp_hasDerivAt (f := fun t => (q.1, t)) q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  exact congrArg₂ (fun a b => a + I * b) h1 h2

/-- **Equicontinuity.**  Bounded fields on an open set with bounded Cauchy-Riemann derivative are
equicontinuous on compact subsets. -/
theorem exists_dist_lt_norm_sub_le {K Ω : Set (ℝ × ℝ)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ f : ℝ → ℝ → ℂ,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) Ω → (∀ q ∈ Ω, ‖f q.1 q.2‖ ≤ 1) →
      (∀ q ∈ Ω, ‖dbarField f q.1 q.2‖ ≤ 1) →
        ∀ q ∈ K, ∀ q' ∈ K, dist q q' < δ → ‖f q.1 q.2 - f q'.1 q'.2‖ ≤ ε := by
  obtain ⟨K', hK', hKK', hK'Ω⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) hK.isClosed hKK'
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hs : tsupport χ ⊆ K' :=
    closure_minimal (fun q hq => by_contra fun h => hq (hχ0 q h)) hK'.isClosed
  have hcs : HasCompactSupport χ := hK'.of_isClosed_subset (isClosed_tsupport χ) hs
  obtain ⟨M, hM⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hχs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ :=
    (hK'.image equivRealProdCLM.symm.continuous).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨L, hL, h⟩ := exists_norm_sub_le_sqrt R
  refine ⟨(ε / (L * (1 + 2 * M) + 1)) ^ 2 / 2, by positivity, fun f hf h1 h2 q hq q' hq' hqq' => ?_⟩
  set G : ℝ × ℝ → ℂ := fun q => χ q • f q.1 q.2
  have hG0 (q : ℝ × ℝ) (hq : q ∉ K') : G =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hq] with p hp
    simp only [G, hχ0 p hp, zero_smul]
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ K'
    · exact hχs.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds (hK'Ω hq)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hG0 q hq)
  have hGd (q : ℝ × ℝ) : ‖fderiv ℝ G q (1, 0) + I * fderiv ℝ G q (0, 1)‖ ≤ 1 + 2 * M := by
    by_cases hq : q ∈ K'
    · have hfd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) q :=
        (hf.contDiffAt (hΩ.mem_nhds (hK'Ω hq))).differentiableAt (by simp)
      have h3 (v : ℝ × ℝ) : fderiv ℝ G q v = χ q • fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q v +
          fderiv ℝ χ q v • f q.1 q.2 := by
        rw [show G = fun q => χ q • (fun q : ℝ × ℝ => f q.1 q.2) q from rfl,
          fderiv_fun_smul (hχs.differentiable (by simp) q) hfd]
        rfl
      have h4 : fderiv ℝ G q (1, 0) + I * fderiv ℝ G q (0, 1) = χ q • dbarField f q.1 q.2 +
          (fderiv ℝ χ q (1, 0) • f q.1 q.2 + I * (fderiv ℝ χ q (0, 1) • f q.1 q.2)) := by
        rw [dbarField_eq hfd, h3, h3, smul_add, mul_add, mul_smul_comm]
        abel
      have h5 (v : ℝ × ℝ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ q v • f q.1 q.2‖ ≤ M := by
        rw [norm_smul, ← mul_one M]
        refine mul_le_mul ?_ (h1 q (hK'Ω hq)) (norm_nonneg _) hM0
        exact ((fderiv ℝ χ q).le_of_opNorm_le (hM q) v).trans_eq (by rw [hv, mul_one])
      have h6 : ‖χ q • dbarField f q.1 q.2‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hχ q).1]
        exact mul_le_one₀ (hχ q).2 (norm_nonneg _) (h2 q (hK'Ω hq))
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add h6 ((norm_add_le _ _).trans ?_))
      rw [norm_mul, norm_I, one_mul, two_mul]
      exact add_le_add (h5 _ (by simp)) (h5 _ (by simp))
    · rw [(hG0 q hq).fderiv_eq, fderiv_const_apply]
      simpa using show 0 ≤ 1 + 2 * M by positivity
  set F : ℂ → ℂ := G ∘ equivRealProdCLM
  have hFd (z v : ℂ) : fderiv ℝ F z v = fderiv ℝ G (equivRealProdCLM z) (equivRealProdCLM v) := by
    rw [equivRealProdCLM.comp_right_fderiv]
    rfl
  have key := h F (1 + 2 * M) ((hG.comp equivRealProdCLM.contDiff).of_le (by simp)) ?_
    (fun z => by simpa [hFd] using hGd (equivRealProdCLM z))
    (equivRealProdCLM.symm q) (hR (mem_image_of_mem _ (interior_subset (hKK' hq))))
    (equivRealProdCLM.symm q') (hR (mem_image_of_mem _ (interior_subset (hKK' hq'))))
  · have hF (q : ℝ × ℝ) (hq : q ∈ K) : F (equivRealProdCLM.symm q) = f q.1 q.2 := by
      simp [F, G, hχ1.self_of_nhdsSet q hq]
    rw [hF q hq, hF q' hq'] at key
    set η := ε / (L * (1 + 2 * M) + 1)
    have h3 : √‖equivRealProdCLM.symm q - equivRealProdCLM.symm q'‖ ≤ η := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [dist_eq_norm, Prod.norm_def, max_lt_iff] at hqq'
      rw [← map_sub]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have h4 := hqq'.1
      have h5 := hqq'.2
      rw [Real.norm_eq_abs] at h4 h5
      simp only [equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
      linarith
    calc _ ≤ L * (1 + 2 * M) * η := key.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ ≤ (L * (1 + 2 * M) + 1) * η :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  · refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have h3 : equivRealProdCLM z ∈ K' := by_contra fun h3 => hz (hG0 _ h3).self_of_nhds
    exact equivRealProdCLM.symm_apply_apply z ▸ hR (mem_image_of_mem _ h3)

end FarFloer.Taubes
