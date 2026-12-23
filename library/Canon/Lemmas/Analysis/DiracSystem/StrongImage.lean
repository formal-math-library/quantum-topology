/-
First order systems and mollifications: the uniform bound of the commutators.
-/
import Canon.Lemmas.Analysis.DiracSystem.Friedrichs

/-!
# Systems applied to mollifications

The commutators of a first order system with smooth coefficients and the mollifications are
bounded uniformly in square mean on functions with support in a compact set that have a square
integrable weak image, and the images of the mollifications of a smooth function converge to its
image.  No ellipticity is used.

## Main definitions

* `DiracSystem.applySystem v a u`: the function `∑ i, a i (∂ᵢ u)`.

## Main results

* `DiracSystem.IsWeakImage.exists_commutator_sq_le`: the uniform bound of the commutators.
* `DiracSystem.tendsto_applySystem_mollify`: the convergence for smooth functions.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology Convolution

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E} {a : ι → E → F →L[ℝ] F} {K : Set E}

/-- The image `∑ i, a i (∂ᵢ u)` of a differentiable function, the derivatives being taken along
the `v i`. -/
def applySystem (v : ι → E) (a : ι → E → F →L[ℝ] F) (u : E → F) (x : E) : F :=
  ∑ i, a i x (fderiv ℝ u x (v i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The image of a smooth function is smooth. -/
theorem contDiff_applySystem (ha : ∀ i, ContDiff ℝ ∞ (a i)) {u : E → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (applySystem v a u) :=
  ContDiff.sum fun i _ => (ha i).clm_apply (contDiff_fderiv_apply hu (v i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The image of a function with compact support has compact support. -/
theorem hasCompactSupport_applySystem {u : E → F} (hs : HasCompactSupport u) :
    HasCompactSupport (applySystem v a u) :=
  (hs.fderiv ℝ).mono' fun x hx => by
    by_contra hn
    exact hx (by simp [applySystem, image_eq_zero_of_notMem_tsupport hn])

/-- The weak image of a smooth function with compact support is its image. -/
theorem isWeakImage_applySystem (ha : ∀ i, ContDiff ℝ ∞ (a i)) {u : E → F}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    IsWeakImage μ v a u (applySystem v a u) := by
  intro ψ hψ hψs
  have hd : ∀ i, ∫ x, ⟪fderiv ℝ ψ x (v i), a i x (u x)⟫ ∂μ =
      -∫ x, (⟪ψ x, fderiv ℝ (a i) x (v i) (u x)⟫ + ⟪ψ x, a i x (fderiv ℝ u x (v i))⟫) ∂μ :=
    fun i => integral_inner_fderiv_eq (hψ.of_le (by simp)) (hu.of_le (by simp))
      ((ha i).of_le (by simp)) hψs (v i)
  have hu2 : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport hs
  have i1 : ∀ i, Integrable (fun x => ⟪fderiv ℝ ψ x (v i), a i x (u x)⟫) μ := fun i =>
    integrable_inner_test (contDiff_fderiv_apply hψ _).continuous (hψs.fderiv_apply ℝ _)
      (memLp_clm_apply hs.isCompact (ha i).continuous hu2 fun x hx =>
        image_eq_zero_of_notMem_tsupport hx)
  have i2 : ∀ i, Integrable (fun x => ⟪ψ x, fderiv ℝ (a i) x (v i) (u x)⟫) μ := fun i =>
    integrable_inner_test hψ.continuous hψs
      (memLp_clm_apply hs.isCompact (contDiff_fderiv_apply (ha i) _).continuous hu2 fun x hx =>
        image_eq_zero_of_notMem_tsupport hx)
  have i3 : ∀ i, Integrable (fun x => ⟪ψ x, a i x (fderiv ℝ u x (v i))⟫) μ := fun i =>
    integrable_inner_test hψ.continuous hψs
      (((ha i).clm_apply (contDiff_fderiv_apply hu (v i))).continuous.memLp_of_hasCompactSupport
        ((hs.fderiv ℝ).mono' fun x hx => by
          by_contra hn
          exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])))
  simp only [applySystem, inner_sum]
  rw [integral_finsetSum _ fun i _ => i3 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (i1 i) (i2 i), hd i, integral_add (i2 i) (i3 i)]
  ring

/-- The commutators of the system with the mollifications are bounded in square mean, uniformly
in the function and in the radius. -/
theorem IsWeakImage.exists_commutator_sq_le (hK : IsCompact K)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w f : E → F, IsWeakImage μ v a w f → MemLp w 2 μ →
      (∀ x ∉ K, w x = 0) → MemLp f 2 μ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      MemLp (fun x => applySystem v a (mollify μ ε w) x - mollify μ ε f x) 2 μ ∧
        ∫ x, ‖applySystem v a (mollify μ ε w) x - mollify μ ε f x‖ ^ 2 ∂μ ≤
          C * ∫ x, ‖w x‖ ^ 2 ∂μ := by
  obtain ⟨R, hR⟩ := (hK.cthickening (r := 1)).isBounded.subset_closedBall 0
  choose M hM using fun i => (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (((ha i).continuous_fderiv (by simp)).continuousOn)
  obtain ⟨C₀, hC₀, hC₀'⟩ := integral_norm_fderiv_mollifier (E := E) μ
  set A : ℝ := ∑ i, |M i| * ‖v i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨(A * C₀ + A) ^ 2, sq_nonneg _, fun w f h hw hw0 hf ε hε hε1 => ?_⟩
  set k : E → ℝ := fun t => A * ε * ‖fderiv ℝ (mollifier μ ε) t‖ + A * mollifier μ ε t
  have hρ : ContDiff ℝ ∞ (mollifier μ ε : E → ℝ) := contDiff_mollifier ε
  have hs : HasCompactSupport (mollifier μ ε : E → ℝ) := hasCompactSupport_mollifier hε
  have hDρc : Continuous fun t => ‖fderiv ℝ (mollifier μ ε : E → ℝ) t‖ :=
    (hρ.continuous_fderiv (by simp)).norm
  have hkc : Continuous k :=
    (continuous_const.mul hDρc).add (continuous_const.mul hρ.continuous)
  have hks : HasCompactSupport k := ((hs.fderiv ℝ).norm.mul_left).add hs.mul_left
  have hk0 : ∀ t, 0 ≤ k t := fun t => add_nonneg
    (mul_nonneg (mul_nonneg hA hε.le) (norm_nonneg _)) (mul_nonneg hA (mollifier_nonneg hε t))
  have hint : ∫ t, k t ∂μ = A * C₀ + A := by
    rw [integral_add ((hDρc.integrable_of_hasCompactSupport (hs.fderiv ℝ).norm).const_mul _)
      ((hρ.continuous.integrable_of_hasCompactSupport hs).const_mul _), integral_const_mul,
      integral_const_mul, integral_mollifier hε, hC₀' ε hε]
    field_simp
  have hc : Continuous fun x => applySystem v a (mollify μ ε w) x - mollify μ ε f x :=
    (contDiff_applySystem ha (contDiff_mollify hε (hw.locallyIntegrable one_le_two))).continuous.sub
      (contDiff_mollify hε (hf.locallyIntegrable one_le_two)).continuous
  have := integral_norm_sq_le_of_kernel hkc hks hk0 hw.norm hc.aestronglyMeasurable
    (h.norm_commutator_le hK ha hw hw0 hf hR hM hε hε1)
  rwa [hint] at this

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] in
/-- Mollification of a difference. -/
theorem mollify_sub_apply {ε : ℝ} {w w' : E → F} {x : E}
    (hw : Integrable (fun t => mollifier μ ε t • w (x - t)) μ)
    (hw' : Integrable (fun t => mollifier μ ε t • w' (x - t)) μ) :
    mollify μ ε (fun y => w y - w' y) x = mollify μ ε w x - mollify μ ε w' x := by
  simp only [mollify_apply, smul_sub]
  exact integral_sub hw hw'

/-- The mollification of a smooth function with compact support commutes with the derivatives. -/
theorem fderiv_mollify_of_contDiff {ε : ℝ} (hε : 0 < ε) {u : E → F} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (x e : E) :
    fderiv ℝ (mollify μ ε u) x e = mollify μ ε (fun y => fderiv ℝ u y e) x := by
  set L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hρc : Continuous (mollifier μ ε : E → ℝ) := (contDiff_mollifier ε).continuous
  have hd : HasFDerivAt (mollifier μ ε ⋆[L, μ] u) _ x :=
    hs.hasFDerivAt_convolution_right L hρc.locallyIntegrable (hu.of_le (by simp)) x
  have hint : Integrable
      (fun t => L.precompR E (mollifier μ ε t) (fderiv ℝ u (x - t))) μ :=
    (hasCompactSupport_mollifier hε).convolutionExists_left (L.precompR E) hρc
      (hu.continuous_fderiv (by simp)).locallyIntegrable x
  unfold mollify
  rw [← hL, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp [ContinuousLinearMap.precompR_apply, hL, convolution_def]

/-- The images of the mollifications of a smooth function with compact support converge to its
image in square mean. -/
theorem tendsto_applySystem_mollify (ha : ∀ i, ContDiff ℝ ∞ (a i)) {u : E → F}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Tendsto (fun ε : ℝ =>
      ∫ x, ‖applySystem v a (mollify μ ε u) x - applySystem v a u x‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  set K' : Set E := cthickening 1 (tsupport u)
  have hK' : IsCompact K' := hs.isCompact.cthickening
  choose M hM using fun i => hK'.exists_bound_of_continuousOn (ha i).continuous.continuousOn
  set d : ι → E → F := fun i y => fderiv ℝ u y (v i)
  have hd2 : ∀ i, MemLp (d i) 2 μ := fun i => by
    have hc : Continuous (d i) := (contDiff_fderiv_apply hu (v i)).continuous
    have hcs : HasCompactSupport (d i) := hs.fderiv_apply (𝕜 := ℝ) (v i)
    exact hc.memLp_of_hasCompactSupport hcs
  have hlim : Tendsto (fun ε : ℝ => (∑ i, |M i| ^ 2) *
      ∑ i, ∫ x, ‖mollify μ ε (d i) x - d i x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ∑ i, ∫ x, ‖mollify μ ε (d i) x - d i x‖ ^ 2 ∂μ)
        (𝓝[>] 0) (𝓝 (∑ _i : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ => tendsto_integral_norm_sq_mollify_sub (hd2 i)
    simpa only [Finset.sum_const_zero, mul_zero] using h0.const_mul (∑ i, |M i| ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hz : ∀ i, ∀ x ∉ K', mollify μ ε (d i) x - d i x = 0 := fun i x hx => by
    have h0 : ∀ y, ‖x - y‖ ≤ 1 → d i y = 0 := fun y hy => by
      have hy' : y ∉ tsupport u := fun h =>
        hx (mem_cthickening_of_dist_le x y 1 _ h (by rwa [dist_eq_norm]))
      simp [d, fderiv_of_notMem_tsupport ℝ hy']
    rw [mollify_eq_zero hε.1 fun y hy => h0 y (hy.le.trans hε.2), h0 x (by simp), sub_zero]
  have hpt : ∀ x, ‖applySystem v a (mollify μ ε u) x - applySystem v a u x‖ ^ 2 ≤
      (∑ i, |M i| ^ 2) * ∑ i, ‖mollify μ ε (d i) x - d i x‖ ^ 2 := fun x => by
    have he : applySystem v a (mollify μ ε u) x - applySystem v a u x =
        ∑ i, a i x (mollify μ ε (d i) x - d i x) := by
      simp [applySystem, d, fderiv_mollify_of_contDiff hε.1 hu hs, map_sub]
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    by_cases hx : x ∈ K'
    · exact ((a i x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hM i x hx).trans (le_abs_self _)) (norm_nonneg _))
    · simp [hz i x hx]
  have hi : ∀ i, Integrable (fun x => ‖mollify μ ε (d i) x - d i x‖ ^ 2) μ := fun i =>
    ((memLp_mollify hε.1 (hd2 i)).1.sub (hd2 i)).norm.integrable_sq
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]

end DiracSystem
