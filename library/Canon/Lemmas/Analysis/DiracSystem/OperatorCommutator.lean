/-
First order operators and mollifications of smooth functions with compact support.
-/
import Canon.Lemmas.Analysis.DiracSystem.StrongImage
import Canon.Lemmas.Analysis.DiracSystem.Compact

/-!
# First order operators and mollifications

For a first order operator with smooth coefficients and a smooth function with compact support,
the image of the mollification differs from the mollification of the image by at most a multiple
of the function in square mean, tends to it as the radius tends to zero, and for a fixed radius
the mollification of the image is bounded pointwise by the function in square mean.

## Main definitions

* `DiracSystem.applyOperator v a b u`: the function `∑ i, a i (∂ᵢ u) + b u`.
* `DiracSystem.cutoffTerm v a χ u`: the function `∑ i, (∂ᵢ χ) a i u`.

## Main results

* `DiracSystem.applyOperator_smul`: the image of a function times a cut-off.
* `DiracSystem.exists_operator_commutator_sq_le`: the bound of the commutator.
* `DiracSystem.tendsto_operator_commutator`: the commutator tends to zero.
* `DiracSystem.exists_norm_mollify_operator_le`: the bound for a fixed radius.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E} {a : ι → E → F →L[ℝ] F} {b : E → F →L[ℝ] F} {K : Set E}

/-- The image `∑ i, a i (∂ᵢ u) + b u` of a differentiable function under a first order
operator. -/
def applyOperator (v : ι → E) (a : ι → E → F →L[ℝ] F) (b : E → F →L[ℝ] F) (u : E → F) (x : E) :
    F :=
  applySystem v a u x + b x (u x)

/-- The term `∑ i, (∂ᵢ χ) a i u` by which a cut-off fails to commute with an operator. -/
def cutoffTerm (v : ι → E) (a : ι → E → F →L[ℝ] F) (χ : E → ℝ) (u : E → F) (x : E) : F :=
  ∑ i, fderiv ℝ χ x (v i) • a i x (u x)

/-- The image of a smooth function is smooth. -/
theorem contDiff_applyOperator (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ContDiff ℝ ∞ b) {u : E → F}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (applyOperator v a b u) :=
  (contDiff_applySystem ha hu).add (hb.clm_apply hu)

/-- The image vanishes outside the support. -/
theorem applyOperator_eq_zero {u : E → F} {x : E} (hx : x ∉ tsupport u) :
    applyOperator v a b u x = 0 := by
  simp [applyOperator, applySystem, image_eq_zero_of_notMem_tsupport hx,
    fderiv_of_notMem_tsupport ℝ hx]

/-- The image of a function times a cut-off. -/
theorem applyOperator_smul {χ : E → ℝ} (hχ : Differentiable ℝ χ) {u : E → F}
    (hu : Differentiable ℝ u) (x : E) :
    applyOperator v a b (fun y => χ y • u y) x =
      χ x • applyOperator v a b u x + cutoffTerm v a χ u x := by
  simp only [applyOperator, applySystem, cutoffTerm, map_smul, smul_add, Finset.smul_sum]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_smul (hχ x) (hu x)]
  simp

/-- The term of a cut-off is smooth. -/
theorem contDiff_cutoffTerm (ha : ∀ i, ContDiff ℝ ∞ (a i)) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : E → F} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (cutoffTerm v a χ u) :=
  ContDiff.sum fun i _ => (contDiff_fderiv_apply hχ (v i)).smul ((ha i).clm_apply hu)

/-- The term of a cut-off vanishes outside the support of the cut-off. -/
theorem cutoffTerm_eq_zero {χ : E → ℝ} {u : E → F} {x : E} (hx : x ∉ tsupport χ) :
    cutoffTerm v a χ u x = 0 := by
  simp [cutoffTerm, fderiv_of_notMem_tsupport ℝ hx]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ F] [BorelSpace E] in
/-- The square mean of a sum is at most twice the sum of the square means. -/
theorem integral_norm_sq_add_le {f g : E → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ + 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.norm.integrable_sq.const_mul 2) (hg.norm.integrable_sq.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    ((hf.norm.integrable_sq.const_mul 2).add (hg.norm.integrable_sq.const_mul 2))
    (ae_of_all _ fun x => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans ?_
  simp only
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- A family of operators bounded by `M` multiplies the square mean by at most `M ^ 2`. -/
theorem integral_norm_sq_clm_le {M : ℝ} (hM : ∀ x ∈ K, ‖b x‖ ≤ M) {u : E → F}
    (hu : MemLp u 2 μ) (h0 : ∀ x ∉ K, u x = 0) :
    ∫ x, ‖b x (u x)‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (hu.norm.integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · simp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))) 2
  · simp [h0 x hx]

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- The mollification of a function that vanishes outside `K` vanishes outside the closed
neighbourhood of radius one, for radii up to one. -/
theorem mollify_eq_zero_of_notMem {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {w : E → F}
    (h0 : ∀ x ∉ K, w x = 0) {x : E} (hx : x ∉ cthickening 1 K) : mollify μ ε w x = 0 :=
  mollify_eq_zero hε fun y hy => h0 y fun hyK =>
    hx (mem_cthickening_of_dist_le x y 1 K hyK (by rw [dist_eq_norm]; exact hy.le.trans hε1))

/-- Mollification of a sum. -/
theorem mollify_add_apply {ε : ℝ} (hε : 0 < ε) {f g : E → F} (hf : Continuous f)
    (hg : Continuous g) (x : E) :
    mollify μ ε (fun y => f y + g y) x = mollify μ ε f x + mollify μ ε g x := by
  simp only [mollify_apply, smul_add]
  exact integral_add
    ((hasCompactSupport_mollifier hε).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifier ε).continuous hf.locallyIntegrable x)
    ((hasCompactSupport_mollifier hε).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifier ε).continuous hg.locallyIntegrable x)

/-- The commutator of an operator and a mollification splits into those of its two parts. -/
theorem operator_commutator_eq (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ContDiff ℝ ∞ b) {ε : ℝ}
    (hε : 0 < ε) {u : E → F} (hu : ContDiff ℝ ∞ u) (x : E) :
    applyOperator v a b (mollify μ ε u) x - mollify μ ε (applyOperator v a b u) x =
      (applySystem v a (mollify μ ε u) x - mollify μ ε (applySystem v a u) x) +
        (b x (mollify μ ε u x) - mollify μ ε (fun y => b y (u y)) x) := by
  have hadd : mollify μ ε (applyOperator v a b u) x =
      mollify μ ε (applySystem v a u) x + mollify μ ε (fun y => b y (u y)) x :=
    mollify_add_apply hε (contDiff_applySystem ha hu).continuous (hb.clm_apply hu).continuous x
  rw [hadd, applyOperator]
  abel

variable [FiniteDimensional ℝ F]

/-- The commutator with the mollifications is bounded in square mean, uniformly in the function
and in the radius. -/
theorem exists_operator_commutator_sq_le (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ContDiff ℝ ∞ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ ∞ u → (∀ x ∉ K, u x = 0) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ x, ‖applyOperator v a b (mollify μ ε u) x - mollify μ ε (applyOperator v a b u) x‖ ^ 2 ∂μ
        ≤ C * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  obtain ⟨C, hC, hCb⟩ := IsWeakImage.exists_commutator_sq_le (μ := μ) (v := v) hK ha
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hb.continuous.continuousOn
  refine ⟨2 * C + 8 * M ^ 2, by positivity, fun u hu hu0 ε hε hε1 => ?_⟩
  have hus : HasCompactSupport u := HasCompactSupport.intro hK hu0
  have hu2 : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport hus
  have hf2 : MemLp (applySystem v a u) 2 μ :=
    (contDiff_applySystem ha hu).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_applySystem hus)
  obtain ⟨hD, hDle⟩ := hCb _ _ (isWeakImage_applySystem ha hu hus) hu2 hu0 hf2 ε hε hε1
  have hbu : MemLp (fun x => b x (u x)) 2 μ := memLp_clm_apply hK hb.continuous hu2 hu0
  obtain ⟨hm2, hmle⟩ := memLp_mollify hε hu2
  have hm0 : ∀ x ∉ cthickening 1 K, mollify μ ε u x = 0 :=
    fun x hx => mollify_eq_zero_of_notMem hε hε1 hu0 hx
  have hbm : MemLp (fun x => b x (mollify μ ε u x)) 2 μ :=
    memLp_clm_apply hK' hb.continuous hm2 hm0
  obtain ⟨hmb2, hmble⟩ := memLp_mollify hε hbu
  have e1 : ∫ x, ‖b x (mollify μ ε u x)‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ :=
    (integral_norm_sq_clm_le hM hm2 hm0).trans (mul_le_mul_of_nonneg_left hmle (sq_nonneg _))
  have e2 : ∫ x, ‖mollify μ ε (fun y => b y (u y)) x‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ :=
    hmble.trans (integral_norm_sq_clm_le (fun x hx => hM x (self_subset_cthickening K hx)) hu2 hu0)
  have e3 : ∫ x, ‖b x (mollify μ ε u x) - mollify μ ε (fun y => b y (u y)) x‖ ^ 2 ∂μ ≤
      2 * ∫ x, ‖b x (mollify μ ε u x)‖ ^ 2 ∂μ +
        2 * ∫ x, ‖mollify μ ε (fun y => b y (u y)) x‖ ^ 2 ∂μ := by
    simpa [sub_eq_add_neg] using integral_norm_sq_add_le hbm hmb2.neg
  simp only [operator_commutator_eq ha hb hε hu]
  refine (integral_norm_sq_add_le hD (hbm.sub hmb2)).trans ?_
  simp only [Pi.sub_apply]
  linarith

/-- The commutator with the mollifications tends to zero on a smooth function with compact
support. -/
theorem tendsto_operator_commutator (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ContDiff ℝ ∞ b)
    {u : E → F} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Tendsto (fun ε : ℝ => ∫ x,
      ‖applyOperator v a b (mollify μ ε u) x - mollify μ ε (applyOperator v a b u) x‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  set K := tsupport u
  have hu0 : ∀ x ∉ K, u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hK' : IsCompact (cthickening 1 K) := hs.isCompact.cthickening
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hb.continuous.continuousOn
  have hu2 : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport hs
  set g := applySystem v a u
  have hgc : Continuous g := (contDiff_applySystem ha hu).continuous
  have hg2 : MemLp g 2 μ := hgc.memLp_of_hasCompactSupport (hasCompactSupport_applySystem hs)
  have hbu : MemLp (fun x => b x (u x)) 2 μ := memLp_clm_apply hs.isCompact hb.continuous hu2 hu0
  have hlim : Tendsto (fun ε : ℝ =>
      4 * (∫ x, ‖applySystem v a (mollify μ ε u) x - g x‖ ^ 2 ∂μ) +
      4 * (∫ x, ‖mollify μ ε g x - g x‖ ^ 2 ∂μ) +
      (4 * M ^ 2 * (∫ x, ‖mollify μ ε u x - u x‖ ^ 2 ∂μ) +
      4 * ∫ x, ‖mollify μ ε (fun y => b y (u y)) x - b x (u x)‖ ^ 2 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_applySystem_mollify (v := v) ha hu hs).const_mul 4).add
      ((tendsto_integral_norm_sq_mollify_sub hg2).const_mul 4)).add
      (((tendsto_integral_norm_sq_mollify_sub hu2).const_mul (4 * M ^ 2)).add
      ((tendsto_integral_norm_sq_mollify_sub hbu).const_mul 4))
  refine squeeze_zero' (Eventually.of_forall fun ε => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  obtain ⟨hm2, -⟩ := memLp_mollify hε.1 hu2
  have hm0 : ∀ x ∉ cthickening 1 K, mollify μ ε u x = 0 :=
    fun x hx => mollify_eq_zero_of_notMem hε.1 hε.2 hu0 hx
  have hA2 : MemLp (fun x => applySystem v a (mollify μ ε u) x) 2 μ :=
    (contDiff_applySystem ha (contDiff_mollify hε.1
      (hu2.locallyIntegrable one_le_two))).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_applySystem (HasCompactSupport.intro hK' hm0))
  have hd0 : ∀ x ∉ cthickening 1 K, mollify μ ε u x - u x = 0 := fun x hx => by
    rw [hm0 x hx, hu0 x fun h => hx (self_subset_cthickening K h), sub_zero]
  have hp : MemLp (fun x => applySystem v a (mollify μ ε u) x - g x) 2 μ := hA2.sub hg2
  have hq : MemLp (fun x => g x - mollify μ ε g x) 2 μ := hg2.sub (memLp_mollify hε.1 hg2).1
  have hd : MemLp (fun x => mollify μ ε u x - u x) 2 μ := hm2.sub hu2
  have hr : MemLp (fun x => b x (mollify μ ε u x - u x)) 2 μ :=
    memLp_clm_apply hK' hb.continuous hd hd0
  have ht : MemLp (fun x => b x (u x) - mollify μ ε (fun y => b y (u y)) x) 2 μ :=
    hbu.sub (memLp_mollify hε.1 hbu).1
  have hsplit : ∀ x, applyOperator v a b (mollify μ ε u) x -
      mollify μ ε (applyOperator v a b u) x =
      ((applySystem v a (mollify μ ε u) x - g x) + (g x - mollify μ ε g x)) +
      (b x (mollify μ ε u x - u x) + (b x (u x) - mollify μ ε (fun y => b y (u y)) x)) :=
    fun x => by
    rw [operator_commutator_eq ha hb hε.1 hu, map_sub]
    abel
  simp only [hsplit]
  refine (integral_norm_sq_add_le (hp.add hq) (hr.add ht)).trans ?_
  simp only [Pi.add_apply]
  have e1 := integral_norm_sq_add_le hp hq
  have e2 := integral_norm_sq_add_le hr ht
  have e3 := integral_norm_sq_clm_le hM hd hd0
  simp only [norm_sub_rev (g _) (mollify μ ε g _),
    norm_sub_rev (b _ (u _)) (mollify μ ε (fun y => b y (u y)) _)] at e1 e2
  linarith

/-- For a fixed radius the mollification of the image is bounded pointwise by the integral of the
norm of the function. -/
theorem exists_norm_mollify_operator_le (hK : IsCompact K) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ u : E → F, ContDiff ℝ ∞ u → (∀ x ∉ K, u x = 0) → ∀ x,
      ‖mollify μ ε (applyOperator v a b u) x‖ ≤ C * ∫ t, ‖u t‖ ∂μ := by
  choose M hM using fun i => hK.exists_bound_of_continuousOn (ha i).continuous.continuousOn
  choose M' hM' using fun i =>
    hK.exists_bound_of_continuousOn (contDiff_fderiv_apply (ha i) (v i)).continuous.continuousOn
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hb.continuous.continuousOn
  set ρ : E → ℝ := mollifier μ ε with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_mollifier ε
  have hρs : HasCompactSupport ρ := hasCompactSupport_mollifier hε
  choose P hP using fun i => (contDiff_fderiv_apply hρ (v i)).continuous
    |>.bounded_above_of_compact_support (hρs.fderiv_apply ℝ (v i))
  obtain ⟨Q, hQ⟩ := hρ.continuous.bounded_above_of_compact_support hρs
  refine ⟨∑ i, (|P i| * |M i| + |Q| * |M' i|) + |Q| * |Mb|, fun u hu hu0 x => ?_⟩
  have hus : HasCompactSupport u := HasCompactSupport.intro hK hu0
  have hi : Integrable (fun y => ‖u y‖) μ :=
    (hu.continuous.integrable_of_hasCompactSupport hus).norm
  have hle : ∀ {g : E → ℝ} {c : ℝ}, (∀ y, |g y| ≤ c * ‖u y‖) →
      |∫ t, g (x - t) ∂μ| ≤ c * ∫ t, ‖u t‖ ∂μ := fun {g c} hg => by
    rw [integral_sub_left_eq_self g μ x, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul c) (ae_of_all _ fun y => hg y)
  set g := applySystem v a u
  have hgc : Continuous g := (contDiff_applySystem ha hu).continuous
  have hg2 : MemLp g 2 μ := hgc.memLp_of_hasCompactSupport (hasCompactSupport_applySystem hus)
  have hsys : ∀ e : F, |⟪e, mollify μ ε g x⟫| ≤
      ‖e‖ * ((∑ i, (|P i| * |M i| + |Q| * |M' i|)) * ∫ t, ‖u t‖ ∂μ) := fun e => by
    rw [(isWeakImage_applySystem ha hu hus).inner_mollify_eq hg2 hε x e, Finset.sum_mul,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_assoc]
    refine le_trans (le_of_eq ?_) (hle (g := fun y => fderiv ℝ ρ (x - y) (v i) * ⟪e, a i y (u y)⟫ -
      ρ (x - y) * ⟪e, fderiv ℝ (a i) y (v i) (u y)⟫)
      (c := ‖e‖ * (|P i| * |M i| + |Q| * |M' i|)) fun y => ?_)
    · simp [hρdef]
    by_cases hy : y ∈ K
    · have h1 : ‖a i y (u y)‖ ≤ |M i| * ‖u y‖ := ((a i y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hM i y hy).trans (le_abs_self _)) (norm_nonneg _))
      have h2 : ‖fderiv ℝ (a i) y (v i) (u y)‖ ≤ |M' i| * ‖u y‖ :=
        ((fderiv ℝ (a i) y (v i)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hM' i y hy).trans (le_abs_self _)) (norm_nonneg _))
      have h3 : |fderiv ℝ ρ (x - y) (v i)| ≤ |P i| := (hP i _).trans (le_abs_self _)
      have h4 : |ρ (x - y)| ≤ |Q| := (hQ _).trans (le_abs_self _)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul h3 ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg e))) (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul h4 ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg e))) (abs_nonneg _)
          (abs_nonneg _))).trans_eq ?_
      ring
    · simp [hu0 y hy]
  have hzero : ‖mollify μ ε (fun y => b y (u y)) x‖ ≤ |Q| * |Mb| * ∫ t, ‖u t‖ ∂μ := by
    rw [mollify_apply, ← integral_sub_left_eq_self _ μ x, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun y => ?_)
    simp only [sub_sub_cancel, norm_smul]
    by_cases hy : y ∈ K
    · rw [mul_assoc]
      exact mul_le_mul ((hQ _).trans (le_abs_self _)) (((b y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hMb y hy).trans (le_abs_self _)) (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg _)
    · simp [hu0 y hy]
  have hnorm : ‖mollify μ ε g x‖ ≤
      (∑ i, (|P i| * |M i| + |Q| * |M' i|)) * ∫ t, ‖u t‖ ∂μ := by
    have h := hsys (mollify μ ε g x)
    rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (mul_self_nonneg _)] at h
    rcases (norm_nonneg (mollify μ ε g x)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => by positivity)
        (integral_nonneg fun _ => norm_nonneg _)
    · exact le_of_mul_le_mul_left h h0
  have hadd : mollify μ ε (applyOperator v a b u) x =
      mollify μ ε g x + mollify μ ε (fun y => b y (u y)) x :=
    mollify_add_apply hε hgc (hb.clm_apply hu).continuous x
  rw [hadd, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hnorm hzero)

end DiracSystem
