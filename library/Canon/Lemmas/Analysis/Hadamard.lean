/-
Smooth dependence of integrals on parameters, and Hadamard's lemma, also up to the boundary of a
convex cone.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard's lemma

* `contDiff_intervalIntegral_of_contDiff`: if `ψ p s` is jointly smooth in a parameter `p` and a
  real variable `s`, then `p ↦ ∫ s in 0..1, ψ p s` is smooth.  (This is read off Mathlib's
  smoothness of convolutions depending on a parameter, the integral over `[0, 1]` being a
  convolution with the indicator function of `[0, 1]`.)
* `Hadamard.meanFDeriv f w`: the mean `∫ s in 0..1, fderiv ℝ f (s • w)` of the differential of
  `f` along the segment from the origin to `w`.
* `Hadamard.contDiff_meanFDeriv`, `Hadamard.meanFDeriv_apply`: Hadamard's lemma. For a smooth
  map `f`, the mean differential is smooth and `f x - f 0 = meanFDeriv f x x`.
* `Hadamard.contDiff_meanFDeriv_smul_apply`, `Hadamard.meanFDeriv_smul_apply`: consequently,
  for `f` smooth with `f 0 = 0`, the family `(t, x) ↦ t⁻¹ • f (t • x)` extends smoothly across
  `t = 0`, by the differential of `f` at the origin.

## Up to the boundary

Smoothness on a closed set such as a half-space is smoothness up to the boundary, and Mathlib's
results on integrals depending on a parameter ask for an open set of parameters.  In the second
part the parameter ranges over a convex set `K` with unique differentials.

* `continuousOn_intervalIntegral_of_continuousOn`: if `ψ p s` is jointly continuous on
  `K ×ˢ [0, 1]`, then `p ↦ ∫ s in 0..1, ψ p s` is continuous on `K`.
* `hasFDerivWithinAt_intervalIntegral_of_convex`: differentiation under the integral sign within
  a convex set, by the mean value inequality.
* `contDiffOn_intervalIntegral_of_convex`: if `ψ p s` is jointly smooth on `K ×ˢ [0, 1]`, then
  `p ↦ ∫ s in 0..1, ψ p s` is smooth on `K`.
* `Hadamard.radialWithin f K τ x`: the integral over `s ∈ [0, 1]` of the differential of `f`
  within `K` at `s • τ • x`, applied to `x`.
* `Hadamard.contDiffOn_radialWithin`, `Hadamard.radialWithin_eq_smul`,
  `Hadamard.radialWithin_zero`: Hadamard's lemma up to the boundary.  For a convex cone `K` and
  `f` smooth on `K` with `f 0 = 0`, the family `(τ, x) ↦ τ⁻¹ • f (τ • x)`, `τ > 0`, `x ∈ K`,
  extends smoothly to `τ = 0`, by the differential of `f` within `K` at the origin.
-/

open scoped Topology ContDiff Convolution
open Filter Set MeasureTheory

/-- Smooth dependence of an integral over `[0, 1]` on a parameter: if `ψ p s` is jointly smooth
in the parameter `p` and the real variable `s`, then `p ↦ ∫ s in 0..1, ψ p s` is smooth. -/
theorem contDiff_intervalIntegral_of_contDiff {P G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ψ : P → ℝ → G} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ fun p => ∫ s in (0 : ℝ)..1, ψ p s := by
  -- a bump function equal to one on `[-1, 0]`
  let χ : ContDiffBump (-(1 / 2) : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ u : ℝ, u ∈ Icc (-1 : ℝ) 0 → χ u = 1 := by
    intro u hu
    refine χ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> [linarith [hu.1]; linarith [hu.2]]
  let f : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) fun _ => (1 : ℝ)
  let g : P → ℝ → G := fun p u => χ u • ψ p (-u)
  have hf : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hk : IsCompact (Metric.closedBall (-(1 / 2) : ℝ) 2) := isCompact_closedBall _ _
  have hgs : ∀ p, ∀ x, p ∈ (univ : Set P) → x ∉ Metric.closedBall (-(1 / 2) : ℝ) 2 →
      g p x = 0 := by
    intro p x _ hx
    have : χ x = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [Metric.mem_closedBall, not_le] at hx
      exact hx.le
    simp [g, this]
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ univ) := by
    refine ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun q : P × ℝ => (χ q.2 : ℝ) := χ.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : P × ℝ => ψ q.1 (-q.2) :=
      hψ.comp (contDiff_fst.prodMk contDiff_snd.neg)
    exact h1.smul h2
  have key := contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) isOpen_univ hk hgs hf hg
  have key2 : ContDiff ℝ ∞ fun p : P => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g p) 0 := by
    have h3 : ContDiff ℝ ∞ fun q : P × ℝ =>
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g q.1) q.2 := by
      rw [← contDiffOn_univ, ← univ_prod_univ]
      exact key
    exact h3.comp (contDiff_id.prodMk contDiff_const)
  convert key2 using 2 with p
  rw [convolution_def]
  have h4 : ∀ t : ℝ, (ContinuousLinearMap.lsmul ℝ ℝ (f t)) (g p (0 - t)) =
      Set.indicator (Icc (0 : ℝ) 1) (fun t => ψ p t) t := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have : χ (-t) = 1 := hχ1 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [f, g, ht, this]
    · simp [f, ht]
  simp_rw [h4]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

namespace Hadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The mean differential of `f` along the segment from the origin to `w`: the integral over
`s ∈ [0, 1]` of the differential of `f` at `s • w`. -/
noncomputable def meanFDeriv (f : E → F) (w : E) : E →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (s • w)

/-- The mean differential of a smooth map depends smoothly on the end point. -/
theorem contDiff_meanFDeriv {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (meanFDeriv f) := by
  refine contDiff_intervalIntegral_of_contDiff (ψ := fun w s => fderiv ℝ f (s • w)) ?_
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h1.comp (contDiff_snd.smul contDiff_fst)

/-- Hadamard's lemma: the increment of a smooth map from the origin to `x` is its mean
differential along the segment, applied to `x`. -/
theorem meanFDeriv_apply {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    meanFDeriv f x x = f x - f 0 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc : Continuous fun s : ℝ => fderiv ℝ f (s • x) :=
    h1.continuous.comp (continuous_id.smul continuous_const)
  rw [meanFDeriv, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (s • x) x) s := by
    intro s _
    have h2 : HasDerivAt (fun s : ℝ => s • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    exact ((hf.differentiable (by simp)) (s • x)).hasFDerivAt.comp_hasDerivAt s h2
  have hint : IntervalIntegrable (fun s : ℝ => fderiv ℝ f (s • x) x) volume 0 1 :=
    (hc.clm_apply continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- The mean differential at the origin is the differential at the origin. -/
theorem meanFDeriv_zero (f : E → F) : meanFDeriv f 0 = fderiv ℝ f 0 := by
  simp [meanFDeriv]

/-- The map `(t, x) ↦ meanFDeriv f (t • x) x` is jointly smooth.  For `f 0 = 0` it is the
family `(t, x) ↦ t⁻¹ • f (t • x)`, extended by the differential of `f` at the origin for
`t = 0`. -/
theorem contDiff_meanFDeriv_smul_apply {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × E => meanFDeriv f (p.1 • p.2) p.2 :=
  ((contDiff_meanFDeriv hf).comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_snd

/-- For `f` smooth with `f 0 = 0` and `t ≠ 0`, the mean differential of `f` at `t • x`, applied
to `x`, is `t⁻¹ • f (t • x)`. -/
theorem meanFDeriv_smul_apply {f : E → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) {t : ℝ}
    (ht : t ≠ 0) (x : E) : meanFDeriv f (t • x) x = t⁻¹ • f (t • x) := by
  have h := meanFDeriv_apply hf (t • x)
  rw [h0, sub_zero, map_smul] at h
  rw [← h, smul_smul, inv_mul_cancel₀ ht, one_smul]

end Hadamard

universe u

section Continuity

variable {P : Type*} [TopologicalSpace P] {G : Type*} [NormedAddCommGroup G]

/-- A uniform bound near a point of the parameter set: if `ψ` is continuous on `K ×ˢ [0, 1]` and
`‖ψ p₀ s‖ < C` for all `s ∈ [0, 1]`, then `‖ψ p s‖ < C` for all `s ∈ [0, 1]` and all `p ∈ K`
near `p₀`. -/
theorem eventually_forall_mem_Icc_norm_lt {ψ : P → ℝ → G} {K : Set P}
    (hψ : ContinuousOn (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1)) {p₀ : P} (hp₀ : p₀ ∈ K)
    {C : ℝ} (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ p₀ s‖ < C) :
    ∀ᶠ p in 𝓝[K] p₀, ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ p s‖ < C := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, p ∈ K → s ∈ Icc (0 : ℝ) 1 → ‖ψ p s‖ < C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 : ContinuousWithinAt (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) (p₀, s) :=
      hψ (p₀, s) ⟨hp₀, hs⟩
    have h2 : ∀ᶠ z in 𝓝[K ×ˢ Icc (0 : ℝ) 1] (p₀, s), ‖Function.uncurry ψ z‖ < C :=
      h1.norm.eventually_lt_const (hC s hs)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with z hz hzK hzs
    exact hz ⟨hzK, hzs⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [key] with p hp hpK s hs
  exact hp s hs hpK hs

/-- Continuity of an integral over `[0, 1]` in a parameter ranging over a set `K`: if `ψ p s` is
jointly continuous on `K ×ˢ [0, 1]`, then `p ↦ ∫ s in 0..1, ψ p s` is continuous on `K`. -/
theorem continuousOn_intervalIntegral_of_continuousOn [FirstCountableTopology P]
    [NormedSpace ℝ G] {ψ : P → ℝ → G} {K : Set P}
    (hψ : ContinuousOn (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p => ∫ s in (0 : ℝ)..1, ψ p s) K := by
  intro p₀ hp₀
  have hsec : ∀ p ∈ K, ContinuousOn (ψ p) (Icc (0 : ℝ) 1) := fun p hp =>
    hψ.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp, hs⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ p₀ s‖ < C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsec p₀ hp₀)
    exact ⟨C + 1, fun s hs => lt_of_le_of_lt (hC s hs) (lt_add_one C)⟩
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ((hsec p hp).mono hI).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_forall_mem_Icc_norm_lt hψ hp₀ hC] with p hp
    exact Eventually.of_forall fun s hs => (hp s (hI hs)).le
  · refine Eventually.of_forall fun s hs => ?_
    exact (hψ (p₀, s) ⟨hp₀, hI hs⟩).comp (f := fun p => (p, s))
      (continuousWithinAt_id.prodMk continuousWithinAt_const) fun p hp => ⟨hp, hI hs⟩

end Continuity

section Derivative

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Differentiation under the integral sign within a convex set `K` of parameters: if each
`p ↦ ψ p s` has derivative `D p s` within `K` at each point of `K`, and `D` is jointly
continuous on `K ×ˢ [0, 1]`, then `p ↦ ∫ s in 0..1, ψ p s` has derivative
`∫ s in 0..1, D p₀ s` within `K` at each `p₀ ∈ K`. -/
theorem hasFDerivWithinAt_intervalIntegral_of_convex [CompleteSpace G] {ψ : P → ℝ → G}
    {D : P → ℝ → P →L[ℝ] G} {K : Set P} (hK : Convex ℝ K)
    (hψ : ∀ p ∈ K, ContinuousOn (ψ p) (Icc (0 : ℝ) 1))
    (hD : ∀ p ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivWithinAt (fun q => ψ q s) (D p s) K p)
    (hDc : ContinuousOn (Function.uncurry D) (K ×ˢ Icc (0 : ℝ) 1)) {p₀ : P} (hp₀ : p₀ ∈ K) :
    HasFDerivWithinAt (fun p => ∫ s in (0 : ℝ)..1, ψ p s) (∫ s in (0 : ℝ)..1, D p₀ s) K p₀ := by
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hint : ∀ p ∈ K, IntervalIntegrable (ψ p) volume 0 1 := fun p hp =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hψ p hp)
  have hD₀ : ContinuousOn (D p₀) (Icc (0 : ℝ) 1) :=
    hDc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp₀, hs⟩
  have hDint : IntervalIntegrable (D p₀) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hD₀)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- the derivative is uniformly close to its value at `p₀` near `p₀`
  have hΔ : ContinuousOn (Function.uncurry fun q s => D q s - D p₀ s) (K ×ˢ Icc (0 : ℝ) 1) :=
    hDc.sub (hD₀.comp continuousOn_snd fun z hz => hz.2)
  have hev := eventually_forall_mem_Icc_norm_lt hΔ hp₀ (C := ε) fun s _ => by simpa using hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hconv : Convex ℝ (K ∩ Metric.ball p₀ δ) := hK.inter (convex_ball p₀ δ)
  have hp₀' : p₀ ∈ K ∩ Metric.ball p₀ δ := ⟨hp₀, Metric.mem_ball_self hδ⟩
  have hmem : Metric.ball p₀ δ ∩ K ∈ 𝓝[K] p₀ :=
    Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, subset_rfl⟩
  filter_upwards [hmem] with p hp
  have hp' : p ∈ K ∩ Metric.ball p₀ δ := ⟨hp.2, hp.1⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ p s - ψ p₀ s - D p₀ s (p - p₀)‖ ≤ ε * ‖p - p₀‖ := by
    intro s hs
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun q => ψ q s)
      (f' := fun q => D q s) (fun q hq => (hD q hq.1 s hs).mono inter_subset_left)
      (fun q hq => ?_) hp₀' hp'
    exact (hball ⟨hq.2, hq.1⟩ s hs).le
  have hsplit : (∫ s in (0 : ℝ)..1, ψ p s) - (∫ s in (0 : ℝ)..1, ψ p₀ s) -
      (∫ s in (0 : ℝ)..1, D p₀ s) (p - p₀) =
      ∫ s in (0 : ℝ)..1, (ψ p s - ψ p₀ s - D p₀ s (p - p₀)) := by
    have hDv : IntervalIntegrable (fun s => D p₀ s (p - p₀)) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact hD₀.clm_apply continuousOn_const)
    rw [ContinuousLinearMap.intervalIntegral_apply hDint,
      intervalIntegral.integral_sub ((hint p hp.2).sub (hint p₀ hp₀)) hDv,
      intervalIntegral.integral_sub (hint p hp.2) (hint p₀ hp₀)]
  rw [hsplit]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => ψ p s - ψ p₀ s - D p₀ s (p - p₀)) (C := ε * ‖p - p₀‖)
    fun s hs => hpt s (hI hs)
  simpa using this

end Derivative

section Smooth

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth dependence of an integral over `[0, 1]` on a parameter ranging over a convex set
`K` with unique differentials (for instance a closed half-space): if `ψ p s` is jointly `C^n` on
`K ×ˢ [0, 1]`, then `p ↦ ∫ s in 0..1, ψ p s` is `C^n` on `K`. -/
theorem contDiffOn_nat_intervalIntegral_of_convex {K : Set P} (hK : Convex ℝ K)
    (hKu : UniqueDiffOn ℝ K) (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {ψ : P → ℝ → G},
      ContDiffOn ℝ n (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) →
      ContDiffOn ℝ n (fun p => ∫ s in (0 : ℝ)..1, ψ p s) K := by
  induction n with
  | zero =>
    intro G _ _ _ ψ hψ
    rw [Nat.cast_zero, contDiffOn_zero] at hψ ⊢
    exact continuousOn_intervalIntegral_of_continuousOn hψ
  | succ n ih =>
    intro G _ _ _ ψ hψ
    have hT : UniqueDiffOn ℝ (K ×ˢ Icc (0 : ℝ) 1) := hKu.prod (uniqueDiffOn_Icc zero_lt_one)
    rw [Nat.cast_succ] at hψ ⊢
    obtain ⟨hdiff, -, hder⟩ := (contDiffOn_succ_iff_fderivWithin hT).1 hψ
    let D : P → ℝ → P →L[ℝ] G := fun p s =>
      (fderivWithin ℝ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) (p, s)).comp
        (ContinuousLinearMap.inl ℝ P ℝ)
    have hDs : ContDiffOn ℝ n (Function.uncurry D) (K ×ˢ Icc (0 : ℝ) 1) := by
      have h1 : Function.uncurry D = fun z : P × ℝ =>
          (fderivWithin ℝ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) z).comp
            (ContinuousLinearMap.inl ℝ P ℝ) := funext fun z => rfl
      rw [h1]
      exact hder.clm_comp contDiffOn_const
    have hDd : ∀ p ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivWithinAt (fun q => ψ q s) (D p s) K p := by
      intro p hp s hs
      have h1 : HasFDerivWithinAt (Function.uncurry ψ)
          (fderivWithin ℝ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) (p, s))
          (K ×ˢ Icc (0 : ℝ) 1) (p, s) := (hdiff (p, s) ⟨hp, hs⟩).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun q : P => (q, s)) (ContinuousLinearMap.inl ℝ P ℝ) K p :=
        (hasFDerivAt_prodMk_left p s).hasFDerivWithinAt
      exact h1.comp p h2 fun q hq => mk_mem_prod hq hs
    have hsec : ∀ p ∈ K, ContinuousOn (ψ p) (Icc (0 : ℝ) 1) := fun p hp =>
      hψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hp, hs⟩
    have key : ∀ p₀ ∈ K, HasFDerivWithinAt (fun p => ∫ s in (0 : ℝ)..1, ψ p s)
        (∫ s in (0 : ℝ)..1, D p₀ s) K p₀ := fun p₀ hp₀ =>
      hasFDerivWithinAt_intervalIntegral_of_convex hK hsec hDd hDs.continuousOn hp₀
    refine (contDiffOn_succ_iff_fderivWithin hKu).2
      ⟨fun p hp => (key p hp).differentiableWithinAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · exact (ih hDs).congr fun p hp => (key p hp).fderivWithin (hKu p hp)

/-- Smooth dependence of an integral over `[0, 1]` on a parameter ranging over a convex set
`K` with unique differentials: if `ψ p s` is jointly smooth on `K ×ˢ [0, 1]`, then
`p ↦ ∫ s in 0..1, ψ p s` is smooth on `K`. -/
theorem contDiffOn_intervalIntegral_of_convex {K : Set P} (hK : Convex ℝ K)
    (hKu : UniqueDiffOn ℝ K) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {ψ : P → ℝ → G}
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, ψ p s) K :=
  contDiffOn_infty.2 fun n =>
    contDiffOn_nat_intervalIntegral_of_convex hK hKu n (hψ.of_le (by exact_mod_cast le_top))

end Smooth

namespace Hadamard

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The radial family of `f` within the set `K`: the integral over `s ∈ [0, 1]` of the
differential of `f` within `K` at `s • τ • x`, applied to `x`.  For `K` a convex cone, `f`
smooth on `K` with `f 0 = 0`, `x ∈ K` and `τ > 0` it is `τ⁻¹ • f (τ • x)`, and for `τ = 0` it is
the differential of `f` within `K` at the origin, applied to `x`. -/
noncomputable def radialWithin (f : E → F) (K : Set E) (τ : ℝ) (x : E) : F :=
  ∫ s in (0 : ℝ)..1, fderivWithin ℝ f K (s • τ • x) x

/-- At `τ = 0` the radial family is the differential at the origin. -/
theorem radialWithin_zero [CompleteSpace F] (f : E → F) (K : Set E) (x : E) :
    radialWithin f K 0 x = fderivWithin ℝ f K 0 x := by
  simp [radialWithin]

variable {f : E → F} {K : Set E}

/-- Hadamard's lemma within a convex cone: the radial family of a map smooth on the cone is
jointly smooth in `τ ≥ 0` and the point of the cone. -/
theorem contDiffOn_radialWithin [CompleteSpace F] (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (hf : ContDiffOn ℝ ∞ f K) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => radialWithin f K p.1 p.2) (Ici (0 : ℝ) ×ˢ K) := by
  refine contDiffOn_intervalIntegral_of_convex ((convex_Ici 0).prod hK)
    ((uniqueDiffOn_Ici 0).prod hKu)
    (ψ := fun (p : ℝ × E) (s : ℝ) => fderivWithin ℝ f K (s • p.1 • p.2) p.2) ?_
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f K) K := hf.fderivWithin hKu (by simp)
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × E) × ℝ => z.2 • z.1.1 • z.1.2 :=
    contDiff_snd.smul (contDiff_fst.fst.smul contDiff_fst.snd)
  have h3 : ContDiffOn ℝ ∞ (fun z : (ℝ × E) × ℝ => fderivWithin ℝ f K (z.2 • z.1.1 • z.1.2))
      ((Ici (0 : ℝ) ×ˢ K) ×ˢ Icc (0 : ℝ) 1) := by
    refine h1.comp h2.contDiffOn fun z hz => ?_
    rw [smul_smul]
    exact hcone _ (mul_nonneg hz.2.1 hz.1.1) _ hz.1.2
  exact h3.clm_apply contDiff_fst.snd.contDiffOn

/-- Hadamard's lemma within a convex cone: for `f` smooth on the cone with `f 0 = 0`, a point
`x` of the cone and `τ > 0`, the radial family is `τ⁻¹ • f (τ • x)`. -/
theorem radialWithin_eq_smul [CompleteSpace F] (hKu : UniqueDiffOn ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (hf : ContDiffOn ℝ ∞ f K) (h0 : f 0 = 0)
    {τ : ℝ} (hτ : 0 < τ) {x : E} (hx : x ∈ K) :
    radialWithin f K τ x = τ⁻¹ • f (τ • x) := by
  have hy : τ • x ∈ K := hcone τ hτ.le x hx
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, s • τ • x ∈ K := fun s hs => hcone s hs.1 _ hy
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f K) K := hf.fderivWithin hKu (by simp)
  have hcs : ContinuousOn (fun s : ℝ => s • τ • x) (Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hcont : ContinuousOn (fun s : ℝ => f (s • τ • x)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp hcs hline
  have hcd : ContinuousOn (fun s : ℝ => fderivWithin ℝ f K (s • τ • x)) (Icc (0 : ℝ) 1) :=
    h1.continuousOn.comp hcs hline
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (s • τ • x))
      (fderivWithin ℝ f K (s • τ • x) (τ • x)) (Ioi s) s := by
    intro s hs
    have h2 : HasFDerivWithinAt f (fderivWithin ℝ f K (s • τ • x)) K (s • τ • x) :=
      ((hf.differentiableOn (by simp)) _ (hline s ⟨hs.1.le, hs.2.le⟩)).hasFDerivWithinAt
    have h3 : HasDerivWithinAt (fun s : ℝ => s • τ • x) (τ • x) (Ioi s) s := by
      simpa using ((hasDerivAt_id s).smul_const (τ • x)).hasDerivWithinAt
    exact h2.comp_hasDerivWithinAt s h3 fun s' hs' => hcone s' (hs.1.trans hs').le _ hy
  have hint : IntervalIntegrable (fun s : ℝ => fderivWithin ℝ f K (s • τ • x) (τ • x))
      volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact hcd.clm_apply continuousOn_const)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont hderiv hint
  rw [one_smul, zero_smul, h0, sub_zero] at h4
  have h5 : (fun s : ℝ => fderivWithin ℝ f K (s • τ • x) (τ • x)) =
      fun s : ℝ => τ • fderivWithin ℝ f K (s • τ • x) x := funext fun s => map_smul _ _ _
  rw [h5, intervalIntegral.integral_smul] at h4
  rw [← h4, radialWithin, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

end Hadamard
