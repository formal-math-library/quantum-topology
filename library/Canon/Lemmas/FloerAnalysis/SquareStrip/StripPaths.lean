/-
Decaying functions on the strip as square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceSquare

/-!
# Functions on the strip as paths

A decaying function on the strip `[0, 1] × ℝ` is a square integrable path of functions on the
interval `[0, 1]`.

## Main definitions

* `FloerAnalysis.Orientation.partialField v f`: the partial derivatives of a decaying function.
* `FloerAnalysis.Orientation.stripPath f`: the path of a decaying function.

## Main results

* `FloerAnalysis.Orientation.isTimeDeriv_stripPath`: the derivative in the time.
* `FloerAnalysis.Orientation.denseRange_stripPath`: such paths are dense.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot (SquarePaths IsTimeDeriv toLpL isTimeDeriv_toLp
  denseRange_of_smul)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Vectors with the Hermitian inner product. -/
def hermitian (d : ℕ) : (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℂ).symm

theorem hermitian_apply (v : Fin d → ℂ) (k : Fin d) : hermitian d v k = v k := rfl

/-- The partial derivative of a decaying function in the direction `v`. -/
def partialField (v : ℝ × ℝ) (f : targetSubmodule d) : targetSubmodule d :=
  ⟨indicator strip fun p => fderivWithin ℝ (f : ℝ × ℝ → Fin d → ℂ) strip p v,
    mem_stripTargets_iff.2 ⟨fun _ hp => indicator_of_notMem hp _, fun m =>
      (((mem_stripTargets_iff.1 f.2).2 (m + 1)).fderiv.clm_comp
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v)).congr fun _ hp => indicator_of_mem hp _⟩⟩

theorem partialField_apply (v : ℝ × ℝ) (f : targetSubmodule d) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (partialField v f : ℝ × ℝ → Fin d → ℂ) p =
      fderivWithin ℝ (f : ℝ × ℝ → Fin d → ℂ) strip p v :=
  indicator_of_mem (f := fun p => fderivWithin ℝ (f : ℝ × ℝ → Fin d → ℂ) strip p v) hp

/-- The derivative along a line. -/
private theorem hasDerivAt_time (f : targetSubmodule d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun t => (f : ℝ × ℝ → Fin d → ℂ) (s, t))
      ((partialField (0, 1) f : ℝ × ℝ → Fin d → ℂ) (s, t)) t := by
  have hp : (s, t) ∈ strip := ⟨hs, mem_univ t⟩
  rw [partialField_apply _ _ hp, ← hasDerivWithinAt_univ]
  have h1 : HasDerivWithinAt (fun t : ℝ => (s, t)) (0, 1) univ t :=
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact ((f.2.2.1 (s, t) hp).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t h1 fun _ _ => ⟨hs, mem_univ _⟩

/-- The derivative across the strip. -/
theorem hasDerivAt_space (f : targetSubmodule d) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun s => (f : ℝ × ℝ → Fin d → ℂ) (s, t))
      ((partialField (1, 0) f : ℝ × ℝ → Fin d → ℂ) (s, t)) s := by
  have hp : (s, t) ∈ strip := ⟨⟨hs.1.le, hs.2.le⟩, mem_univ t⟩
  rw [partialField_apply _ _ hp]
  have h1 : HasDerivWithinAt (fun s : ℝ => (s, t)) (1, 0) (Icc 0 1) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).hasDerivWithinAt
  exact (((f.2.2.1 (s, t) hp).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt s h1 fun s' h =>
      (⟨h, mem_univ t⟩ : (s', t) ∈ strip)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Decaying functions decay exponentially. -/
theorem exists_norm_le_exp (f : targetSubmodule d) : ∃ k > 0, ∃ K, 0 ≤ K ∧ ∀ p ∈ strip,
    ‖(f : ℝ × ℝ → Fin d → ℂ) p‖ ≤ K * Real.exp (-k * |p.2|) := by
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one f.2
  exact ⟨k, hk, |K|, abs_nonneg K, fun p hp =>
    (hK p hp).1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _))⟩

/-- The slices of decaying functions are square integrable. -/
private theorem memLp_slice (f : targetSubmodule d) (t : ℝ) :
    MemLp (fun s => hermitian d ((f : ℝ × ℝ → Fin d → ℂ) (s, t))) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  obtain ⟨k, -, K, -, hK⟩ := exists_norm_le_exp f
  have h1 : ContinuousOn (fun s => hermitian d ((f : ℝ × ℝ → Fin d → ℂ) (s, t))) (Icc 0 1) :=
    (hermitian d).continuous.comp_continuousOn (f.2.2.1.continuousOn.comp (by fun_prop)
      fun s hs => ⟨hs, mem_univ t⟩)
  refine MemLp.of_bound (h1.aestronglyMeasurable measurableSet_Icc)
    (‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ * (K * Real.exp (-k * |t|))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ContinuousLinearMap.le_opNorm_of_le
    (hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d)) (hK (s, t) ⟨hs, mem_univ t⟩)

/-- The slices of decaying functions. -/
def stripSlice : targetSubmodule d →ₗ[ℝ] ℝ → IntervalFunctions d 0 1 :=
  LinearMap.pi fun t => toLpL
    { toFun f s := hermitian d ((f : ℝ × ℝ → Fin d → ℂ) (s, t))
      map_add' _ _ := funext fun _ => map_add (hermitian d) _ _
      map_smul' c _ := funext fun _ => map_smul (hermitian d) c _ } fun f => memLp_slice f t

theorem coeFn_stripSlice (f : targetSubmodule d) (t : ℝ) :
    stripSlice f t =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s => hermitian d ((f : ℝ × ℝ → Fin d → ℂ) (s, t)) := (memLp_slice f t).coeFn_toLp

/-- The norm of a function on the interval. -/
theorem norm_le_of_forall_le {f : IntervalFunctions d 0 1} {g : ℝ → Fin d → ℂ} {C : ℝ}
    (hf : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s => hermitian d (g s)) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ C) :
    ‖f‖ ≤ ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ * C := by
  refine (Lp.norm_le_of_ae_bound (C := ‖(hermitian d : (Fin d → ℂ) →L[ℝ]
    EuclideanSpace ℂ (Fin d))‖ * C) (by positivity) ?_).trans_eq ?_
  · filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s h1 hs
    rw [h1]
    exact ContinuousLinearMap.le_opNorm_of_le
      (hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d)) (h s hs)
  · have h1 : measureUnivNNReal (volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
      simp [measureUnivNNReal]
    rw [h1]
    simp

/-- The slices have a derivative in the time. -/
theorem hasDerivAt_stripSlice (f : targetSubmodule d) (t : ℝ) :
    HasDerivAt (stripSlice f) (stripSlice (partialField (0, 1) f) t) t := by
  set f' := partialField (0, 1) f
  obtain ⟨k, hk, K, hK0, hK⟩ := exists_norm_le_exp (partialField (0, 1) f')
  have hK' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      ‖(partialField (0, 1) f' : ℝ × ℝ → Fin d → ℂ) (s, t)‖ ≤ K :=
    (hK (s, t) ⟨hs, mem_univ t⟩).trans (mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk.le) (abs_nonneg t))))
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t' : ℝ) : ‖(f : ℝ × ℝ → Fin d → ℂ) (s, t') -
      (f : ℝ × ℝ → Fin d → ℂ) (s, t) - (t' - t) • (f' : ℝ × ℝ → Fin d → ℂ) (s, t)‖ ≤
        K * ‖t' - t‖ ^ 2 := by
    have h2 (a b : ℝ) : ‖(f' : ℝ × ℝ → Fin d → ℂ) (s, b) - (f' : ℝ × ℝ → Fin d → ℂ) (s, a)‖ ≤
        K * ‖b - a‖ := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hasDerivAt_time f' hs x).hasDerivWithinAt) (fun x _ => hK' s hs x) (mem_univ a)
        (mem_univ b)
    have h3 := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => (f : ℝ × ℝ → Fin d → ℂ) (s, τ) - τ • (f' : ℝ × ℝ → Fin d → ℂ) (s, t))
      (C := K * ‖t' - t‖) (fun x _ => ((hasDerivAt_time f hs x).sub
        ((hasDerivAt_id x).smul_const _)).hasDerivWithinAt) (fun x hx => by
          rw [one_smul]
          exact (h2 t x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hK0))
      left_mem_uIcc right_mem_uIcc
    rw [pow_two, ← mul_assoc]
    refine (congrArg norm ?_).trans_le h3
    module
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO (.of_bound
    (‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ * K) (.of_forall fun t' => ?_))
      (Asymptotics.isLittleO_pow_sub_sub t one_lt_two))
  rw [norm_pow, norm_norm, mul_assoc]
  refine norm_le_of_forall_le ?_ (by positivity) (h1 · · t')
  filter_upwards [Lp.coeFn_sub (stripSlice f t' - stripSlice f t) ((t' - t) • stripSlice f' t),
    Lp.coeFn_sub (stripSlice f t') (stripSlice f t), Lp.coeFn_smul (t' - t) (stripSlice f' t),
    coeFn_stripSlice f t', coeFn_stripSlice f t, coeFn_stripSlice f' t] with s e1 e2 e3 e4 e5 e6
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, map_sub, map_sub, map_smul]

/-- Functions which decay exponentially are square integrable. -/
theorem memLp_exp {k : ℝ} (hk : 0 < k) (K : ℝ) :
    MemLp (fun t : ℝ => K * Real.exp (-k * |t|)) 2 volume := by
  refine MemLp.const_mul ((memLp_two_iff_integrable_sq
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-k * |t|)).aestronglyMeasurable).2 ?_) K
  refine (integrable_exp_neg_const_mul_abs (δ := 2 * k) (by positivity)).congr
    (.of_forall fun t => ?_)
  dsimp only
  rw [← Real.exp_nat_mul]
  ring_nf

/-- The slices decay exponentially. -/
private theorem exists_norm_stripSlice_le (f : targetSubmodule d) : ∃ k > 0, ∃ K, 0 ≤ K ∧ ∀ t,
    ‖stripSlice f t‖ ≤ K * Real.exp (-k * |t|) := by
  obtain ⟨k, hk, K, hK0, hK⟩ := exists_norm_le_exp f
  refine ⟨k, hk, ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ * K, by positivity,
    fun t => ?_⟩
  rw [mul_assoc]
  exact norm_le_of_forall_le (coeFn_stripSlice f t) (by positivity)
    fun s hs => hK (s, t) ⟨hs, mem_univ t⟩

private theorem memLp_stripSlice (f : targetSubmodule d) : MemLp (stripSlice f) 2 volume := by
  obtain ⟨k, hk, K, -, hK⟩ := exists_norm_stripSlice_le f
  exact (memLp_exp hk K).mono (continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_stripSlice f t).continuousAt).aestronglyMeasurable
      (.of_forall fun t => (hK t).trans (le_abs_self _))

/-- **Decaying functions as square integrable paths.** -/
def stripPath : targetSubmodule d →ₗ[ℝ] SquarePaths (IntervalFunctions d 0 1) :=
  toLpL stripSlice memLp_stripSlice

theorem coeFn_stripPath (f : targetSubmodule d) : stripPath f =ᵐ[volume] stripSlice f :=
  (memLp_stripSlice f).coeFn_toLp

/-- **The derivative in the time.** -/
theorem isTimeDeriv_stripPath (f : targetSubmodule d) :
    IsTimeDeriv (stripPath f) (stripPath (partialField (0, 1) f)) := by
  obtain ⟨k, hk, K, hK0, hK⟩ := exists_norm_stripSlice_le (partialField (0, 1) f)
  refine isTimeDeriv_toLp (hasDerivAt_stripSlice f) (memLp_exp hk (K * Real.exp k))
    (fun t s hs => (hK _).trans ?_) (memLp_stripSlice f) (memLp_stripSlice _)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
  have h1 : |t| ≤ |t + s| + |s| := by simpa using abs_sub (t + s) s
  nlinarith [abs_le.2 hs]

/-- Decaying functions are given by their paths. -/
theorem stripPath_injective : Function.Injective (stripPath (d := d)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun p => ?_)
  by_cases hp : p ∈ strip
  · have h1 : stripSlice f = 0 := by
      refine Measure.eq_of_ae_eq (μ := volume) ((coeFn_stripPath f).symm.trans ?_)
        (continuous_iff_continuousAt.2 fun t => (hasDerivAt_stripSlice f t).continuousAt)
        continuous_const
      rw [hf]
      exact Lp.coeFn_zero _ _ _
    have h2 := (coeFn_stripSlice f p.2).symm
    rw [h1, Pi.zero_apply] at h2
    have h3 := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (h2.trans (Lp.coeFn_zero _ _ _))
      ((hermitian d).continuous.comp_continuousOn (f.2.2.1.continuousOn.comp (by fun_prop)
        fun s hs => ⟨hs, mem_univ _⟩)) continuousOn_const hp.1
    exact (map_eq_zero_iff _ (hermitian d).injective).1 h3
  · exact f.2.1 p hp

/-- **The paths of decaying functions are dense.** -/
theorem denseRange_stripPath : DenseRange (stripPath (d := d)) := by
  refine denseRange_of_smul (Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top)
    fun θ hθ hθc v ⟨g, hvg, hgc, hg⟩ => ?_
  let F : ℝ × ℝ → Fin d → ℂ := fun p => θ p.2 • (hermitian d).symm (g p.1)
  have hFc : HasCompactSupport F := .intro (IsCompact.prod hgc hθc) fun p hp => by
    rcases not_and_or.1 hp with h | h <;> simp [F, image_eq_zero_of_notMem_tsupport h]
  have hF : ContDiff ℝ ∞ F := (hθ.comp contDiff_snd).smul
    ((hermitian d).symm.contDiff.comp (hg.comp contDiff_fst))
  refine ⟨⟨_, indicator_mem_stripTargets hFc hF⟩, (coeFn_stripPath _).trans (.of_forall fun t =>
    Lp.ext ?_)⟩
  filter_upwards [coeFn_stripSlice ⟨_, indicator_mem_stripTargets hFc hF⟩ t, hvg,
    Lp.coeFn_smul (θ t) v, ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 hs
  rw [h1, h3, Pi.smul_apply, h2]
  have hp : (s, t) ∈ strip := ⟨hs, mem_univ t⟩
  refine (congrArg (hermitian d) (indicator_of_mem hp F)).trans ?_
  rw [map_smul, (hermitian d).apply_symm_apply]

end FloerAnalysis.Orientation
