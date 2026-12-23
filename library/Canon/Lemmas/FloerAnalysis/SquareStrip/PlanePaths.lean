/-
Smooth functions on the plane as square integrable paths of functions on an interval.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# Functions on the plane as paths

A continuous function with compact support on the plane gives a square integrable path of functions
on the interval `[α, β]`. Inner products of paths are integrals over the strip `[α, β] × ℝ`, and the
operator on the wide strip acts on paths by its terms.

## Main results

* `FloerAnalysis.exists_isPlanePath`: such functions are paths.
* `FloerAnalysis.IsPlanePath.inner_eq`: the inner product.
* `FloerAnalysis.IsStripTest.exists_path`: the derivatives of smooth functions.
* `FloerAnalysis.isPlanePath_wideOperator`: the operator on the wide strip.
-/

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff
open FurtherProofs.InstantonKnot (SquarePaths IsTimeDeriv isTimeDeriv_of_hasCompactSupport
  wallField)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {f f' : ℂ → EuclideanSpace ℂ (Fin d)}

section Slices

private theorem norm_mk_sub_mk (s t t' : ℝ) : ‖(⟨s, t'⟩ - ⟨s, t⟩ : ℂ)‖ = ‖t' - t‖ := by
  rw [show (⟨s, t'⟩ - ⟨s, t⟩ : ℂ) = (t' - t : ℝ) * I by apply Complex.ext <;> simp, norm_mul,
    norm_I, mul_one, norm_real]

private theorem hasDerivAt_mk_im (s t : ℝ) : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) I t := by
  simpa [← mk_eq_add_mul_I] using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)

private theorem hasDerivAt_mk_re (s t : ℝ) : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
  simpa [← mk_eq_add_mul_I] using (hasDerivAt_id s).ofReal_comp.add_const (t * I)

/-- The slices of a continuous function with compact support. -/
private theorem exists_slice (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ u : ℝ → IntervalFunctions d α β, HasCompactSupport u ∧
      ∀ t, u t =ᵐ[volume.restrict (Icc α β)] fun s => f ⟨s, t⟩ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have h1 (t : ℝ) : MemLp (fun s : ℝ => f ⟨s, t⟩) 2 (volume.restrict (Icc α β)) :=
    .of_bound (hf.comp (equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun s : ℝ => (s, t)))).aestronglyMeasurable C
        (.of_forall fun s => hC _)
  refine ⟨fun t => (h1 t).toLp _, .intro (hfc.isCompact.image continuous_im) fun t ht => ?_,
    fun t => (h1 t).coeFn_toLp⟩
  refine Lp.ext (((h1 t).coeFn_toLp.trans (.of_forall fun s => ?_)).trans
    (Lp.coeFn_zero _ _ _).symm)
  exact image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, rfl⟩

/-- The norm of a function on the interval. -/
private theorem norm_le_mul {g : IntervalFunctions d α β} {g₀ : ℝ → EuclideanSpace ℂ (Fin d)}
    (h : g =ᵐ[volume.restrict (Icc α β)] g₀) {C : ℝ} (hC : 0 ≤ C) (h' : ∀ s, ‖g₀ s‖ ≤ C) :
    ‖g‖ ≤ measureUnivNNReal (volume.restrict (Icc α β)) ^ (2 : ENNReal).toReal⁻¹ * C :=
  Lp.norm_le_of_ae_bound hC (h.mono fun s hs => hs ▸ h' s)

variable {u u' : ℝ → IntervalFunctions d α β}

/-- The slices depend continuously on the time. -/
private theorem continuous_slice (hf : Continuous f) (hfc : HasCompactSupport f)
    (hu : ∀ t, u t =ᵐ[volume.restrict (Icc α β)] fun s => f ⟨s, t⟩) : Continuous u := by
  set K : ℝ := measureUnivNNReal (volume.restrict (Icc α β)) ^ (2 : ENNReal).toReal⁻¹
  have hK : 0 ≤ K := by positivity
  refine Metric.continuous_iff.2 fun t ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (hf.uniformContinuous_of_tendsto_cocompact hfc.is_zero_at_infty) (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun t' ht' => ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_mul (g₀ := fun s => f ⟨s, t'⟩ - f ⟨s, t⟩) ?_ (by positivity)
    fun s => ?_).trans_lt (b := K * (ε / (K + 1))) ?_
  · filter_upwards [Lp.coeFn_sub (u t') (u t), hu t', hu t] with s h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  · rw [← dist_eq_norm]
    refine (h ?_).le
    rwa [dist_eq_norm, norm_mk_sub_mk, ← dist_eq_norm]
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- The slices have derivatives in the time. -/
private theorem hasDerivAt_slice (h : ∀ s t : ℝ, HasDerivAt (fun t : ℝ => f ⟨s, t⟩) (f' ⟨s, t⟩) t)
    {C : ℝ} (hC : 0 ≤ C) (hf' : ∀ s t t' : ℝ, ‖f' ⟨s, t'⟩ - f' ⟨s, t⟩‖ ≤ C * ‖t' - t‖)
    (hu : ∀ t, u t =ᵐ[volume.restrict (Icc α β)] fun s => f ⟨s, t⟩)
    (hu' : ∀ t, u' t =ᵐ[volume.restrict (Icc α β)] fun s => f' ⟨s, t⟩) (t : ℝ) :
    HasDerivAt u (u' t) t := by
  have h1 (s t' : ℝ) : ‖f ⟨s, t'⟩ - f ⟨s, t⟩ - (t' - t) • f' ⟨s, t⟩‖ ≤ C * ‖t' - t‖ ^ 2 := by
    have h2 := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => f ⟨s, τ⟩ - τ • f' ⟨s, t⟩) (C := C * ‖t' - t‖)
      (fun x _ => ((h s x).sub ((hasDerivAt_id x).smul_const _)).hasDerivWithinAt) (fun x hx => by
          rw [one_smul]
          exact (hf' s t x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hC))
      left_mem_uIcc right_mem_uIcc
    rw [pow_two, ← mul_assoc]
    refine (congrArg norm ?_).trans_le h2
    module
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO (.of_bound
    (measureUnivNNReal (volume.restrict (Icc α β)) ^ (2 : ENNReal).toReal⁻¹ * C)
      (.of_forall fun t' => ?_)) (Asymptotics.isLittleO_pow_sub_sub t one_lt_two))
  rw [norm_pow, norm_norm, mul_assoc]
  refine norm_le_mul ?_ (by positivity) (h1 · t')
  filter_upwards [Lp.coeFn_sub (u t' - u t) ((t' - t) • u' t), Lp.coeFn_sub (u t') (u t),
    Lp.coeFn_smul (t' - t) (u' t), hu t', hu t, hu' t] with s e1 e2 e3 e4 e5 e6
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6]

end Slices

/-- **Functions on the plane as paths.** -/
theorem exists_isPlanePath (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ u : SquarePaths (IntervalFunctions d α β), IsPlanePath f u := by
  obtain ⟨u, huc, hu⟩ := exists_slice (α := α) (β := β) hf hfc
  have h1 : MemLp u 2 volume := (continuous_slice hf hfc hu).memLp_of_hasCompactSupport huc
  exact ⟨h1.toLp u, h1.coeFn_toLp.mono fun t ht => ht ▸ hu t⟩


/-- **Inner products of paths** are integrals over the strip. -/
theorem IsPlanePath.inner_eq {g : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u) (hv : IsPlanePath g v)
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g) :
    ⟪u, v⟫ = ∫ z in {z : ℂ | z.re ∈ Icc α β}, ⟪f z, g z⟫ := by
  have he := volume_preserving_equiv_real_prod.symm
  have h1 : (volume.restrict (Icc α β)).prod volume =
      (volume : Measure (ℝ × ℝ)).restrict
        (measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.re ∈ Icc α β}) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
    congr 1
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ⟪f ⟨p.1, p.2⟩, g ⟨p.1, p.2⟩⟫)
      ((volume.restrict (Icc α β)).prod volume) := by
    rw [h1]
    exact ((hf.comp_measurePreserving he).inner (hg.comp_measurePreserving he)).restrict
  have h3 : ∀ᵐ t, (fun s => ⟪u t s, v t s⟫) =ᵐ[volume.restrict (Icc α β)]
      fun s => ⟪f ⟨s, t⟩, g ⟨s, t⟩⟫ := by
    filter_upwards [hu, hv] with t h3 h4
    filter_upwards [h3, h4] with s h5 h6
    rw [h5, h6]
  have h4 : Integrable (fun p : ℝ × ℝ => ⟪f ⟨p.1, p.2⟩, g ⟨p.1, p.2⟩⟫)
      ((volume.restrict (Icc α β)).prod volume) := by
    refine (integrable_prod_iff' h2).2 ⟨h3.mono fun t h => (L2.integrable_inner _ _).congr h, ?_⟩
    refine ((L2.integrable_inner (𝕜 := ℝ) u u).add (L2.integrable_inner (𝕜 := ℝ) v v)).mono
      h2.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [h3] with t h5
    rw [Pi.add_apply, L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _), Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) (u t) (v t)).congr h5).norm
      ((L2.integrable_inner (𝕜 := ℝ) (u t) (u t)).add (L2.integrable_inner (𝕜 := ℝ) (v t) (v t)))
        (h5.mono fun s h6 => ?_)).trans (le_abs_self _)
    dsimp only [Pi.add_apply] at h6 ⊢
    rw [← h6, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [norm_inner_le_norm (𝕜 := ℝ) (u t s) (v t s), sq_nonneg (‖u t s‖ - ‖v t s‖),
      norm_nonneg (u t s), norm_nonneg (v t s), sq_nonneg ‖u t s‖, sq_nonneg ‖v t s‖]
  rw [← he.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding, ← h1]
  refine Eq.trans ?_ (integral_prod_symm _ h4).symm
  rw [L2.inner_def]
  refine integral_congr_ae (h3.mono fun t h => ?_)
  exact (L2.inner_def (𝕜 := ℝ) _ _).trans (integral_congr_ae h)

/-- The norm of a path. -/
theorem IsPlanePath.norm_eq {u : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath f u)
    (hf : AEStronglyMeasurable f) : ‖u‖ = √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖f z‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, hu.inner_eq hu hf hf]
  simp only [real_inner_self_eq_norm_sq]

/-- **The derivatives of smooth functions** that are real on the edges. -/
theorem IsStripTest.exists_path {a : ℂ → EuclideanSpace ℂ (Fin d)} (h : IsStripTest α β a)
    (hαβ : α < β) : ∃ u u' y : SquarePaths (IntervalFunctions d α β), IsPlanePath a u ∧
      IsPlanePath (fun z => fderiv ℝ a z I) u' ∧
      IsPlanePath (fun z => (intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1) y ∧
      IsTimeDeriv u u' ∧ (intervalInverse α β).compLpL 2 volume y = u := by
  have hf (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ a z v :=
    (h.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hfc (v : ℂ) : HasCompactSupport fun z => fderiv ℝ a z v :=
    .comp_left (g := fun L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) => L v)
      (h.hasCompactSupport.fderiv ℝ) rfl
  obtain ⟨u, huc, hu⟩ := exists_slice (α := α) (β := β) h.contDiff.continuous h.hasCompactSupport
  obtain ⟨u', huc', hu'⟩ := exists_slice (α := α) (β := β) (hf I).continuous (hfc I)
  have ha (z : ℂ) : HasFDerivAt a (fderiv ℝ a z) z :=
    (h.contDiff.differentiable (by simp) z).hasFDerivAt
  obtain ⟨C, hC⟩ := (hf I).lipschitzWith_of_hasCompactSupport (hfc I) (by simp)
  have hut (t : ℝ) : HasDerivAt u (u' t) t :=
    hasDerivAt_slice (f' := fun z => fderiv ℝ a z I)
      (fun s t => (ha _).comp_hasDerivAt t (hasDerivAt_mk_im s t)) C.2
      (fun s t t' => (hC.norm_sub_le _ _).trans_eq
        (congrArg ((C : ℝ) * ·) (norm_mk_sub_mk s t t'))) hu hu' t
  have hcu' := continuous_slice (hf I).continuous (hfc I) hu'
  have hdu : deriv u = u' := funext fun t => (hut t).deriv
  have h1 : MemLp u 2 volume := (continuous_slice h.contDiff.continuous h.hasCompactSupport
    hu).memLp_of_hasCompactSupport huc
  have h2 : MemLp u' 2 volume := hcu'.memLp_of_hasCompactSupport huc'
  obtain ⟨y, hy⟩ := exists_isPlanePath (α := α) (β := β)
    (((h.contDiff.continuous.const_smul (intervalMass α β : ℂ)).sub
      ((hf 1).continuous.const_smul I)))
    ((h.hasCompactSupport.smul_left (f := fun _ => (intervalMass α β : ℂ))).sub
      ((hfc 1).smul_left (f := fun _ => I)))
  refine ⟨h1.toLp u, h2.toLp u', y, h1.coeFn_toLp.mono fun t ht => ht ▸ hu t,
    h2.coeFn_toLp.mono fun t ht => ht ▸ hu' t, hy, ?_, ?_⟩
  · subst hdu
    exact isTimeDeriv_of_hasCompactSupport (contDiff_one_iff_deriv.2
      ⟨fun t => (hut t).differentiableAt, hcu'⟩) huc h1 h2
  · refine Lp.ext ?_
    filter_upwards [(intervalInverse α β).coeFn_compLpL (p := 2) y, hy, h1.coeFn_toLp]
      with t e1 e2 e3
    have hc := equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, t))
    rw [e1, e3]
    exact Lp.ext (((intervalInverse_eq hαβ subset_rfl (u := fun s => a ⟨s, t⟩)
      (u' := fun s => fderiv ℝ a ⟨s, t⟩ 1) (h.contDiff.continuous.comp hc).continuousOn
      ((hf 1).continuous.comp hc).continuousOn
      (fun s _ => (ha _).comp_hasDerivAt s (hasDerivAt_mk_re s t)) (h.left t) (h.right t)
      ((ae_restrict_iff' measurableSet_Icc).1 e2)).trans
        (indicator_ae_eq_restrict measurableSet_Icc)).trans (hu t).symm)

/-- **The operator on the wide strip** acts on paths by its terms. -/
theorem isPlanePath_wideOperator (hα : α ≤ 0) (hβ : 1 ≤ β)
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}
    {u u' y : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath a u)
    (hu' : IsPlanePath (fun z => fderiv ℝ a z I) u')
    (hy : IsPlanePath (fun z => (intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1) y) :
    IsPlanePath (wideOperator S m c a) (u' + (y + fibreMul volume 2
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) u)) := by
  have hI : Icc (0 : ℝ) 1 ⊆ Icc α β := Icc_subset_Icc hα hβ
  filter_upwards [hu, hu', hy, Lp.coeFn_add u' (y + fibreMul volume 2
    (sliceTerm α β (wallField m c) + pageStripTerm α β S) u), Lp.coeFn_add y (fibreMul volume 2
    (sliceTerm α β (wallField m c) + pageStripTerm α β S) u), coeFn_fibreMul (p := 2)
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) u] with t h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, Pi.add_apply, h6]
  set v := changeInterval α β 0 1 (u t)
  set w₁ := fibreMul (volume.restrict (Icc α β)) 2 (timeSlice (wallField m c) t) (u t)
  set w₂ := changeInterval 0 1 α β (sliceTerm 0 1 S t v)
  have e0 : (sliceTerm α β (wallField m c) + pageStripTerm α β S) t (u t) =
      w₁ + (w₂ - intervalMass α β • u t) := rfl
  rw [e0]
  have e1 := (ae_restrict_iff' measurableSet_Icc).1
    (coeFn_changeInterval (α := (0 : ℝ)) (β := 1) (u t))
  have e2 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_fibreMul (p := 2) (timeSlice S t) v)
  filter_upwards [h1, h2, h3, Lp.coeFn_add (u' t) (y t + (w₁ + (w₂ - intervalMass α β • u t))),
    Lp.coeFn_add (y t) (w₁ + (w₂ - intervalMass α β • u t)),
    Lp.coeFn_add w₁ (w₂ - intervalMass α β • u t), Lp.coeFn_sub w₂ (intervalMass α β • u t),
    Lp.coeFn_smul (intervalMass α β) (u t), coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t)
      (u t), coeFn_changeInterval (sliceTerm 0 1 S t v), ae_restrict_of_ae e1, ae_restrict_of_ae e2,
    ae_restrict_mem measurableSet_Icc] with s g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 hs
  rw [g4, Pi.add_apply, g5, Pi.add_apply, g6, Pi.add_apply, g7, Pi.sub_apply, g8, Pi.smul_apply, g9,
    g10, g1, g2, g3]
  have key : (Icc (0 : ℝ) 1).indicator (sliceTerm 0 1 S t v) s =
      ({z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) ⟨s, t⟩) (a ⟨s, t⟩) := by
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem h,
        indicator_of_mem (show (⟨s, t⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Icc 0 1} from h)]
      refine (g12 h).trans ?_
      rw [g11 h, indicator_of_mem hs, g1]
      rfl
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show (⟨s, t⟩ : ℂ) ∉ {z : ℂ | z.re ∈ Icc 0 1} from h)]
      rfl
  rw [key, wideOperator, wideField, add_apply, timeSlice_apply]
  have h0 : (intervalMass α β : ℂ) • a ⟨s, t⟩ = intervalMass α β • a ⟨s, t⟩ := rfl
  rw [h0]
  abel

end FloerAnalysis
