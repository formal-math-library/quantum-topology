/-
Functions on a surface as maps of half discs.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Slide
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Canon.Lemmas.BareCurves.CurveFamily.Disc

/-!
# Functions on a surface as maps of half discs

## Main definitions

* `BareCurves.discCutoff`: a cut-off function of the half disc at a point.
* `BareCurves.discValue`: the values of a function there, cut off.

## Main result

* `BareCurves.isEdgeMap_disc`: the functions of the Banach space are maps of the half discs with a
  derivative in `L⁴`.
-/

open Filter MeasureTheory Metric Set SkeinCount
open HolomorphicDisc (IsEdgeMap)
open scoped BoundedContinuousFunction Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parametrisation is continuous, also behind the edge. -/
theorem continuousOn_patch (q : S) : ContinuousOn (patch q) (patchSet q) := fun t ht => by
  have h1 : patch q = fun t => (chartAt (EuclideanHalfSpace 2) q).symm
      (EuclideanHalfSpace.ofComplex (patchCoord q t)) := by
    funext t
    rw [← planeEquiv.apply_symm_apply (patchCoord q t), ofComplex_planeEquiv]
    rfl
  rw [h1]
  exact (ContinuousAt.comp (f := fun t => EuclideanHalfSpace.ofComplex (patchCoord q t))
    ((chartAt (EuclideanHalfSpace 2) q).continuousAt_symm ht.2)
      (EuclideanHalfSpace.continuous_ofComplex.comp
        (continuous_patchCoord q)).continuousAt).continuousWithinAt

/-- A smooth function on the surface in a half disc extends to the plane. -/
theorem exists_contDiff_eq [CompleteSpace F] (q : S) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ patchSet q) {w : S → F} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w) :
    ∃ u : ℂ → F, ContDiff ℝ ∞ u ∧ ∀ t, 0 ≤ t.re → u t = χ t • w (patch q t) := by
  have h1 : ContDiffOn ℝ ∞ (fun t => χ t • w (patch q t)) {t | 0 ≤ t.re} := fun t ht => by
    by_cases h : t ∈ tsupport χ
    · have h2 := (hw.comp_contMDiffOn (contMDiffOn_patch q)).contDiffOn t ⟨hs h, ht⟩
      refine hχ.contDiffAt.contDiffWithinAt.smul (h2.mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_patchSet q).mem_nhds (hs h))] with s h3 h4 using ⟨h4, h3⟩
    · refine (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds h)] with s hs
        rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  let e (x : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm (-x.2, x.1)
  have he : ContDiff ℝ ∞ e :=
    Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_snd.neg.prodMk contDiff_fst)
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace convex_univ
    (by simp) isClosed_univ (f := fun x => χ (e x) • w (patch q (e x)))
      (h1.comp he.contDiffOn fun x hx => by simpa [e] using hx.2)
  refine ⟨fun t => g (t.im, -t.re), ?_, fun t ht => ?_⟩
  · rw [univ_prod_univ, contDiffOn_univ] at hg
    exact hg.comp (Complex.imCLM.contDiff.prodMk Complex.reCLM.contDiff.neg)
  · have h2 : e (t.im, -t.re) = t :=
      (congrArg (fun r => Complex.equivRealProdCLM.symm (r, t.im)) (neg_neg t.re)).trans
        (Complex.equivRealProdCLM.symm_apply_apply t)
    refine (hgf t.im (mem_univ _) (-t.re) (neg_nonpos.2 ht)).trans ?_
    rw [h2]

/-- A smooth function of the half disc that is one where the surface is cut off. -/
def discCutoff (x : S) : ℂ → ℝ := (exists_discCutoff x).choose

theorem contDiff_discCutoff (x : S) : ContDiff ℝ ∞ (discCutoff x) :=
  (exists_discCutoff x).choose_spec.1

theorem tsupport_discCutoff_subset (x : S) : tsupport (discCutoff x) ⊆ patchSet x :=
  (exists_discCutoff x).choose_spec.2.1

theorem eventually_discCutoff_eq_one {x : S} {t : ℂ} (ht : t ∈ discPiece x) :
    ∀ᶠ s in 𝓝 t, discCutoff x s = 1 := (exists_discCutoff x).choose_spec.2.2.1 t ht

theorem norm_discCutoff_le (x : S) (t : ℂ) : ‖discCutoff x t‖ ≤ 1 :=
  (exists_discCutoff x).choose_spec.2.2.2 t

variable [CompactSpace S]

theorem exists_discPull (x : S) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ P : C(S, F) →L[ℝ] ℂ →ᵇ F, ∀ f t, P f t = discCutoff x t • f (patch x t) := by
  have hχ := (contDiff_discCutoff x).continuous
  have hs := tsupport_discCutoff_subset x
  have hk : HasCompactSupport (discCutoff x) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 1) ((subset_tsupport _).trans (hs.trans
      (inter_subset_left.trans ball_subset_closedBall)))
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hχ
  have hc (f : C(S, F)) : Continuous fun t => discCutoff x t • f (patch x t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ tsupport (discCutoff x)
    · exact hχ.continuousAt.smul (f.continuous.continuousAt.comp
        ((continuousOn_patch x).continuousAt ((isOpen_patchSet x).mem_nhds (hs ht))))
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ht] with s hs
      rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have hb (f : C(S, F)) (t : ℂ) : ‖discCutoff x t • f (patch x t)‖ ≤ M * ‖f‖ := by
    rw [norm_smul]
    exact mul_le_mul (hM t) (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
  exact ⟨LinearMap.mkContinuous
    { toFun := fun f => .ofNormedAddCommGroup _ (hc f) (M * ‖f‖) (hb f)
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => smul_add _ _ _
      map_smul' := fun r f => BoundedContinuousFunction.ext fun t => smul_comm _ _ _ } M fun f =>
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg ((norm_nonneg _).trans
          (hM 0)) (norm_nonneg f)) (hb f), fun f t => rfl⟩

variable {n : ℕ}

/-- The values of a function in the half disc, cut off. -/
def discValue (x : S) : MapSpace S n →L[ℝ] ℂ →ᵇ (Fin n → ℂ) :=
  (exists_discPull x (Fin n → ℂ)).choose ∘L inclusion S n

theorem discValue_apply (x : S) (u : MapSpace S n) (t : ℂ) :
    discValue x u t = discCutoff x t • inclusion S n u (patch x t) :=
  (exists_discPull x (Fin n → ℂ)).choose_spec _ t

theorem norm_discValue_le (x : S) (u : MapSpace S n) : ‖discValue x u‖ ≤ ‖inclusion S n u‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => by
    rw [discValue_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_discCutoff_le x t)).trans
      ((inclusion S n u).norm_coe_le_norm _)

/-- The functions of the Banach space have a derivative in `L⁴` in the half discs. -/
theorem isEdgeMap_disc (x : Centre S) {σ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hσ : ∀ v : Fin n → ℂ, (∀ k, (v k).im = 0) → σ v = v) {K : Set ℂ}
    (hKx : ∀ t ∈ K, 0 ≤ t.re → t ∈ discPiece x.1 ∧ bump x.1 (patch x.1 t) = 1)
    (u : MapSpace S n) : IsEdgeMap σ K (discValue x.1 u) (discDeriv x u) := by
  obtain ⟨z, hz, hzu⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofMap S n u)
  choose w hw using hz
  choose U hU hUw using fun k => exists_contDiff_eq x.1 (contDiff_discCutoff x.1)
    (tsupport_discCutoff_subset x.1) (w k).2.1
  have h1 (k : ℕ) (t : ℂ) (ht : 0 ≤ t.re) : U k t = discValue x.1 (z k) t := by
    rw [hUw k t ht, discValue_apply, ← hw k]
    rfl
  refine ⟨U, fun k => ⟨hU k, fun t ht h0 => ?_⟩, ?_, ?_⟩
  · refine hσ _ fun i => ?_
    have h2 := (w k).2.2 _ (patch_mem_boundary (mem_of_discCoord_mem (hKx t ht h0.ge).1).1 h0) i
    rw [hUw k t h0.ge]
    simp [h2]
  · have h2 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (((discValue x.1).continuous.tendsto u).comp hzu)
    exact h2.tendstoUniformlyOn.congr (.of_forall fun k t ht => (h1 k t ht.2).symm)
  · have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((discDeriv x).continuous.tendsto u).comp hzu)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => eLpNorm_mono_ae ?_
    let d (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (w k).1 p
    filter_upwards [coeFn_discDeriv x (w k) (d := d) fun p => rfl, HolomorphicDisc.ae_re_ne_zero]
      with t h3 h4
    by_cases ht : t ∈ {t ∈ K | 0 ≤ t.re}
    · have h5 : 0 < t.re := lt_of_le_of_ne ht.2 h4.symm
      obtain ⟨h6, h7⟩ := hKx t ht.1 ht.2
      have h8 : fderiv ℝ (U k) t = discDeriv x (z k) t := by
        have h8 : HasFDerivAt ((w k).1 ∘ patch x.1) (d (patch x.1 t) ∘L patchVector x.1 t) t :=
          (((w k).2.1.mdifferentiable (by simp) _).hasMFDerivAt.comp t
            (hasMFDerivAt_patch (mem_of_discCoord_mem h6).1 h5)).hasFDerivAt
        have h9 : U k =ᶠ[𝓝 t] (w k).1 ∘ patch x.1 := by
          filter_upwards [eventually_discCutoff_eq_one h6,
            (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h5] with s h9 h10
          rw [hUw k s (le_of_lt h10), h9, one_smul]
          rfl
        rw [← hw k, h3, indicator_of_mem h6, h7, one_smul]
        exact (h8.congr_of_eventuallyEq h9).fderiv
      rw [indicator_of_mem ht, Pi.sub_apply, h8]
      rfl
    · rw [indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _

end BareCurves
