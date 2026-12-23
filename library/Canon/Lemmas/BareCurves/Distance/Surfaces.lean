/-
Injective maps of surfaces that are nearly conformal, and their limits.
-/
import Canon.Lemmas.BareCurves.Distance.Distortion
import Canon.Lemmas.BareCurves.Distance.Plane
import Canon.Lemmas.BareCurves.HolomorphicCoordinate
import Canon.Lemmas.BareCurves.HolomorphicSmooth
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ConformalMap
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Limits of nearly conformal maps of surfaces

## Main results

* `BareCurves.isHolomorphicUpTo_of_isConformalUpTo`: nearly conformal maps nearly keep the complex
  structure.
* `BareCurves.isHolomorphic_of_isConformalUpTo`: limits of injective maps whose distortion tends to
  zero are holomorphic.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (exists_hasFDerivAt_comp_symm)
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {φ : S → T}

omit [BorderedRiemannSurface S] in
/-- The derivative of a map of surfaces, in a chart of the target. -/
private theorem exists_hasMFDerivAt_toComplex_comp {p : S}
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) (hp : φ p ∈ (𝓡∂ 2).interior T)
    {c : OpenPartialHomeomorph T (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) T) (hpc : φ p ∈ c.source) :
    ∃ a : ℂ, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => toComplex (c (φ q))) p
      (((ContinuousLinearMap.mul ℝ ℂ a).comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)).comp
        (surfaceDeriv φ p)) := by
  set d := chartAt (EuclideanHalfSpace 2) (φ p)
  have hH : DifferentiableAt ℂ (toComplex ∘ (c ∘ d.symm) ∘ ofComplex) (toComplex (d (φ p))) := by
    refine (BorderedRiemannSurface.isHolomorphicInside d (chart_mem_atlas _ _) c
      hc).differentiableAt (((isOpen_lt continuous_const Complex.continuous_im).inter
        ((d.symm ≫ₕ c).open_source.preimage continuous_ofComplex)).mem_nhds ⟨?_, ?_⟩)
    · exact BorderedRiemannSurface.toComplex_chart_im_pos (chart_mem_atlas _ _)
        (mem_chart_source _ _) hp
    · rw [mem_preimage, ofComplex_toComplex]
      refine ⟨mem_chart_target _ _, ?_⟩
      change d.symm (d (φ p)) ∈ c.source
      rwa [d.left_inv (mem_chart_source _ _)]
  have h := hasMFDerivAt_of_hasDerivAt (h := fun p => toComplex (c p))
    (continuous_toComplex.continuousAt.comp (c.continuousAt hpc)) hH.hasDerivAt
  exact ⟨_, h.comp p hφ.hasMFDerivAt⟩

/-- A map of surfaces that is conformal up to `r` is so in the charts. -/
private theorem exists_hasFDerivAt_charts {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) S) {d : OpenPartialHomeomorph T (EuclideanHalfSpace 2)}
    (hd : d ∈ atlas (EuclideanHalfSpace 2) T) {z : ℂ} (hz : 0 < z.im) (hzc : ofComplex z ∈ c.target)
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (c.symm (ofComplex z)))
    (hi : φ (c.symm (ofComplex z)) ∈ (𝓡∂ 2).interior T) (hs : φ (c.symm (ofComplex z)) ∈ d.source)
    {r : ℝ} (hr : IsConformalUpTo r (surfaceDeriv φ (c.symm (ofComplex z)))) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => toComplex (d (φ (c.symm (ofComplex z))))) L z ∧
      ‖L Complex.I - Complex.I * L 1‖ ≤ r * ‖L 1‖ := by
  obtain ⟨a, ha⟩ := exists_hasFDerivAt_comp_symm (V := ℂ) hc hz hzc
  obtain ⟨a', ha'⟩ := exists_hasMFDerivAt_toComplex_comp hφ hi hd hs
  refine ⟨_, ha _ ha'.mdifferentiableAt, ?_⟩
  have hn (v : EuclideanSpace ℝ (Fin 2)) : ‖planeEquiv v‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two, planeEquiv_apply]
    simp [add_comm]
  have ht (v : EuclideanSpace ℝ (Fin 2)) : planeEquiv (turn v) = Complex.I * planeEquiv v := by
    apply Complex.ext <;> simp [planeEquiv_apply, turn]
  set D := surfaceDeriv φ (c.symm (ofComplex z))
  set b := SkeinsOnBranes.Disc.planeEquiv.symm (a * 1)
  have hb : SkeinsOnBranes.Disc.planeEquiv.symm (a * Complex.I) = turn b := by
    rw [ContinuousLinearEquiv.symm_apply_eq, FurtherProofs.OoguriVafa.planeEquiv_turn,
      ContinuousLinearEquiv.apply_symm_apply]
    ring
  have h1 : mvfderiv (𝓡∂ 2) (fun q => toComplex (d (φ q))) (c.symm (ofComplex z)) (turn b) =
      a' * planeEquiv (D (turn b)) := DFunLike.congr_fun ha'.mfderiv _
  have h2 : mvfderiv (𝓡∂ 2) (fun q => toComplex (d (φ q))) (c.symm (ofComplex z)) b =
      a' * planeEquiv (D b) := DFunLike.congr_fun ha'.mfderiv _
  show ‖mvfderiv (𝓡∂ 2) (fun q => toComplex (d (φ q))) (c.symm (ofComplex z))
      (SkeinsOnBranes.Disc.planeEquiv.symm (a * Complex.I)) -
    Complex.I * mvfderiv (𝓡∂ 2) (fun q => toComplex (d (φ q))) (c.symm (ofComplex z)) b‖ ≤
      r * ‖mvfderiv (𝓡∂ 2) (fun q => toComplex (d (φ q))) (c.symm (ofComplex z)) b‖
  rw [hb, h1, h2, mul_left_comm, ← ht, ← mul_sub, ← map_sub, norm_mul, norm_mul, hn, hn,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr b) (norm_nonneg _)

/-- The inverse of a chart is smooth in the complex coordinate. -/
private theorem contMDiffOn_symm_ofComplex {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : c ∈ atlas (EuclideanHalfSpace 2) S) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞
      (fun z => c.symm (ofComplex z)) {z | 0 ≤ z.im ∧ ofComplex z ∈ c.target} := by
  let q : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod (-Complex.reCLM)
  have hq (ζ : ℂ) : (⟨-(q ζ).2, (q ζ).1⟩ : ℂ) = ζ := by
    apply Complex.ext <;> simp [q]
  refine ((contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas hc)).comp
    q.contDiff.contMDiff.contMDiffOn fun a ha => ?_).congr fun a ha => ?_
  · refine ⟨ha.1, ?_⟩
    rw [hq]
    exact ha.2
  · rw [Function.comp_apply, edgePoint, hq]

/-- A smooth map of surfaces that is conformal up to `r ≤ 1` changes the complex structure by at
most `r`. -/
theorem isHolomorphicUpTo_of_isConformalUpTo (hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hi : ∀ p ∈ (𝓡∂ 2).interior S, φ p ∈ (𝓡∂ 2).interior T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ p, IsConformalUpTo r (surfaceDeriv φ p)) : IsHolomorphicUpTo r φ := by
  refine ⟨hφ.continuous, fun c hc d hd z hz hzs => ?_⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => toComplex (d (φ (c.symm (ofComplex z)))))
      {z | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (φ ⁻¹' d.source)} :=
    contMDiff_toComplex.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hd)).comp (hφ.comp_contMDiffOn
        ((contMDiffOn_symm_ofComplex hc).mono fun w hw => ⟨hw.1.le, hw.2.1⟩)) fun w hw => hw.2.2)
  obtain ⟨L, hL, hLr⟩ := exists_hasFDerivAt_charts hc hd hz hzs.1
    (hφ.mdifferentiable (by simp) _) (hi _ (symm_ofComplex_mem_interior hc hz hzs.1)) hzs.2 (h _)
  refine ⟨(h1.contMDiffAt
    ((isOpen_chartDomain hφ.continuous c d).mem_nhds ⟨hz, hzs⟩)).contDiffAt, ?_⟩
  have h2 : ‖L 1 + Complex.I * L Complex.I‖ = ‖L Complex.I - Complex.I * L 1‖ := by
    rw [show L 1 + Complex.I * L Complex.I = Complex.I * (L Complex.I - Complex.I * L 1) by
      linear_combination L 1 * Complex.I_sq, norm_mul, Complex.norm_I, one_mul]
  have h3 : 2 * ‖L 1‖ ≤ ‖L 1 - Complex.I * L Complex.I‖ + ‖L 1 + Complex.I * L Complex.I‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [show L 1 - Complex.I * L Complex.I + (L 1 + Complex.I * L Complex.I) = 2 * L 1 by ring,
      norm_mul, Complex.norm_ofNat]
  simp only [hL.fderiv, Function.comp_def]
  rw [h2] at h3 ⊢
  exact hLr.trans (mul_le_mul_of_nonneg_left (by nlinarith [hr.2, norm_nonneg (L 1)]) hr.1)

/-- **Limits of injective maps of surfaces whose distortion tends to zero are holomorphic.** -/
theorem isHolomorphic_of_isConformalUpTo {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → S → T}
    (hφ : ∀ n, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (φ n)) (hinj : ∀ n, Function.Injective (φ n))
    (hi : ∀ n, ∀ p ∈ (𝓡∂ 2).interior S, φ n p ∈ (𝓡∂ 2).interior T) {e : S → T} (he : Continuous e)
    (hlim : ∀ p, Tendsto (fun x : ι × S => φ x.1 x.2) (l ×ˢ 𝓝 p) (𝓝 (e p)))
    (hc : ∀ r > 0, ∀ᶠ n in l, ∀ p, IsConformalUpTo r (surfaceDeriv (φ n) p)) : IsHolomorphic e := by
  refine ⟨he, fun c hcS d hdT z hz => ?_⟩
  set g : ℂ → ℂ := toComplex ∘ (d ∘ e ∘ c.symm) ∘ ofComplex
  set p := c.symm (ofComplex z)
  obtain ⟨A, hA, D, hD, hAD⟩ : ∃ A ∈ l, ∃ D ∈ 𝓝 p, ∀ n ∈ A, ∀ q ∈ D, φ n q ∈ d.source ∧
      ‖toComplex (d (φ n q))‖ < ‖toComplex (d (e p))‖ + 1 := by
    have h0 : ∀ᶠ t in 𝓝 (e p), t ∈ d.source := d.open_source.mem_nhds hz.2.2
    have h1 : ∀ᶠ t in 𝓝 (e p), t ∈ d.source ∧
        ‖toComplex (d t)‖ < ‖toComplex (d (e p))‖ + 1 := h0.and
      (((continuous_norm.comp continuous_toComplex).continuousAt.comp
        (d.continuousAt hz.2.2)).eventually_lt continuousAt_const (lt_add_one _))
    obtain ⟨A, hA, D, hD, h⟩ := mem_prod_iff.1 ((hlim p) h1)
    exact ⟨A, hA, D, hD, fun n hn q hq => h (a := (n, q)) ⟨hn, hq⟩⟩
  let U : Set ℂ := {z | 0 < z.im ∧
    ofComplex z ∈ c.target ∩ c.symm ⁻¹' (interior D ∩ e ⁻¹' d.source)}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.isOpen_inter_preimage_symm (_root_.isOpen_interior.inter
      (d.open_source.preimage he))).preimage continuous_ofComplex)
  have hzU : z ∈ U := ⟨hz.1, hz.2.1, mem_interior_iff_mem_nhds.2 hD, hz.2.2⟩
  have hUi {w : ℂ} (hw : w ∈ U) : c.symm (ofComplex w) ∈ (𝓡∂ 2).interior S :=
    symm_ofComplex_mem_interior hcS hw.1 hw.2.1
  have hUD {n : ι} (hn : n ∈ A) {w : ℂ} (hw : w ∈ U) := hAD n hn _ (interior_subset hw.2.2.1)
  let f (n : ι) (w : ℂ) : ℂ := toComplex (d (φ n (c.symm (ofComplex w))))
  have key : DifferentiableOn ℂ g U := by
    refine differentiableOn_of_tendsto (l := l) (f := f) (B := ‖toComplex (d (e p))‖ + 1) hU ?_ ?_
      ?_ ?_
    · filter_upwards [hA] with n hn
      refine ⟨?_, ?_⟩
      · have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f n) U :=
          contMDiff_toComplex.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas hdT)).comp ((hφ n).comp_contMDiffOn
              ((contMDiffOn_symm_ofComplex hcS).mono fun w hw => ⟨hw.1.le, hw.2.1⟩))
                fun w hw => (hUD hn hw).1)
        exact h1.contDiffOn.of_le (by exact_mod_cast le_top)
      · intro w hw w' hw' hww
        have h1 := hinj n (d.injOn (hUD hn hw).1 (hUD hn hw').1 (toComplex_injective hww))
        have h2 := congrArg toComplex (c.symm.injOn hw.2.1 hw'.2.1 h1)
        rwa [toComplex_ofComplex hw.1.le, toComplex_ofComplex hw'.1.le] at h2
    · filter_upwards [hA] with n hn w hw using (hUD hn hw).2.le
    · intro r hr
      filter_upwards [hA, hc r hr] with n hn hr' w hw
      obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_charts hcS hdT hw.1 hw.2.1
        ((hφ n _).mdifferentiableAt (by simp)) (hi n _ (hUi hw)) (hUD hn hw).1 (hr' _)
      rwa [hL.fderiv]
    · refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
      have h1 : ContinuousAt (fun w => c.symm (ofComplex w)) x :=
        (c.continuousAt_symm hx.2.1).comp continuous_ofComplex.continuousAt
      have h2 : ContinuousAt (fun t => toComplex (d t)) (e (c.symm (ofComplex x))) :=
        continuous_toComplex.continuousAt.comp (d.continuousAt hx.2.2.2)
      have h3 : Tendsto (fun y : ι × ℂ => g y.2) (l ×ˢ 𝓝[U] x) (𝓝 (g x)) :=
        (ContinuousAt.comp (f := fun w => e (c.symm (ofComplex w))) h2
          (he.continuousAt.comp h1)).tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have h4 : Tendsto (fun y : ι × ℂ => f y.1 y.2) (l ×ˢ 𝓝[U] x) (𝓝 (g x)) :=
        h2.tendsto.comp ((hlim _).comp (tendsto_fst.prodMk
          (h1.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds))))
      exact (h3.prodMk_nhds h4).mono_right (nhds_le_uniformity _)
  exact (key.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

end BareCurves
