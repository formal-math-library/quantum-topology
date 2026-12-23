/-
The end of an arc in a collar of a surface.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordCurve

/-!
# Arcs next to the boundary of a surface

An arc that ends transversely on the boundary of a surface is, in every collar, the graph of a
smooth function of the height next to its end.

## Main results

* `BorderedFloer.exists_eventually_comp_eq`: two functions of a parameter, one as a function of the
  other.
* `BorderedFloer.exists_endGraph`: the end of an arc in a collar.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer

/-- If the derivative of `h` at the beginning of an interval is not zero, a smooth function of the
parameter is there a smooth function of `h`. -/
theorem exists_eventually_comp_eq {h φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 δ)) (hφ : ContDiffOn ℝ ∞ φ (Icc 0 δ))
    (hd : derivWithin h (Icc 0 δ) 0 ≠ 0) :
    ∃ g : ℝ → ℝ, (∀ᶠ x in 𝓝 (h 0), ContDiffAt ℝ ∞ g x) ∧
      ∀ᶠ t in 𝓝[Icc 0 δ] 0, g (h t) = φ t := by
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  obtain ⟨H, hH, hHh⟩ := Clasper.exists_contDiff_eqOn_Icc hδ hh
  obtain ⟨Φ, hΦ, hΦφ⟩ := Clasper.exists_contDiff_eqOn_Icc hδ hφ
  have hHd : deriv H 0 ≠ 0 := by
    have h1 := ((hH.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt (s := Icc 0 δ)
    have h2 := (h1.congr (fun t ht => (hHh ht).symm) (hHh h0).symm).derivWithin
      (uniqueDiffOn_Icc hδ 0 h0)
    rwa [← h2]
  obtain ⟨L, hL, hLs⟩ := RibbonGraphB.exists_leftInverse_contDiffAt hH hHd
  refine ⟨Φ ∘ L, ?_, ?_⟩
  · rw [← hHh h0]
    exact hLs.mono fun x hx => hΦ.contDiffAt.comp x hx
  · filter_upwards [nhdsWithin_le_nhds hL, self_mem_nhdsWithin] with t ht htδ
    show Φ (L (h t)) = φ t
    rw [← hHh htδ, ht, hΦφ htδ]

variable {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) W]

/-- **The end of an arc in a collar.**  An arc that begins on the boundary of a surface,
transversely to it, is next to its beginning the graph of a smooth function in every collar. -/
theorem exists_endGraph {c : EuclideanHalfSpace 1 × Circle → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c) {γ : ℝ → W}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1)) {z : Circle}
    (h0 : γ 0 = c (halfLineMk 0, z))
    (hout : IsOutwardPointing (𝓡∂ 2) (γ 0)
      (-mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 (1 : ℝ))) :
    ∃ σ : ℝ → Circle, (∃ V ∈ 𝓝 (0 : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ σ V) ∧ σ 0 = z ∧
      ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), 0 ≤ p.1 →
        (c (halfLineMk p.1, p.2) ∈ γ '' Icc 0 1 ↔ p.2 = σ p.1) := by
  set q : EuclideanHalfSpace 1 × Circle := (halfLineMk 0, z)
  have hq := hc q
  set Λ := hq.localInverse with hΛ
  have hΛ0 : γ 0 ∈ Λ.source := h0 ▸ hq.localInverse_mem_source
  have hcΛ : ∀ w ∈ Λ.source, c (Λ w) = w := fun w hw => hq.localInverse_right_inv hw
  have hΛc : ∀ p, c p ∈ Λ.source → Λ (c p) = p := fun p hp => hci (hcΛ _ hp)
  have hΛs : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ Λ Λ.source := hq.localInverse_contMDiffOn
  -- the height, made large outside the collar
  classical
  let f : W → ℝ := fun w => if w ∈ Λ.source then halfLineCoord (Λ w).1 else 1
  have hfev : f =ᶠ[𝓝 (γ 0)] fun w => halfLineCoord (Λ w).1 := by
    filter_upwards [Λ.open_source.mem_nhds hΛ0] with w hw
    exact if_pos hw
  have hΛq : Λ (γ 0) = q := by rw [h0]; exact hΛc q (h0 ▸ hΛ0)
  have hf0 : f (γ 0) = 0 := by
    rw [hfev.self_of_nhds]
    simp only [hΛq, q]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have hfmin : ∀ w, f (γ 0) ≤ f w := fun w => by
    rw [hf0]
    by_cases hw : w ∈ Λ.source
    · rw [show f w = _ from if_pos hw]
      exact halfLineCoord_nonneg _
    · rw [show f w = _ from if_neg hw]
      exact zero_le_one
  have hfs : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f (γ 0) :=
    ContMDiffAt.congr_of_eventuallyEq (contMDiff_halfLineCoord.contMDiffAt.comp _
      (contMDiffAt_fst.comp _ (hΛs.contMDiffAt (Λ.open_source.mem_nhds hΛ0)))) hfev
  have hfne : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ 0) ≠ 0 := fun h1 => by
    have h2 : (f ∘ c) =ᶠ[𝓝 q] fun p => halfLineCoord p.1 := by
      have h3 := hq.contMDiffAt.continuousAt.eventually
        (show ∀ᶠ w in 𝓝 (c q), w ∈ Λ.source from Λ.open_source.mem_nhds (h0 ▸ hΛ0))
      filter_upwards [h3] with p hp
      show f (c p) = _
      rw [show f (c p) = _ from if_pos hp, hΛc p hp]
    have h4 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (f ∘ c) q = 0 := by
      have h5 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (c q) = 0 := h0 ▸ h1
      rw [mfderiv_comp q ((h0 ▸ hfs : ContMDiffAt _ _ _ f (c q)).mdifferentiableAt (by simp))
        (hq.contMDiffAt.mdifferentiableAt (by simp)), h5]
      exact ContinuousLinearMap.zero_comp _
    rw [h2.mfderiv_eq, show (fun p : EuclideanHalfSpace 1 × Circle => halfLineCoord p.1) =
      halfLineCoord ∘ Prod.fst from rfl, mfderiv_comp q
        ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      mfderiv_fst] at h4
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    refine hv (injective_mfderiv_halfLineCoord q.1 ?_)
    exact (DFunLike.congr_fun h4
      ((v, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).trans (map_zero _).symm
  have hneg := hout.mfderiv_neg (hfs.mdifferentiableAt (by simp)) hfmin hfne
  -- the curve in the collar
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z
  have hθ := isLocalDiffeomorph_circleExp (n := ∞) θ₀
  set E := hθ.localInverse
  have hE0 : Circle.exp θ₀ ∈ E.source := hθ.localInverse_mem_source
  have hEs : ∀ y ∈ E.source, Circle.exp (E y) = y := fun y hy => hθ.localInverse_right_inv hy
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), γ t ∈ Λ.source ∧ (Λ (γ t)).2 ∈ E.source := by
    have h1 : Tendsto γ (𝓝[Icc 0 1] 0) (𝓝 (γ 0)) := hγ.continuousOn 0 h01
    have h2 : ∀ᶠ w in 𝓝 (γ 0), w ∈ Λ.source ∧ (Λ w).2 ∈ E.source := by
      refine Eventually.and (Λ.open_source.mem_nhds hΛ0) ?_
      have h3 : ContinuousAt (fun w => (Λ w).2) (γ 0) := continuousAt_snd.comp
        (hΛs.contMDiffAt (Λ.open_source.mem_nhds hΛ0)).continuousAt
      exact h3.eventually_mem (E.open_source.mem_nhds (by simpa only [hΛq] using hE0))
    exact h1.eventually h2
  obtain ⟨δ, hδ, hδ1, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t ∈ Icc 0 δ, γ t ∈ Λ.source ∧ (Λ (γ t)).2 ∈ E.source := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), min_le_left _ _, fun t ht =>
      h1 ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right 1 (ε / 2))]
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ1
  set h : ℝ → ℝ := fun t => halfLineCoord (Λ (γ t)).1
  set φ : ℝ → ℝ := fun t => E (Λ (γ t)).2
  have hu : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ (fun t => Λ (γ t)) (Icc 0 δ) :=
    hΛs.comp (hγ.mono hsub) fun t ht => (hδe t ht).1
  have hh : ContDiffOn ℝ ∞ h (Icc 0 δ) := contMDiffOn_iff_contDiffOn.1
    (contMDiff_halfLineCoord.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hu))
  have hφ : ContDiffOn ℝ ∞ φ (Icc 0 δ) := contMDiffOn_iff_contDiffOn.1
    (hθ.localInverse_contMDiffOn.comp (contMDiff_snd.comp_contMDiffOn hu) fun t ht => (hδe t ht).2)
  have hd : derivWithin h (Icc 0 δ) 0 ≠ 0 := by
    let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ 0)).comp
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0)
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) (Icc 0 δ) 0 L :=
      ((hfs.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt 0
        ((hγ 0 h01).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mono hsub
    have h2 : HasFDerivWithinAt (f ∘ γ) L (Icc 0 δ) 0 :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    have h3 : HasDerivWithinAt h (L 1) (Icc 0 δ) 0 :=
      h2.hasDerivWithinAt.congr
        (fun t ht => (if_pos (hδe t ht).1 : f (γ t) = _).symm)
        (if_pos (hδe 0 ⟨le_rfl, hδ.le⟩).1 : f (γ 0) = _).symm
    rw [h3.derivWithin (uniqueDiffOn_Icc hδ 0 ⟨le_rfl, hδ.le⟩)]
    intro h4
    rw [map_neg] at hneg
    have h5 : L 1 = @id ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ 0)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 (1 : ℝ))) := rfl
    have h6 : -@id ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ 0)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) 0 (1 : ℝ))) < 0 := hneg
    rw [← h5, h4, neg_zero] at h6
    exact lt_irrefl _ h6
  obtain ⟨g, hg, hgφ⟩ := exists_eventually_comp_eq hδ hh hφ hd
  have hh0 : h 0 = 0 := by
    simp only [h, hΛq, q]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have hexp : ∀ t ∈ Icc 0 δ, Circle.exp (φ t) = (Λ (γ t)).2 := fun t ht => hEs _ (hδe t ht).2
  obtain ⟨ε, hε, hεδ, hgε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ t ∈ Icc 0 ε, g (h t) = φ t := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hgφ
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), min_le_left _ _, fun t ht =>
      h1 ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right δ (ε / 2))]
  have hsubε : Icc 0 ε ⊆ Icc 0 δ := Icc_subset_Icc_right hεδ
  have hε1 : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.le, hεδ.trans hδ1⟩
  have hpoint : ∀ t ∈ Icc 0 ε, Λ (γ t) = (halfLineMk (h t), Circle.exp (g (h t))) := fun t ht => by
    rw [hgε t ht, hexp t (hsubε ht)]
    exact Prod.ext (halfLineMk_coord _).symm rfl
  have hhε : 0 < h ε := by
    refine (halfLineCoord_nonneg _).lt_of_ne fun h1 => hε.ne (hγi h01 hε1 ?_)
    rw [← hcΛ _ hΛ0, ← hcΛ _ (hδe ε ⟨hε.le, hεδ⟩).1, hpoint 0 ⟨le_rfl, hε.le⟩,
      hpoint ε ⟨hε.le, le_rfl⟩, hh0, show h ε = 0 from h1.symm]
  have hfar : ∀ᶠ p : ℝ × Circle in 𝓝 (0, Circle.exp θ₀),
      c (halfLineMk p.1, p.2) ∉ γ '' Icc ε 1 := by
    have h1 : IsClosed (γ '' Icc ε 1) := (isCompact_Icc.image_of_continuousOn
      (hγ.continuousOn.mono (Icc_subset_Icc_left hε.le))).isClosed
    have h2 : ContinuousAt (fun p : ℝ × Circle => c (halfLineMk p.1, p.2)) (0, Circle.exp θ₀) :=
      (hc.contMDiff.continuous.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
        continuous_snd)).continuousAt
    refine h2.eventually_mem (h1.isOpen_compl.mem_nhds ?_)
    rintro ⟨t, ht, h3⟩
    exact (hε.trans_le ht.1).ne (hγi h01 ⟨hε.le.trans ht.1, ht.2⟩ (h0.trans h3.symm))
  refine ⟨fun x => Circle.exp (g x), ⟨{x | ContDiffAt ℝ ∞ g x}, hh0 ▸ hg, fun x hx =>
    (contMDiff_circleExp.contMDiffAt.comp x
      (show ContDiffAt ℝ ∞ g x from hx).contMDiffAt).contMDiffWithinAt⟩, ?_, ?_⟩
  · have h1 := congrArg Prod.snd (hpoint 0 ⟨le_rfl, hε.le⟩)
    rw [hΛq, hh0] at h1
    exact h1.symm
  filter_upwards [hfar, (continuous_fst.tendsto (0, Circle.exp θ₀)).eventually (gt_mem_nhds hhε)]
    with p hp hpε hp0
  constructor
  · rintro ⟨t, ht, h1⟩
    have htε : t ∈ Icc 0 ε := ⟨ht.1, not_lt.1 fun h2 => hp ⟨t, ⟨h2.le, ht.2⟩, h1⟩⟩
    have h2 := hpoint t htε
    rw [h1, hΛc _ (h1 ▸ (hδe t (hsubε htε)).1)] at h2
    have h3 := congrArg halfLineCoord (congrArg Prod.fst h2)
    simp only [halfLineCoord_mk_of_nonneg hp0] at h3
    rw [halfLineCoord_mk_of_nonneg (halfLineCoord_nonneg _)] at h3
    rw [h3]
    exact congrArg Prod.snd h2
  · intro h1
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc hε.le (hh.continuousOn.mono hsubε)
      (show p.1 ∈ Icc (h 0) (h ε) from ⟨by rwa [hh0], hpε.le⟩)
    refine ⟨t, ⟨ht.1, ht.2.trans hε1.2⟩, ?_⟩
    rw [← hcΛ _ (hδe t (hsubε ht)).1, hpoint t ht, h2, ← h1]

end BorderedFloer

end
