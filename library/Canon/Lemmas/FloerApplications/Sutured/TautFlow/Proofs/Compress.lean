/-
Compressing a handle of a side onto its axis, and the side as the cut side with the handle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement

/-!
# Compressing the handle of a disc cut

A side is the side cut along a meridian disc with the closed handle between the two ends of the
slab.  Scaling the discs of the chart horizontally, a diffeomorphism fixed outside the chart
carries the side into the cut side and a thin cylinder round the axis.

## Main results

* `FarFloer.Sutured.TautFlow.nonneg_iff_cut`
* `FarFloer.Sutured.TautFlow.exists_diffeomorph_compress`
-/

noncomputable section

open Set Metric Filter Function Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {k h₁ : N → ℝ} {τ : ℝ}

omit [T2Space N] in
/-- The closed cylinder between the ends of the slab lies in the chart. -/
theorem closedBall_prod_subset_source (hc : IsHandleCut k e τ h₁) :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source :=
  (Set.prod_mono (closedBall_subset_closedBall (by linarith [hc.pos])) subset_rfl).trans
    hc.slab_subset

omit [T2Space N] in
/-- In the chart the cut side lies over the disc from the height of the handle on. -/
theorem nonneg_cut_iff_height (hc : IsHandleCut k e τ h₁) {p : ℂ × ℝ} (hp : p ∈ e.source)
    (hp1 : ‖p.1‖ ≤ 1) : 0 ≤ h₁ (e p) ↔ handleHeight τ p.1 ≤ |p.2| := by
  rw [← handleModel_nonneg_iff hc.pos hp1, le_iff_lt_or_eq, le_iff_lt_or_eq,
    hc.pos_iff_chart p hp, eq_comm, hc.eq_zero_iff_chart p hp, eq_comm]

omit [T2Space N] in
/-- The side is the cut side with the handle. -/
theorem nonneg_iff_cut (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e) (x : N) :
    0 ≤ k x ↔ 0 ≤ h₁ x ∨ x ∈ e '' (closedBall 0 1 ×ˢ Icc (-τ) τ) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases hs : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hs
      exact .inr ⟨p, ⟨mem_closedBall_zero_iff.2 ((he.nonneg_iff (hc.slab_subset hp)).1 hx), hp.2⟩,
        rfl⟩
    · left
      rw [le_iff_lt_or_eq, hc.pos_iff x hs, eq_comm, hc.eq_zero_iff x hs, eq_comm]
      exact hx.lt_or_eq
  · rcases hx with hx | ⟨p, hp, rfl⟩
    · exact hc.nonneg_of_nonneg he hx
    · exact (he.nonneg_iff (closedBall_prod_subset_source hc hp)).2
        (mem_closedBall_zero_iff.1 hp.1)

open Classical in
/-- Two smooth maps of the model inverse to each other and fixed off a compact set inside a chart
give a diffeomorphism fixed off the chart. -/
theorem exists_diffeomorph_chartMap (hes : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {g g' : ℂ × ℝ → ℂ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (h : ∀ p, g' (g p) = p)
    (h' : ∀ p, g (g' p) = p) {S : Set (ℂ × ℝ)} (hS : IsCompact S) (hSe : S ⊆ e.source)
    (hfix : ∀ p ∉ S, g p = p) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      (∀ p ∈ e.source, Φ (e p) = e (g p)) ∧ ∀ x ∉ e '' S, Φ x = x := by
  have hfix' : ∀ p ∉ S, g' p = p := fun p hp => by
    conv_lhs => rw [← hfix p hp]
    exact h p
  have hclosed : IsClosed (e '' S) :=
    (hS.image_of_continuousOn (e.continuousOn.mono hSe)).isClosed
  let mk : (ℂ × ℝ → ℂ × ℝ) → N → N := fun f x => if x ∈ e.target then e (f (e.symm x)) else x
  have key : ∀ f : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ f → (∀ p ∉ S, f p = p) → Injective f →
      MapsTo f e.source e.source ∧ (∀ p ∈ e.source, mk f (e p) = e (f p)) ∧
      (∀ x ∉ e '' S, mk f x = x) ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ (mk f) := by
    intro f hf hff hfi
    have hmaps : MapsTo f e.source e.source := fun p hp => by
      by_cases hps : f p ∈ S
      · exact hSe hps
      · have : f p = p := hfi (hff _ hps)
        rwa [this]
    have hin : ∀ p ∈ e.source, mk f (e p) = e (f p) := fun p hp => by
      simp only [mk, if_pos (e.map_source hp), e.left_inv hp]
    have hout : ∀ x ∉ e '' S, mk f x = x := fun x hx => by
      by_cases hxe : x ∈ e.target
      · simp only [mk, if_pos hxe]
        rw [hff _ fun hm => hx ⟨_, hm, e.right_inv hxe⟩, e.right_inv hxe]
      · exact if_neg hxe
    refine ⟨hmaps, hin, hout, fun x => ?_⟩
    by_cases hxe : x ∈ e.target
    · have h1 := hes'.contMDiffAt (e.open_target.mem_nhds hxe)
      have h2 := hes.contMDiffAt (e.open_source.mem_nhds (hmaps (e.map_target hxe)))
      exact (h2.comp x (hf.contMDiff.contMDiffAt.comp x h1)).congr_of_eventuallyEq
        (eventually_of_mem (e.open_target.mem_nhds hxe) fun y hy => if_pos hy)
    · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem (hclosed.isOpen_compl.mem_nhds
        fun ⟨p, hp, hpx⟩ => hxe (hpx ▸ e.map_source (hSe hp))) hout)
  obtain ⟨hm, hin, hout, hsm⟩ := key g hg hfix (LeftInverse.injective h)
  obtain ⟨hm', hin', hout', hsm'⟩ := key g' hg' hfix' (LeftInverse.injective h')
  refine ⟨{ toFun := mk g
            invFun := mk g'
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun := hsm
            contMDiff_invFun := hsm' }, hin, hout⟩
  · by_cases hxe : x ∈ e.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hxe, e.right_inv hxe⟩
      rw [hin p hp, hin' _ (hm hp), h]
    · simp only [mk, if_neg hxe]
  · by_cases hxe : x ∈ e.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x := ⟨_, e.map_target hxe, e.right_inv hxe⟩
      rw [hin' p hp, hin _ (hm' hp), h']
    · simp only [mk, if_neg hxe]

omit [T2Space N] in
/-- A cylinder somewhat higher and wider than the handle lies in the chart. -/
theorem exists_cylinder_subset (hc : IsHandleCut k e τ h₁) :
    ∃ σ, τ < σ ∧ closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-σ) σ ⊆ e.source := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_slab τ).exists_thickening_subset_open e.open_source hc.slab_subset
  refine ⟨τ + δ / 2, by linarith, fun p hp => hsub (mem_thickening_iff.2
    ⟨(p.1, max (-τ) (min τ p.2)), ⟨hp.1, le_max_left _ _,
      max_le (by linarith [hc.pos]) (min_le_left _ _)⟩, ?_⟩)⟩
  rw [Prod.dist_eq, dist_self]
  refine max_lt hδ ((?_ : dist p.2 _ ≤ δ / 2).trans_lt (by linarith))
  have h1 := hp.2.1
  have h2 := hp.2.2
  simp only [Real.dist_eq, abs_le]
  constructor <;> rcases max_cases (-τ) (min τ p.2) with ⟨e1, d1⟩ | ⟨e1, d1⟩ <;>
    rcases min_cases τ p.2 with ⟨e2, d2⟩ | ⟨e2, d2⟩ <;> linarith [hc.pos]

/-- A diffeomorphism fixed outside the chart carries the side into the cut side and a thin
cylinder round the axis of the handle. -/
theorem exists_diffeomorph_compress (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e)
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, ∀ x, 0 ≤ k x →
      0 ≤ h₁ (Φ x) ∨ Φ x ∈ e '' (closedBall 0 r ×ˢ Icc (-τ) τ) := by
  have hτ := hc.pos
  obtain ⟨σ, hτσ, hsrc⟩ := exists_cylinder_subset hc
  set δ := min r 1
  have hδ0 : 0 < δ := lt_min hr one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set β : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t ^ 2 - τ ^ 2) / (σ ^ 2 - τ ^ 2))
  set f : ℝ → ℝ → ℝ := fun t u =>
    1 - β t * (1 - δ) * (1 - Real.smoothTransition ((u - 1) / τ))
  have hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hk : ∀ t, 0 ≤ β t * (1 - δ) ∧ β t * (1 - δ) < 1 := fun t =>
    ⟨mul_nonneg (hβ t).1 (by linarith), by nlinarith [(hβ t).1, (hβ t).2]⟩
  have hf0 : ∀ t u, 0 < f t u ∧ f t u ≤ 1 := fun t u => by
    have h1 := Real.smoothTransition.nonneg ((u - 1) / τ)
    have h2 := Real.smoothTransition.le_one ((u - 1) / τ)
    obtain ⟨h3, h4⟩ := hk t
    constructor <;> simp only [f] <;> nlinarith
  have hmono : ∀ t, Monotone (f t) := fun t u v huv => by
    have := Real.smoothTransition.monotone (show (u - 1) / τ ≤ (v - 1) / τ by gcongr)
    simp only [f]
    nlinarith [(hk t).1]
  have hfs : ∀ t, ContDiff ℝ ∞ (f t) := fun t => contDiff_const.sub (contDiff_const.mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))
  have hβs : ContDiff ℝ ∞ β := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  set C : ℝ → ℂ → ℂ := fun t => radialScaleAbout (0 : ℂ) (f t)
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℂ => C p.1 p.2 :=
    contDiff_const.add ((contDiff_const.sub (((hβs.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((((contDiff_snd.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _))))).smul
      (contDiff_snd.sub contDiff_const))
  obtain ⟨ψ, hψ, hψC, hCψ⟩ := exists_inverse_family hC
    (fun t => radialScaleAbout_bijective (hfs t).continuous (fun u => (hf0 t u).1) (hmono t))
    fun t q => LinearMap.ker_eq_bot.1 (by
      by_contra h
      exact (det_fderiv_radialScaleAbout_pos (c := (0 : ℂ)) (hfs t) (fun u => (hf0 t u).1)
        (hmono t) q).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  have hCeq : ∀ t w, C t w = f t (‖w‖ ^ 2) • w := fun t w => by simp [C, radialScaleAbout]
  set S := closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-σ) σ
  have hfix : ∀ p : ℂ × ℝ, p ∉ S → (C p.2 p.1, p.2) = p := fun p hp => by
    suffices hf1 : f p.2 (‖p.1‖ ^ 2) = 1 by rw [hCeq, hf1, one_smul]
    simp only [S, mem_prod, mem_closedBall_zero_iff, not_and_or, not_le, mem_Icc] at hp
    rcases hp with hp | hp
    · have : 1 ≤ (‖p.1‖ ^ 2 - 1) / τ := by
        rw [le_div_iff₀ hτ]
        nlinarith
      simp [f, Real.smoothTransition.one_of_one_le this]
    · have h1 : σ ^ 2 ≤ p.2 ^ 2 := by rcases hp with hp | hp <;> nlinarith
      have : 1 ≤ (p.2 ^ 2 - τ ^ 2) / (σ ^ 2 - τ ^ 2) := by
        rw [le_div_iff₀ (by nlinarith)]
        linarith
      simp [f, β, Real.smoothTransition.one_of_one_le this]
  obtain ⟨Φ, hΦ, hΦfix⟩ := exists_diffeomorph_chartMap he.contMDiffOn he.contMDiffOn_symm
    (g := fun p => (C p.2 p.1, p.2)) (g' := fun p => (ψ p.2 p.1, p.2))
    ((hC.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd)
    ((hψ.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd)
    (fun p => Prod.ext (hψC _ _) rfl) (fun p => Prod.ext (hCψ _ _) rfl)
    ((isCompact_closedBall _ _).prod isCompact_Icc) hsrc hfix
  refine ⟨Φ, fun x hx => ?_⟩
  by_cases hxS : x ∈ e '' S
  · obtain ⟨p, hp, rfl⟩ := hxS
    have hps := hsrc hp
    have hp1 := (he.nonneg_iff hps).1 hx
    rw [hΦ p hps]
    have hC1 : ‖C p.2 p.1‖ ≤ 1 := by
      rw [hCeq, norm_smul, Real.norm_of_nonneg (hf0 _ _).1.le]
      exact mul_le_one₀ (hf0 _ _).2 (norm_nonneg _) hp1
    by_cases ht : |p.2| ≤ τ
    · refine .inr ⟨(C p.2 p.1, p.2), ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ht⟩, rfl⟩
      have hu : (‖p.1‖ ^ 2 - 1) / τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg p.1]) hτ.le
      have hv : (p.2 ^ 2 - τ ^ 2) / (σ ^ 2 - τ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs]; nlinarith [abs_nonneg p.2])
          (by nlinarith)
      rw [hCeq, norm_smul, Real.norm_of_nonneg (hf0 _ _).1.le]
      simp only [f, β, Real.smoothTransition.zero_of_nonpos hu,
        Real.smoothTransition.zero_of_nonpos hv, sub_zero, one_mul, mul_one, sub_sub_cancel]
      exact (mul_le_of_le_one_right hδ0.le hp1).trans (min_le_left _ _)
    · have hps' : ((C p.2 p.1, p.2) : ℂ × ℝ) ∈ e.source :=
        hsrc ⟨mem_closedBall_zero_iff.2 (hC1.trans (by linarith)), hp.2⟩
      exact .inl ((nonneg_cut_iff_height hc hps' hC1).2
        ((handleHeight_mem hτ hC1).2.trans (not_le.1 ht).le))
  · rw [hΦfix x hxS]
    refine .inl (((nonneg_iff_cut hc he x).1 hx).resolve_right fun h => hxS ?_)
    exact image_mono (Set.prod_mono (closedBall_subset_closedBall (by linarith))
      (Icc_subset_Icc (by linarith) hτσ.le)) h

end FarFloer.Sutured.TautFlow

end
