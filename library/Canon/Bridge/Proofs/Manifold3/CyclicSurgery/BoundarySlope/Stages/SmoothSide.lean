/-
A smooth structure in which a collared side is a regular sublevel.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SurfaceAtlas
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Collared sides as regular sublevels

A compact 3-manifold with a collared surface, above which lies a given closed set, has a smooth
structure and a smooth function on it whose zeros are the surface, all regular, and which is
nonnegative exactly on the set: the product structure of the collar is extended by straightening
handles, and the height of the collar is flattened to a sign away from the surface.

## Main results

* `CyclicSurgery.exists_smooth_side`
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery

/-- A smooth function of one variable with the sign of the variable, equal to it near zero and
constant from distance three quarters on. -/
theorem exists_signProfile : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ u, 3 / 4 ≤ u → ψ u = 1) ∧
    (∀ u, u ≤ -(3 / 4) → ψ u = -1) ∧ (∀ u, 0 ≤ ψ u ↔ 0 ≤ u) ∧ (∀ u, ψ u = 0 ↔ u = 0) ∧
    ψ =ᶠ[𝓝 0] id := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let σ : ℝ → ℝ := fun u => 2 * Real.smoothTransition (4 * u) - 1
  let ψ : ℝ → ℝ := fun u => φ u * u + (1 - φ u) * σ u
  have hσp : ∀ u, 1 / 2 ≤ u → σ u = 1 := fun u hu => by
    simp [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u by linarith)]
    norm_num
  have hσn : ∀ u, u ≤ 0 → σ u = -1 := fun u hu => by
    simp [σ, Real.smoothTransition.zero_of_nonpos (show 4 * u ≤ 0 by linarith)]
  have hin : ∀ u, |u| ≤ 1 / 2 → ψ u = u := fun u hu => by
    simp [ψ, φ.one_of_mem_closedBall (show u ∈ Metric.closedBall (0 : ℝ) (1 / 2) by simpa using hu)]
  have hp : ∀ u, 0 < u → 0 < ψ u := fun u hu => by
    rcases le_or_gt |u| (1 / 2) with h | h
    · rwa [hin u h]
    · show 0 < φ u * u + (1 - φ u) * σ u
      rw [abs_of_pos hu] at h
      rw [hσp u h.le]
      nlinarith [φ.nonneg (x := u), φ.le_one (x := u)]
  have hn : ∀ u, u < 0 → ψ u < 0 := fun u hu => by
    rcases le_or_gt |u| (1 / 2) with h | h
    · rwa [hin u h]
    · show φ u * u + (1 - φ u) * σ u < 0
      rw [hσn u hu.le]
      rw [abs_of_neg hu] at h
      nlinarith [φ.nonneg (x := u), φ.le_one (x := u)]
  have h0 : ψ 0 = 0 := hin 0 (by norm_num)
  have hσ : ContDiff ℝ ∞ σ :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).sub
      contDiff_const
  refine ⟨ψ, (φ.contDiff.mul contDiff_id).add ((contDiff_const.sub φ.contDiff).mul hσ),
    fun u hu => ?_, fun u hu => ?_, fun u => ?_, fun u => ?_, ?_⟩
  · simp [ψ, hσp u (by linarith), φ.zero_of_le_dist
      (show (3 / 4 : ℝ) ≤ dist u 0 by simpa using hu.trans (le_abs_self u))]
  · simp [ψ, hσn u (by linarith), φ.zero_of_le_dist
      (show (3 / 4 : ℝ) ≤ dist u 0 by simpa using (le_neg.1 hu).trans (neg_le_abs u))]
  · exact ⟨fun h => not_lt.1 fun hu => (hn u hu).not_ge h,
      fun h => h.lt_or_eq.elim (fun h => (hp u h).le) (fun h => h ▸ h0.ge)⟩
  · refine ⟨fun h => ?_, fun h => h ▸ h0⟩
    rcases lt_trichotomy u 0 with hu | hu | hu
    exacts [absurd h (hn u hu).ne, hu, absurd h (hp u hu).ne']
  · exact eventually_of_mem (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun u hu => hin u (by simpa using hu)

variable {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]

/-- **A collared side as a regular sublevel.** -/
theorem exists_smooth_side
    (hW : ∀ x : W, ∃ φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    {X : Set W} (hX : IsClosed X) (C : Canon.TwoSidedCut W) (hCS : C.surface = frontier X)
    (hS : Canon.HasPlaneCharts C.surface) (hC : ∀ s t, C.collar (s, t) ∈ X ↔ 0 ≤ t) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (H : W → ℝ), IsManifold (𝓡 3) ∞ W ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) ∧
      (∀ x, H x = 0 ↔ x ∈ frontier X) ∧ ∀ x, 0 ≤ H x ↔ x ∈ X := by
  classical
  obtain ⟨ψ, hψ, hψ1, hψ1', hψn, hψ0, hψid⟩ := exists_signProfile
  let c : C.surface × Ioo (-1 : ℝ) 1 → W := fun p => C.collar (p.1, p.2)
  have hc : IsOpenEmbedding c :=
    C.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let τ : W → ℝ := Function.extend c (fun p => (p.2 : ℝ)) fun x => if x ∈ X then 1 else -1
  have hτ : ∀ p, τ (c p) = p.2 := hc.injective.extend_apply _ _
  have hsign : ∀ x, (0 ≤ τ x ↔ x ∈ X) ∧ (τ x = 0 ↔ x ∈ C.surface) := fun x => by
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      rw [hτ]
      refine ⟨(hC p.1 p.2).symm, fun h => ?_, fun h => ?_⟩
      · show C.collar (p.1, (p.2 : ℝ)) ∈ C.surface
        rw [h, C.collar_zero]
        exact p.1.2
      · exact (congrArg Prod.snd (C.isOpenEmbedding.injective
          (a₁ := ((⟨c p, h⟩ : C.surface), (0 : ℝ))) (a₂ := (p.1, (p.2 : ℝ)))
          (C.collar_zero ⟨c p, h⟩))).symm
    · rw [show τ x = if x ∈ X then 1 else -1 from
        Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩]
      refine ⟨?_, fun h => ?_, fun h => absurd ⟨(⟨x, h⟩, ⟨0, by simp⟩), C.collar_zero ⟨x, h⟩⟩ hr⟩
      · split_ifs with hx <;> simp [hx]
      · split_ifs at h <;> norm_num at h
  let slab := c '' {p | |(p.2 : ℝ)| ≤ 3 / 4}
  have := isCompact_iff_compactSpace.1 C.isCompact
  have hslab : IsCompact slab := by
    refine IsCompact.image ?_ hc.continuous
    have : IsCompact {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 3 / 4} := by
      refine IsEmbedding.subtypeVal.isInducing.isCompact_iff.2 ?_
      convert isCompact_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4) using 1
      ext t
      exact ⟨fun ⟨t', h, e⟩ => e ▸ abs_le.1 h,
        fun h => ⟨⟨t, by linarith [h.1], by linarith [h.2]⟩, abs_le.2 h, rfl⟩⟩
    exact (isCompact_univ.prod this).of_isClosed_subset
      (isClosed_le (continuous_abs.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const) fun p hp => ⟨mem_univ _, hp⟩
  have hfar : ∀ x ∉ slab, ψ (τ x) = if x ∈ X then 1 else -1 := fun x hx => by
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      have h34 : (3 / 4 : ℝ) < |(p.2 : ℝ)| := lt_of_not_ge fun h => hx ⟨p, h, rfl⟩
      rw [hτ]
      split_ifs with hp
      · rw [abs_of_nonneg ((hC p.1 p.2).1 hp)] at h34
        exact hψ1 _ h34.le
      · rw [abs_of_neg (lt_of_not_ge fun h => hp ((hC p.1 p.2).2 h))] at h34
        exact hψ1' _ (by linarith)
    · rw [show τ x = if x ∈ X then 1 else -1 from
        Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩]
      split_ifs
      exacts [hψ1 _ (by norm_num), hψ1' _ (by norm_num)]
  obtain ⟨P, _, hPm, hKP, -, hτs, hτd⟩ :=
    Canon.exists_smooth_product hS hc hτ (isCompact_univ : IsCompact (univ : Set C.surface))
  have hsP : slab ⊆ P :=
    Subset.trans (image_mono (t := univ ×ˢ univ) fun p _ => ⟨mem_univ p.1, mem_univ p.2⟩) hKP
  obtain ⟨O, _, hOm, hO, V, g, hKV, hgj, hg⟩ :=
    Canon.Smoothing.exists_smoothNeighbourhood Canon.Smoothing.handleStraightens
      P.isOpen.isOpenEmbedding_subtypeVal (K := Subtype.val ⁻¹' slab)
      ((IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
        (hsP.trans Subtype.range_coe.superset)).2 hslab) isCompact_univ fun x _ => hW x
  -- the height on the neighbourhood
  let H : W → ℝ := fun x => ψ (τ x)
  have hτV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : V => τ v.1 := hτs.comp contMDiff_subtype_val
  have hHg : (fun w : O => H w) ∘ g = ψ ∘ fun v : V => τ v.1 := funext fun v => by simp [H, hgj]
  have hlocal : ∀ w : O, (∃ v, g v = w) ∨
      ((fun z : O => H z) =ᶠ[𝓝 w] fun _ => H w) ∧ H w ≠ 0 := fun w => by
    by_cases hw : (w : W) ∈ slab
    · exact .inl ⟨⟨⟨w, hsP hw⟩, hKV hw⟩, Subtype.ext (hgj _)⟩
    have hwF : (w : W) ∉ frontier X := fun h => hw (by
      rw [← hCS] at h
      exact ⟨(⟨_, h⟩, ⟨0, by simp⟩), by norm_num, C.collar_zero ⟨_, h⟩⟩)
    rw [hX.frontier_eq, Set.mem_sdiff, not_and_not_right] at hwF
    obtain ⟨U, hU, hwU, hUX⟩ : ∃ U : Set W, IsOpen U ∧ (w : W) ∈ U ∧
        ∀ z ∈ U, (z ∈ X ↔ (w : W) ∈ X) := by
      by_cases hwX : (w : W) ∈ X
      · exact ⟨interior X, isOpen_interior, hwF hwX,
          fun z hz => iff_of_true (interior_subset hz) hwX⟩
      · exact ⟨Xᶜ, hX.isOpen_compl, hwX, fun z hz => iff_of_false hz hwX⟩
    refine .inr ⟨eventually_of_mem ((continuous_subtype_val.continuousAt).preimage_mem_nhds
      ((hslab.isClosed.isOpen_compl.inter hU).mem_nhds ⟨hw, hwU⟩)) fun z hz => ?_, ?_⟩
    · simp only [H, hfar _ hw, hfar _ hz.1, hUX _ hz.2]
    · simp only [H, hfar _ hw]
      split_ifs <;> norm_num
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun w : O => H w := fun w => by
    rcases hlocal w with ⟨v, rfl⟩ | ⟨he, -⟩
    · refine (((hψ.comp_contMDiff hτV).contMDiffAt.comp (g v) (hg v).localInverse_contMDiffAt)
        ).congr_of_eventuallyEq ?_
      filter_upwards [(hg v).localInverse_eventuallyEq_right] with z hz
      simp only [Function.comp_apply, id_eq] at hz ⊢
      rw [← hgj]
      exact (congrArg (fun z : O => H z) hz).symm
    · exact contMDiffAt_const.congr_of_eventuallyEq he
  have hreg : ∀ w : O, H w = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : O => H z) w ≠ 0 := by
    intro w h0 hd
    rcases hlocal w with ⟨v, rfl⟩ | ⟨-, h1⟩
    swap
    · exact h1 h0
    refine hτd v.1 ?_
    have hv : τ v.1 = 0 := (hψ0 _).1 (by simpa [H, hgj] using h0)
    have hev : (fun z : O => H z) ∘ g =ᶠ[𝓝 v] fun z : V => τ z.1 := by
      rw [hHg]
      exact (hv.symm ▸ hψid : ψ =ᶠ[𝓝 (τ v.1)] id).comp_tendsto hτV.continuous.continuousAt
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : V => τ z.1) v = 0 := by
      rw [← hev.mfderiv_eq, mfderiv_comp v ((hsm _).mdifferentiableAt (by simp))
        ((hg v).mdifferentiableAt (by simp)), hd]
      rfl
    have hsub : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : V => τ z.1) v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : P => τ z) v.1 :=
      ((mfderiv_comp v ((hτs v.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) :
          MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : V → P) v)).trans
            (congrArg _ (Canon.mfderiv_subtypeVal_opens V v))).trans
        (ContinuousLinearMap.comp_id _)
    exact hsub ▸ h1
  -- the structure of the neighbourhood, which is everything, carried to the space
  let e : W ≃ₜ O := (Homeomorph.Set.univ W).symm.trans
    (Homeomorph.setCongr (univ_subset_iff.1 hO).symm)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W := e.chartedSpacePullback
  have : IsManifold (𝓡 3) ∞ W := e.isManifold_pullback (𝓡 3) ∞
  have hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm := contMDiffOn_univ.1
    (e.contMDiffOn_pullback (𝓡 3) (𝓡 3)
      (contMDiff_id.congr fun y => e.apply_symm_apply y).contMDiffOn)
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ e := fun x => by
    refine contMDiffAt_iff.2 ⟨e.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    refine mem_of_superset (extChartAt_target_mem_nhdsWithin x) fun z hz => ?_
    have hx : chartAt (EuclideanSpace ℝ (Fin 3)) x =
        e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (e x)) := rfl
    simp only [extChartAt, hx] at hz ⊢
    simp_all
  refine ⟨cs, H, inferInstance, hsm.comp he, fun x h0 hd => hreg (e x) h0 ?_,
    fun x => (hψ0 _).trans ((hsign x).2.trans (by rw [hCS])),
    fun x => (hψn _).trans (hsign x).1⟩
  have hH : (fun z : O => H z) = H ∘ e.symm := funext fun z => rfl
  rw [hH, mfderiv_comp (e x) ?_ ((hes _).mdifferentiableAt (by simp))]
  · rw [e.symm_apply_apply, hd]
    rfl
  · rw [e.symm_apply_apply]
    exact ((hsm.comp he) x).mdifferentiableAt (by simp)

end CyclicSurgery
