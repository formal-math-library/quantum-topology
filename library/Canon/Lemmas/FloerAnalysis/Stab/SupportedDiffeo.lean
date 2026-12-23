/-
Diffeomorphisms of a surface that are supported in one chart.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Diffeomorphisms supported in a chart

A diffeomorphism of the plane which is the identity off a compact subset of the image of a chart
of a surface acts on the surface, as the identity off the chart.  When the plane map preserves
orientation and the Jacobian of the chart has one sign, as it has when the image of the chart is
connected, so does the map of the surface, whether or not the chart does.

## Main results

* `FloerAnalysis.det_mfderiv_symm_mul_pos`: the Jacobian of a chart has one sign on a connected
  image.
* `FloerAnalysis.exists_supportedDiffeo_of_det_mul_pos`, `FloerAnalysis.exists_supportedDiffeo`:
  the diffeomorphism of the surface.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The Jacobian of the inverse of a smooth chart of a Riemann surface has one sign on a connected
image. -/
theorem det_mfderiv_symm_mul_pos {e : OpenPartialHomeomorph S ℂ}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) (hconn : IsPreconnected e.target)
    {z w : ℂ} (hz : z ∈ e.target) (hw : w ∈ e.target) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w : ℂ →L[ℝ] ℂ).det := by
  set J : ℂ → ℝ := fun v => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm v : ℂ →L[ℝ] ℂ).det with hJ
  have hd : ∀ v ∈ e.target, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm v := fun v hv =>
    (he'.contMDiffAt (e.open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hne : ∀ v ∈ e.target, J v ≠ 0 := by
    intro v hv h0
    have hev : (e ∘ e.symm) =ᶠ[𝓝 v] id := by
      filter_upwards [e.open_target.mem_nhds hv] with u hu using e.right_inv hu
    have hc := mfderiv_comp v ((he.contMDiffAt (e.open_source.mem_nhds (e.map_target hv))
      ).mdifferentiableAt (by simp)) (hd v hv)
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    have hc' : ContinuousLinearMap.id ℝ ℂ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm v) : ℂ →L[ℝ] ℂ).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm v : ℂ →L[ℝ] ℂ) := hc
    have h1 : (1 : ℝ) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm v) : ℂ →L[ℝ] ℂ).det * J v :=
      (LinearMap.det_id (M := ℂ)).symm.trans
        ((congrArg (fun M : ℂ →L[ℝ] ℂ => M.det) hc').trans (LinearMap.det_comp _ _))
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1
  have hloc : ∀ v ∈ e.target, ∀ᶠ u in 𝓝 v, (0 < J v → 0 < J u) ∧ (J v < 0 → J u < 0) := by
    intro v hv
    set φ := chartAt ℂ (e.symm v) with hφ
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' φ.source) :=
      e.isOpen_inter_preimage_symm φ.open_source
    have hmem : v ∈ e.target ∩ e.symm ⁻¹' φ.source := ⟨hv, mem_chart_source ℂ _⟩
    have hg : ContDiffOn ℝ ∞ (φ ∘ e.symm) (e.target ∩ e.symm ⁻¹' φ.source) := by
      refine ContMDiffOn.contDiffOn ?_
      exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).comp (he'.mono inter_subset_left) inter_subset_right
    have hcont : ContinuousOn (fun u => (fderiv ℝ (φ ∘ e.symm) u).det)
        (e.target ∩ e.symm ⁻¹' φ.source) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hg.continuousOn_fderiv_of_isOpen hU (by simp))
    have hfac : ∀ u ∈ e.target ∩ e.symm ⁻¹' φ.source, ∃ c, 0 < c ∧
        (fderiv ℝ (φ ∘ e.symm) u).det = c * J u := by
      intro u hu
      have hm : φ ∈ atlas ℂ S := chart_mem_atlas ℂ _
      refine ⟨_, det_mfderiv_chartAt_pos (y := e.symm v) hu.2, ?_⟩
      have hc := mfderiv_comp u ((mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, ℂ)) hm).mdifferentiableAt
        hu.2) (hd u hu.1)
      rw [mfderiv_eq_fderiv] at hc
      exact (congrArg (fun M : ℂ →L[ℝ] ℂ => M.det) hc).trans (LinearMap.det_comp _ _)
    obtain ⟨c, hc0, hcv⟩ := hfac v hmem
    have hat := hcont.continuousAt (hU.mem_nhds hmem)
    rcases (hne v hv).lt_or_gt with hlt | hgt
    · filter_upwards [hU.mem_nhds hmem, hat.eventually (eventually_lt_nhds
        (hcv ▸ mul_neg_of_pos_of_neg hc0 hlt))] with u hu hu'
      obtain ⟨c', hc', hcu⟩ := hfac u hu
      rw [hcu] at hu'
      exact ⟨fun h => absurd h hlt.asymm,
        fun _ => neg_of_mul_neg_right hu' hc'.le⟩
    · filter_upwards [hU.mem_nhds hmem, hat.eventually (eventually_gt_nhds
        (hcv ▸ mul_pos hc0 hgt))] with u hu hu'
      obtain ⟨c', hc', hcu⟩ := hfac u hu
      rw [hcu] at hu'
      exact ⟨fun _ => pos_of_mul_pos_right hu' hc'.le, fun h => absurd h hgt.asymm⟩
  have hopen : ∀ p : ℝ → Prop, (∀ v ∈ e.target, p (J v) → ∀ᶠ u in 𝓝 v, p (J u)) →
      IsOpen {v | v ∈ e.target ∧ p (J v)} := fun p hp => isOpen_iff_mem_nhds.2 fun v hv =>
    Filter.inter_mem (e.open_target.mem_nhds hv.1) (hp v hv.1 hv.2)
  have hpos := hopen (0 < ·) fun v hv h => (hloc v hv).mono fun u hu => hu.1 h
  have hneg := hopen (· < 0) fun v hv h => (hloc v hv).mono fun u hu => hu.2 h
  have hsub : e.target ⊆ {v | v ∈ e.target ∧ 0 < J v} ∪ {v | v ∈ e.target ∧ J v < 0} := fun v hv =>
    (hne v hv).lt_or_gt.symm.imp (⟨hv, ·⟩) (⟨hv, ·⟩)
  have hdisj : Disjoint {v | v ∈ e.target ∧ 0 < J v} {v | v ∈ e.target ∧ J v < 0} :=
    Set.disjoint_left.2 fun v h h' => h.2.asymm h'.2
  rcases hconn.subset_or_subset hpos hneg hdisj hsub with h | h
  · exact mul_pos (h hz).2 (h hw).2
  · exact mul_pos_of_neg_of_neg (h hz).2 (h hw).2

/-- **A diffeomorphism supported in a chart.**  An orientation preserving diffeomorphism `F` of
the plane, the identity off a compact set `K` in the image of a smooth chart `e` of a Riemann
surface whose Jacobian has one sign, gives an orientation preserving diffeomorphism of the surface
which reads as `F` in the chart and is the identity off the image of `K`. -/
theorem exists_supportedDiffeo_of_det_mul_pos {e : OpenPartialHomeomorph S ℂ}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hdet : ∀ z ∈ e.target, ∀ w ∈ e.target,
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w : ℂ →L[ℝ] ℂ).det)
    {F : ℂ ≃ₜ ℂ} (hF : PlaneDiffeo.IsOrientedDiffeo F) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.target) (hid : ∀ z ∉ K, F z = z) :
    ∃ Θ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsOrientationPreservingOn Θ univ ∧
      (∀ z ∈ e.target, Θ (e.symm z) = e.symm (F z)) ∧ ∀ x, x ∉ e.symm '' K → Θ x = x := by
  classical
  have hid' : ∀ z ∉ K, F.symm z = z := fun z hz => by
    conv_lhs => rw [← hid z hz]
    exact F.symm_apply_apply z
  have hcl : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have hmaps : ∀ G : ℂ ≃ₜ ℂ, (∀ z ∉ K, G z = z) → ∀ z ∈ e.target, G z ∈ e.target := by
    intro G hG z hz
    by_contra h
    exact h (by rw [G.injective (hG _ fun hm => h (hKt hm))]; exact hz)
  let Ψ : (ℂ ≃ₜ ℂ) → S → S := fun G x => if x ∈ e.source then e.symm (G (e x)) else x
  have hout : ∀ G : ℂ ≃ₜ ℂ, (∀ z ∉ K, G z = z) → ∀ x, x ∉ e.symm '' K → Ψ G x = x := by
    intro G hG x hx
    by_cases h : x ∈ e.source
    · have : e x ∉ K := fun hm => hx ⟨e x, hm, e.left_inv h⟩
      simp only [Ψ, if_pos h, hG _ this, e.left_inv h]
    · simp only [Ψ, if_neg h]
  have hin : ∀ G : ℂ ≃ₜ ℂ, ∀ z ∈ e.target, Ψ G (e.symm z) = e.symm (G z) := fun G z hz => by
    simp only [Ψ, if_pos (e.map_target hz), e.right_inv hz]
  have hsmooth : ∀ G : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ G → (∀ z ∉ K, G z = z) →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Ψ G) := by
    intro G hGs hG x
    by_cases h : x ∈ e.source
    · refine ((he'.contMDiffAt (e.open_target.mem_nhds (hmaps G hG _ (e.map_source h)))).comp x
        (hGs.contMDiff.contMDiffAt.comp x (he.contMDiffAt (e.open_source.mem_nhds h))))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds h] with y hy
      simp only [Ψ, if_pos hy, Function.comp_apply]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨z, hz, e'⟩ => h (e' ▸ e.map_target (hKt hz))]
        with y hy using hout G hG y hy
  have hinv : ∀ G G' : ℂ ≃ₜ ℂ, (∀ z ∉ K, G z = z) → (∀ z, G' (G z) = z) →
      ∀ x, Ψ G' (Ψ G x) = x := by
    intro G G' hG hGG x
    by_cases h : x ∈ e.source
    · rw [← e.left_inv h, hin G _ (e.map_source h), hin G' _ (hmaps G hG _ (e.map_source h)), hGG]
    · simp only [Ψ, if_neg h]
  let Θ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
    { toFun := Ψ F
      invFun := Ψ F.symm
      left_inv := hinv F F.symm hid F.symm_apply_apply
      right_inv := hinv F.symm F hid' F.apply_symm_apply
      contMDiff_toFun := hsmooth F hF.contDiff hid
      contMDiff_invFun := hsmooth F.symm hF.contDiff_symm hid' }
  refine ⟨Θ, fun x _ => ?_, hin F, hout F hid⟩
  by_cases hx : x ∈ e.symm '' K
  · obtain ⟨z, hzK, rfl⟩ := hx
    have hz := hKt hzK
    have hFz := hmaps F hid z hz
    have hev : (Θ ∘ e.symm) =ᶠ[𝓝 z] e.symm ∘ F := by
      filter_upwards [e.open_target.mem_nhds hz] with u hu using hin F u hu
    have hdz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z :=
      (he'.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have hdF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (F z) :=
      (he'.contMDiffAt (e.open_target.mem_nhds hFz)).mdifferentiableAt (by simp)
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_comp z (Θ.contMDiff.mdifferentiableAt (by simp)) hdz,
      mfderiv_comp z hdF (hF.contDiff.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      at h1
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Θ (e.symm z)
    set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z
    set C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (F z)
    have h2 : A.det * B.det = C.det * (fderiv ℝ F z).det :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg (fun M : ℂ →L[ℝ] ℂ => M.det) h1).trans (LinearMap.det_comp _ _))
    have h3 : 0 < B.det * C.det := hdet z hz _ hFz
    have h4 : 0 < A.det * (B.det * B.det) := by
      rw [← mul_assoc, h2, mul_right_comm, mul_comm C.det]
      exact mul_pos h3 (hF.det_pos z)
    exact (pos_iff_pos_of_mul_pos h4).2
      (mul_self_pos.2 fun h => by rw [h, zero_mul] at h3; exact lt_irrefl _ h3)
  · have hev : (Θ : S → S) =ᶠ[𝓝 x] id := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy using hout F hid y hy
    rw [hev.mfderiv_eq, mfderiv_id]
    exact lt_of_lt_of_eq one_pos (LinearMap.det_id (M := ℂ)).symm

/-- **A diffeomorphism supported in a chart with connected image.**  The Jacobian of such a chart
has one sign. -/
theorem exists_supportedDiffeo {e : OpenPartialHomeomorph S ℂ}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) (hconn : IsPreconnected e.target)
    {F : ℂ ≃ₜ ℂ} (hF : PlaneDiffeo.IsOrientedDiffeo F) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.target) (hid : ∀ z ∉ K, F z = z) :
    ∃ Θ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsOrientationPreservingOn Θ univ ∧
      (∀ z ∈ e.target, Θ (e.symm z) = e.symm (F z)) ∧ ∀ x, x ∉ e.symm '' K → Θ x = x :=
  exists_supportedDiffeo_of_det_mul_pos he he'
    (fun _ hz _ hw => det_mfderiv_symm_mul_pos he he' hconn hz hw) hF hK hKt hid

end FloerAnalysis

end
