/-
Discs which are smooth at every point are the middle discs of meridian charts.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NeatDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc

/-!
# Meridian charts of neat discs

A disc that is smooth at each of its points and transverse to the Heegaard surface along its rim
lies in a regular level of one function on the manifold. So it is the middle disc of a meridian
chart.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isMeridianChart_of_isNeatAt`
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT Canon.Chartwise
open IsPresentedFraming (IsNeatAt)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {d : closedBall (0 : ℂ) 1 → M}

/-- **A neat disc is the middle disc of a meridian chart.** -/
theorem exists_isMeridianChart_of_isNeatAt {o : Manifold.Orientation (𝓡 3) M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hd : IsEmbedding d)
    (hd0 : ∀ z, 0 ≤ h (d z)) (hrim : ∀ z, h (d z) ≤ 0 ↔ ‖(z : ℂ)‖ = 1)
    (hneat : ∀ z, IsNeatAt (𝓡 3) {p | 0 ≤ h p} {p | h p ≤ 0} (range d) (d z)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) M, IsMeridianChart h e ∧
      (fun z => e (z, 0)) '' closedBall 0 1 = range d := by
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hpos : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 ↔ 0 < h (d w) := fun w => by
    rw [← not_le, ← not_le, not_iff_not, hrim]
    exact ⟨fun h1 => le_antisymm (hle w) h1, fun h1 => h1.ge⟩
  obtain ⟨G, hG, hGd⟩ := exists_global_equation hF hh hreg hd hd0 (fun w => (hpos w).1) hneat
  obtain ⟨r, hr, hrz⟩ := exists_discRetraction
  have hne : ∀ {k : M → ℝ} {p}, gradVec F k p ≠ 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0 :=
    fun h1 h2 => h1 (by ext i; rw [gradVec_apply, frameGradient, h2]; rfl)
  have hgrad : ∀ z, gradVec F G (d z) ≠ 0 := fun z h0 => by
    obtain ⟨V, hV, -⟩ := (hGd z).2
    exact hV (by rw [h0, inner_zero_right])
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨σ, e, hσ, he, -, heG, hed⟩ := exists_meridianChart_of_levelDisc (g := fun w => d (r w))
    (isOpen_ne_fun (continuous_gradVec hF hG) continuous_const) hG (fun x hx _ => hne hx) hh
    ⟨(hd.continuous.comp hr).continuousOn, fun z hz w hw h1 => by
      have h2 := hd.injective h1
      rw [hrz ⟨z, hz⟩, hrz ⟨w, hw⟩] at h2
      exact congrArg Subtype.val h2⟩ (fun z _ => ⟨hgrad _, (hGd _).1⟩)
    (fun z hz => by
      have h1 : ‖((⟨z, sphere_subset_closedBall hz⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.1 hz
      rw [hrz ⟨z, sphere_subset_closedBall hz⟩]
      exact le_antisymm ((hrim _).2 h1) (hd0 _))
    fun z _ h0 => by
      obtain ⟨V, hV, hVh⟩ := (hGd (r z)).2
      obtain ⟨i, hi⟩ : ∃ i, gradVec F h (d (r z)) i ≠ 0 := by
        by_contra! h1
        refine hreg _ h0 (ContinuousLinearMap.ext fun w => ?_)
        rw [mfderiv_eq_inner_gradVec F, show gradVec F h (d (r z)) = 0 from PiLp.ext h1,
          inner_zero_right]
        rfl
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (d (r z))
      let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (d (r z))
      have hA := (hG.mdifferentiableAt (x := d (r z)) (by simp)).hasMFDerivAt
      have hB := (hh.mdifferentiableAt (x := d (r z)) (by simp)).hasMFDerivAt
      have hAB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, h y)) (d (r z)) (A.prod B) :=
        ⟨hA.1.prodMk hB.1, hA.2.prodMk hB.2⟩
      have hAV : ∀ U : VecThree, A (F (d (r z)) U) = inner ℝ U (gradVec F G (d (r z))) := fun U =>
        (mfderiv_eq_inner_gradVec F G _ (F (d (r z)) U)).trans
          (by rw [LinearEquiv.symm_apply_apply])
      have hBV : ∀ U : VecThree, B (F (d (r z)) U) = inner ℝ U (gradVec F h (d (r z))) := fun U =>
        (mfderiv_eq_inner_gradVec F h _ (F (d (r z)) U)).trans
          (by rw [LinearEquiv.symm_apply_apply])
      rw [hAB.mfderiv]
      rintro ⟨a, b⟩
      set β := b / gradVec F h (d (r z)) i
      set W : VecThree := β • EuclideanSpace.single i 1
      refine ⟨F (d (r z)) (((a - inner ℝ W (gradVec F G (d (r z)))) /
        inner ℝ V (gradVec F G (d (r z)))) • V + W), Prod.ext ?_ ?_⟩
      · refine (hAV _).trans ?_
        rw [inner_add_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ hV, sub_add_cancel]
      · refine (hBV _).trans ?_
        rw [inner_add_left, inner_smul_left, hVh h0, mul_zero, zero_add, inner_smul_left,
          conj_trivial, EuclideanSpace.inner_single_left, map_one, one_mul, div_mul_cancel₀ _ hi]
  have h0e : ((0 : ℂ), (0 : ℝ)) ∈ e.source := he.disc_subset ⟨by simp, rfl⟩
  have hed' : ∀ z ∈ closedBall (0 : ℂ) 1, e (z, 0) ∈ range d := fun z hz => by
    obtain ⟨w, -, hw⟩ := hed z hz
    exact ⟨r w, hw⟩
  obtain rfl : σ = 1 := hσ.resolve_right fun h1 => by
    have h2 := (he.pos_iff _ h0e).2 (by simp)
    obtain ⟨w, hw⟩ := hed' 0 (by simp)
    rw [h1, ← hw] at h2
    linarith [hd0 w]
  simp only [one_mul] at he
  refine ⟨e, he, subset_antisymm (image_subset_iff.2 hed') ?_⟩
  -- the part of the disc in the middle plane of the chart is open and closed
  set K := (fun z => e (z, 0)) '' closedBall (0 : ℂ) 1
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz =>
    he.disc_subset (mk_mem_prod hz rfl)
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (e.continuousOn.comp (by fun_prop) hsrc)).isClosed
  have hdr : Continuous fun w => d (r w) := hd.continuous.comp hr
  have hrw : ∀ w : ℂ, ‖w‖ < 1 → 0 < h (d (r w)) := fun w hw => (hpos _).1 (by
    rw [hrz ⟨w, mem_closedBall_zero_iff.2 hw.le⟩]
    exact hw)
  have hu : IsOpen {w : ℂ | ‖w‖ < 1 ∧ d (r w) ∈ K} := by
    refine isOpen_iff_mem_nhds.2 fun w ⟨hw, z, hz, hzw⟩ => ?_
    have h1 : d (r w) ∈ e.target := hzw ▸ e.map_source (hsrc z hz)
    filter_upwards [hdr.continuousAt.eventually (e.open_target.mem_nhds h1),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with w' h2 h3
    have h4 : (e.symm (d (r w'))).2 = 0 :=
      (heG _ (e.map_target h2)).1 (by rw [e.right_inv h2]; exact (hGd _).1)
    have h5 : ‖(e.symm (d (r w'))).1‖ < 1 :=
      (he.pos_iff _ (e.map_target h2)).1 (by rw [e.right_inv h2]; exact hrw w' h3)
    have h6 : ((e.symm (d (r w'))).1, (0 : ℝ)) = e.symm (d (r w')) := Prod.ext rfl h4.symm
    exact ⟨h3, _, mem_closedBall_zero_iff.2 h5.le, (congrArg e h6).trans (e.right_inv h2)⟩
  have hball : ball (0 : ℂ) 1 ⊆ {w : ℂ | ‖w‖ < 1 ∧ d (r w) ∈ K} := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union hu
      (hK.isOpen_compl.preimage hdr) (disjoint_left.2 fun w h1 h2 => h2 h1.2)
      (fun w hw => ?_) ?_
    · by_cases h1 : d (r w) ∈ K
      exacts [.inl ⟨mem_ball_zero_iff.1 hw, h1⟩, .inr h1]
    · obtain ⟨w, hw⟩ := hed' 0 (by simp)
      have h1 : ‖(w : ℂ)‖ < 1 := (hpos w).2 (hw ▸ (he.pos_iff _ h0e).2 (by simp))
      exact ⟨w, mem_ball_zero_iff.2 h1, h1, 0, by simp, by rw [hrz]; exact hw.symm⟩
  have hclosed : closedBall (0 : ℂ) 1 ⊆ {w | d (r w) ∈ K} := by
    rw [← closure_ball _ one_ne_zero]
    exact closure_minimal (fun w hw => (hball hw).2) (hK.preimage hdr)
  rintro _ ⟨w, rfl⟩
  have h1 := hclosed w.2
  rwa [mem_ofPred_eq, hrz] at h1

end FurtherProofs.KuperbergFramed
