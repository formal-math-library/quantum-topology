import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small

/-!
# A disc chart which is smooth off its centre

A disc in a smooth surface, parametrised injectively and regularly off the centre, becomes a
smooth chart of the surface after the parameter is changed by a homeomorphism of the plane with
compact support which fixes the centre.

Route: in a chart about the image of the centre the parametrisation is made regular by
`Canon.exists_small_motion_regular`; a diffeomorphism with compact support then puts the centre
back.

## Main results

* `Canon.exists_chart_of_puncturedDisc`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A disc of a surface, smooth and regular off its centre, is a smooth chart after a change of
the parameter with compact support which fixes the centre. -/
theorem exists_chart_of_puncturedDisc {f : ℂ → S} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (ball 0 r)) (hi : InjOn f (ball 0 r))
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ f (ball 0 r \ {0}))
    (hd : ∀ z ∈ ball 0 r, z ≠ 0 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f z)) :
    ∃ (r₁ : ℝ) (h : ℂ ≃ₜ ℂ) (χ : OpenPartialHomeomorph S ℂ), 0 < r₁ ∧ r₁ < r ∧ h 0 = 0 ∧
      (∀ z, r₁ ≤ ‖z‖ → h z = z) ∧ χ.target = ball 0 r ∧ χ.source = f '' ball 0 r ∧
      (∀ z ∈ ball 0 r, χ.symm z = f (h z)) ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target := by
  classical
  have hloc : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ f z := by
    intro z hz h0
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, h0⟩) hsm ⟨hd z hz h0, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
      (f := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f z).toLinearMap)).1 (hd z hz h0)
  -- a chart about the image of the centre
  obtain ⟨e, he⟩ := exists_planeDiffeomorph (I := 𝓡 2) (x := f 0)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨r', hr', hre⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℂ) hr)
    ((hf.continuousAt (ball_mem_nhds 0 hr)).preimage_mem_nhds (e.open_source.mem_nhds he)))
  obtain ⟨r₀, hr₀, hr₀', hr₀r⟩ : ∃ r₀, 0 < r₀ ∧ r₀ ≤ r' ∧ r₀ < r :=
    ⟨min r' (r / 2), lt_min hr' (half_pos hr), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  set V := ball (0 : ℂ) r₀
  have hVs : V ⊆ ball 0 r ∩ f ⁻¹' e.source := (ball_subset_ball hr₀').trans hre
  set g := e ∘ f
  have hg : ContinuousOn g V :=
    e.contMDiffOn.continuousOn.comp (hf.mono fun z hz => (hVs hz).1) fun z hz => (hVs hz).2
  have hgi : InjOn g V := fun a ha b hb h =>
    hi (hVs ha).1 (hVs hb).1 (e.injOn (hVs ha).2 (hVs hb).2 h)
  have hgr : ∀ z ∈ V \ {0}, IsRegularAt g z := fun z hz => by
    have hgd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z :=
      (hloc z (hVs hz.1).1 hz.2).comp 𝓘(ℝ, ℂ) ℂ ⟨e, (hVs hz.1).2, fun _ _ => rfl⟩
    refine ⟨hgd.contMDiffAt.contDiffAt, ?_⟩
    have h := (hgd.mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [← mfderiv_eq_fderiv, ← hgd.mfderivToContinuousLinearEquiv_coe (by simp)]
  obtain ⟨τ, hτ, -, O', -, hO'V, hKC, hreg⟩ := exists_small_motion_regular (V := V)
    (O := V \ {0}) (K := V ∩ {z | r₀ / 2 ≤ ‖z‖}) (C := closedBall 0 (r₀ / 2)) isOpen_ball hg hgi
    (isOpen_ball.sdiff isClosed_singleton) sdiff_subset hgr
    (fun z hz => ⟨hz.2, (isClosed_le continuous_const continuous_norm).closure_subset
      (closure_mono inter_subset_right hz.1)⟩)
    (fun z hz => ⟨hz.1, fun h0 => by
      have hz' : r₀ / 2 ≤ ‖z‖ := hz.2
      rw [mem_singleton_iff.1 h0, norm_zero] at hz'
      linarith⟩)
    (isCompact_closedBall 0 (r₀ / 2)) (closedBall_subset_ball (half_lt_self hr₀)) one_pos
  have hVO : V ⊆ O' := fun z hz => hKC <| by
    rcases le_total (r₀ / 2) ‖z‖ with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr (mem_closedBall_zero_iff.2 h)
  obtain ⟨T, hT, hTV, hTe⟩ := hτ.exists_support
  have hτc : Continuous (τ 1) := hτ.continuous.comp (continuous_const.prodMk continuous_id)
  let t : ℂ ≃ₜ ℂ := (Equiv.ofBijective _ (hτ.bijective 1)).toHomeomorphOfContinuousOpen hτc
    fun U hU => isOpen_image_of_continuousOn_injOn hU hτc.continuousOn (hτ.bijective 1).1.injOn
  have ht : ∀ z, t z = τ 1 z := fun _ => rfl
  have htr : ∀ z ∈ ball (0 : ℂ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (f ∘ t) z := by
    intro z hz
    by_cases hzV : z ∈ V
    · have hgt : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g ∘ τ 1) z :=
        isLocalDiffeomorphAt_of_isRegularAt isOpen_ball
          (fun w hw => hreg w (hVO hw)) hzV
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (hgt.comp (𝓡 2) S
        ⟨e.symm, e.map_source (hVs (hτ.mapsTo 1 hzV)).2, fun _ _ => rfl⟩) ?_
      filter_upwards [isOpen_ball.mem_nhds hzV] with w hw
      exact (e.left_inv (hVs (hτ.mapsTo 1 hw)).2).symm
    · have hzT : z ∉ T := fun h => hzV (hTV h)
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (hloc z hz fun h0 => hzV (h0 ▸ mem_ball_self hr₀)) ?_
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hzT] with w hw
      exact congrArg f (hTe 1 w hw)
  -- a diffeomorphism which restores the centre
  have hp : t.symm 0 ∈ V := by
    by_contra hV
    have h0 : t.symm 0 = 0 :=
      (hτ.apply_of_notMem 1 hV).symm.trans (t.apply_symm_apply 0)
    exact hV (h0.symm ▸ mem_ball_self hr₀)
  obtain ⟨δ, hδ0, -, L, hL, hLV, hδL⟩ :=
    Manifold.exists_diffeomorph_apply_eq_compactlySupported (I := 𝓘(ℝ, ℂ))
      (W := ball (0 : ℂ) r₀) isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_ball_self hr₀) hp
  let h : ℂ ≃ₜ ℂ := δ.toHomeomorph.trans t
  have hout : ∀ z, r₀ ≤ ‖z‖ → h z = z := fun z hz => by
    have hzV : z ∉ V := fun h' => (mem_ball_zero_iff.1 h').not_ge hz
    show t (δ z) = z
    rw [hδL z fun h' => hzV (hLV h'), ht, hτ.apply_of_notMem 1 hzV]
  have hmaps : BijOn h (ball 0 r) (ball 0 r) := by
    have key : ∀ {q : ℂ ≃ₜ ℂ}, (∀ z, r₀ ≤ ‖z‖ → q z = z) → MapsTo q (ball 0 r) (ball 0 r) :=
      fun {q} hq z hz => by
        by_contra h'
        rw [mem_ball_zero_iff, not_lt] at h'
        have h2 := q.injective (hq (q z) (hr₀r.le.trans h'))
        rw [h2] at h'
        exact (mem_ball_zero_iff.1 hz).not_ge h'
    refine ⟨key hout, h.injective.injOn, fun z hz =>
      ⟨h.symm z, key (q := h.symm) (fun w hw => ?_) hz, h.apply_symm_apply z⟩⟩
    exact h.injective ((h.apply_symm_apply w).trans (hout w hw).symm)
  set φ := f ∘ h
  have hφd : ∀ z ∈ ball (0 : ℂ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z := fun z hz => by
    refine (δ.isLocalDiffeomorph z).comp (𝓡 2) S (htr (δ z) ?_)
    by_cases hzL : z ∈ L
    · have hδz : δ z ∈ V := by
        by_contra h'
        exact h' ((δ.injective (hδL (δ z) fun h'' => h' (hLV h''))).symm ▸ hLV hzL)
      exact ball_subset_ball hr₀r.le hδz
    · rwa [hδL z hzL]
  have hφs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ (ball 0 r) := fun z hz =>
    (hφd z hz).contMDiffAt.contMDiffWithinAt
  have hφi : InjOn φ (ball 0 r) := hi.comp h.injective.injOn hmaps.mapsTo
  have hopen : IsOpenMap ((ball (0 : ℂ) r).domRestrict φ) := IsOpenMap.of_nhds_le fun x => by
    obtain ⟨Φ, hx, heq⟩ := hφd x x.2
    have hn : map φ (𝓝 (x : ℂ)) = 𝓝 (φ x) := by
      rw [map_congr (eventually_of_mem (Φ.open_source.mem_nhds hx) heq), heq hx]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx
    show 𝓝 (φ x) ≤ map (fun y : ball (0 : ℂ) r => φ y) (𝓝 x)
    refine hn.ge.trans_eq ?_
    rw [show (fun y : ball (0 : ℂ) r => φ y) = φ ∘ Subtype.val from rfl,
      ← map_map (m := Subtype.val) (m' := φ), map_nhds_subtype_coe_eq_nhds x.2
        (isOpen_ball.mem_nhds x.2)]
  let ψ : OpenPartialHomeomorph ℂ S :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hφi.toPartialEquiv φ (ball 0 r))
      hφs.continuousOn hopen isOpen_ball
  refine ⟨r₀, h, ψ.symm, hr₀, hr₀r, ?_, hout, rfl, ?_, fun z _ => rfl, ?_, hφs⟩
  · show t (δ 0) = 0
    rw [hδ0, t.apply_symm_apply]
  · show φ '' ball 0 r = f '' ball 0 r
    rw [image_comp, hmaps.image_eq]
  · exact contMDiffOn_of_rightInvOn isOpen_ball ψ.open_target hφs ψ.continuousOn_symm
      (fun y hy => ψ.map_target hy) (fun y hy => ψ.right_inv hy) fun y hy =>
        ((hφd _ (ψ.map_target hy)).mfderivToContinuousLinearEquiv (by simp)).bijective

end Canon

end
