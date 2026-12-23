/-
Triangle frames carried by diffeomorphisms that preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FloerAnalysis.SURG.TriangleNear
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Triangle frames on a diffeomorphic surface

The frame of a surgery triangle is smooth and oriented data on a surface, so a diffeomorphism with
positive Jacobian to another Riemann surface carries it along, and with it the coarse picture and
its admissibility.  Thin families meet the lower circles only near the coarse picture; this is
the reason to re-choose the complex structure after the frame.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.transport`: the frame carried along.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.circleSet_coarseSystem_transport`: its coarse picture.
* `FloerAnalysis.Surgery.TriangleFrame.coarse_eq_zero_transport`: admissibility carried along.
* `FloerAnalysis.Surgery.TriangleFrame.exists_crossings_subset`: the crossings of thin families.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S] [RiemannSurface S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The chain rule along a diffeomorphism between surfaces. -/
theorem mfderiv_diffeomorph_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → S} {x : E} (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) G x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (e ∘ G) x v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (G x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) G x v) :=
  mfderiv_comp_apply x (e.mdifferentiable (by simp) _) hG v

/-- A linear map multiplies areas by its determinant. -/
theorem signedArea_clm_apply (A : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    signedArea (A u) (A v) = A.det * signedArea u v := by
  have e1 : ∀ u v : ℂ, signedArea u v = ((starRingEnd ℂ) u * v).im := fun u v => by
    simp [signedArea, Complex.mul_im]
    ring
  rw [e1, e1, MOV.im_conj_mul_apply]

namespace TriangleFrame

variable {t : ℕ} (F : TriangleFrame S t)
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The frame carried to `S'`. -/
def transport : TriangleFrame S' t where
  lower k := e ∘ F.lower k
  band i := e ∘ F.band i
  torus := e ∘ F.torus
  radius := F.radius
  base := e F.base
  radius_pos := F.radius_pos
  radius_lt := F.radius_lt
  lower_isSmoothEmbedding k := (F.lower_isSmoothEmbedding k).diffeomorph_comp e
  lower_disjoint i j hij := by
    simp only [range_comp]
    exact (disjoint_image_iff e.injective).2 (F.lower_disjoint hij)
  isBand i := isBand_diffeomorph_comp e (F.isBand i)
  band_pos i p hp := by
    rw [mfderiv_diffeomorph_comp e ((F.isBand i).contMDiff.mdifferentiableAt (by simp)),
      mfderiv_diffeomorph_comp e ((F.isBand i).contMDiff.mdifferentiableAt (by simp))]
    exact (mul_pos (hpos _) (F.band_pos i p hp)).trans_eq (signedArea_clm_apply _ _ _).symm
  band_disjoint i j p q hp hq h := F.band_disjoint i j p q hp hq (e.injective h)
  torus_periodic x m n := congrArg e (F.torus_periodic x m n)
  torus_isLocalDiffeomorphAt x hx :=
    (F.torus_isLocalDiffeomorphAt x hx).comp _ _ (e.isLocalDiffeomorph _)
  torus_injective x hx y hy h := F.torus_injective x hx y hy (e.injective h)
  torus_pos x hx := by
    rw [mfderiv_diffeomorph_comp e ((F.torus_isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)),
      mfderiv_diffeomorph_comp e ((F.torus_isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))]
    exact (mul_pos (hpos _) (F.torus_pos x hx)).trans_eq (signedArea_clm_apply _ _ _).symm
  band_ne_torus i p hp x hx h := F.band_ne_torus i p hp x hx (e.injective h)
  lower_transverse_core k θ i s h := by
    have h' : F.lower k (Circle.exp θ) = F.band i (s, 0) := e.injective h
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun φ => F.lower k (Circle.exp φ)) θ :=
      (((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).mdifferentiableAt
        (by simp))
    rw [show curveVelocity (fun φ => (e ∘ F.lower k) (Circle.exp φ)) θ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.lower k (Circle.exp θ))
          (curveVelocity (fun φ => F.lower k (Circle.exp φ)) θ) from
        mfderiv_diffeomorph_comp e hc _,
      mfderiv_diffeomorph_comp e ((F.isBand i).contMDiff.mdifferentiableAt (by simp)), ← h']
    exact (signedArea_clm_apply _ _ _).trans_ne
      (mul_ne_zero (hpos _).ne' (F.lower_transverse_core k θ i s h'))
  lower_transverse_meridian k θ v h := by
    have h' : F.lower k (Circle.exp θ) = F.torus (0, v) := e.injective h
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun φ => F.lower k (Circle.exp φ)) θ :=
      (((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).mdifferentiableAt
        (by simp))
    rw [show curveVelocity (fun φ => (e ∘ F.lower k) (Circle.exp φ)) θ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.lower k (Circle.exp θ))
          (curveVelocity (fun φ => F.lower k (Circle.exp φ)) θ) from
        mfderiv_diffeomorph_comp e hc _,
      mfderiv_diffeomorph_comp e ((F.torus_isLocalDiffeomorphAt _
        (mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩))).mdifferentiableAt (by simp)),
      ← h']
    exact (signedArea_clm_apply _ _ _).trans_ne
      (mul_ne_zero (hpos _).ne' (F.lower_transverse_meridian k θ v h'))
  lower_transverse_longitude k θ u h := by
    have h' : F.lower k (Circle.exp θ) = F.torus (u, 0) := e.injective h
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun φ => F.lower k (Circle.exp φ)) θ :=
      (((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).mdifferentiableAt
        (by simp))
    rw [show curveVelocity (fun φ => (e ∘ F.lower k) (Circle.exp φ)) θ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F.lower k (Circle.exp θ))
          (curveVelocity (fun φ => F.lower k (Circle.exp φ)) θ) from
        mfderiv_diffeomorph_comp e hc _,
      mfderiv_diffeomorph_comp e ((F.torus_isLocalDiffeomorphAt _
        (mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩))).mdifferentiableAt (by simp)),
      ← h']
    exact (signedArea_clm_apply _ _ _).trans_ne
      (mul_ne_zero (hpos _).ne' (F.lower_transverse_longitude k θ u h'))
  lower_avoids x h₁ h₂ h := by
    rw [HS.circleSet_diffeomorph_comp] at h
    exact F.lower_avoids x h₁ h₂ (e.injective.mem_set_image.1 h)
  lower_avoids_phases i s hs h := by
    rw [HS.circleSet_diffeomorph_comp] at h
    exact F.lower_avoids_phases i s hs (e.injective.mem_set_image.1 h)
  lower_isPreconnected := by
    rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := ⇑e) e.bijective]
    exact F.lower_isPreconnected.image _ e.continuous.continuousOn
  base_notMem h := by
    rw [HS.circleSet_diffeomorph_comp] at h
    exact F.base_notMem (e.injective.mem_set_image.1 h)
  base_outside h := by
    simp only [image_comp, ← image_iUnion, ← image_union] at h
    exact F.base_outside (e.injective.mem_set_image.1 h)
  outside_isPreconnected := by
    simp only [image_comp, ← image_iUnion, ← image_union, ← image_compl_eq (f := ⇑e) e.bijective]
    exact F.outside_isPreconnected.image _ e.continuous.continuousOn

/-- The lower circles of the frame carried along. -/
theorem circleSet_lower_transport :
    circleSet (F.transport e hpos).lower = e '' circleSet F.lower :=
  HS.circleSet_diffeomorph_comp e _

/-- The coarse picture of the frame carried along. -/
theorem circleSet_coarseSystem_transport :
    circleSet (F.transport e hpos).coarseSystem = e '' circleSet F.coarseSystem := by
  simp only [circleSet_coarseSystem, circleSet_meridianSystem, circleSet_coreLongitude,
    image_union, image_iUnion, ← range_comp]
  rfl

/-- **Coarse admissibility is carried along.** -/
theorem coarse_eq_zero_transport
    (h : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    {φ : S' → ℤ} (hφ : IsPeriodicDomain univ (circleSet (F.transport e hpos).lower)
      (circleSet (F.transport e hpos).coarseSystem) {(F.transport e hpos).base} φ)
    (hφ0 : ∀ v ∈ univ \ (circleSet (F.transport e hpos).lower ∪
      circleSet (F.transport e hpos).coarseSystem), 0 ≤ φ v) :
    ∀ v ∈ univ \ (circleSet (F.transport e hpos).lower ∪
      circleSet (F.transport e hpos).coarseSystem), φ v = 0 := by
  rw [circleSet_lower_transport, circleSet_coarseSystem_transport] at hφ hφ0 ⊢
  have hb : ({(F.transport e hpos).base} : Set S') = e '' {F.base} := by
    rw [image_singleton]; rfl
  rw [hb, ← image_univ_of_surjective (f := ⇑e) e.surjective] at hφ
  intro v hv
  obtain ⟨w, rfl⟩ := e.surjective v
  have hw : ∀ w, e w ∈ univ \ (e '' circleSet F.lower ∪ e '' circleSet F.coarseSystem) ↔
      w ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) := fun w => by
    rw [← image_union]
    simp only [mem_sdiff, mem_univ, true_and, Injective.mem_set_image (f := ⇑e) e.injective]
  exact h (φ ∘ e) (hφ.comp e.toHomeomorph.isEmbedding) (fun x hx => hφ0 _ ((hw x).2 hx)) w
    ((hw w).1 hv)

/-- **Thin families cross the lower circles near the coarse picture.** -/
theorem exists_crossings_subset [CompactSpace S] {W : Set S} (hW : IsOpen W)
    (hFW : circleSet F.lower ∩ circleSet F.coarseSystem ⊆ W) :
    ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      circleSet F.lower ∩ (circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
        circleSet (F.longitudeSystem ε)) ⊆ W := by
  have : T2Space S := inferInstance
  set C := circleSet F.lower \ W with hC
  have hCc : IsCompact C :=
    (isCompact_iUnion fun k => isCompact_range
      (F.lower_isSmoothEmbedding k).contMDiff.continuous).diff hW
  obtain ⟨δ, hδ, -, -, hdisj⟩ := F.exists_disjoint_thin hCc
    (disjoint_left.2 fun x hx hx' => hx.2 (hFW ⟨hx.1, hx'⟩))
  refine ⟨δ / 2, half_pos hδ, fun ε hε hε' hlt x hx => by_contra fun hxW => ?_⟩
  have hmono : (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ := by
    refine union_subset_union (iUnion_mono fun i => image_mono fun p hp => ?_) (image_mono ?_)
    · exact (show |p.2| ≤ 2 * ε from hp).trans (by linarith)
    · exact fun p hp => mem_cross.2 ((mem_cross.1 hp).imp
        (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩)
  rcases hx.2 with (h | h) | h
  · exact hxW (hFW ⟨hx.1, by rw [circleSet_coarseSystem]; exact Or.inl h⟩)
  · exact disjoint_left.1 hdisj ⟨hx.1, hxW⟩ (hmono (F.middleSystem_subset hε hε' h))
  · exact disjoint_left.1 hdisj ⟨hx.1, hxW⟩ (hmono (F.longitudeSystem_subset hε h))

end TriangleFrame

end FloerAnalysis.Surgery

end
