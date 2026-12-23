/-
Discs bounded by curves off a chain, and what is outside them.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ArcSides
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainChart
import Canon.Bridge.Proofs.Surface.DehnLickorish.SphereTree
import Canon.Lemmas.Manifold.MovePoints
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides

/-!
# Discs and their outsides

A curve in an open plane of a surface bounds a disc in that plane.  Outside an embedded closed
disc a connected surface is connected, also less finitely many points.  An arc going out to
infinity does not separate a plane.

## Main results

* `BordismPresentation.Separating.exists_planeChart_subset`: the disc in the plane;
* `BordismPresentation.Separating.isPreconnected_compl_closedBall`: its outside;
* `BordismPresentation.Separating.isPreconnected_compl_ray`: the arc in the plane.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff

namespace BordismPresentation.Separating

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier]

/-- A curve in an open plane of a surface bounds a disc of a plane chart inside that plane. -/
theorem exists_planeChart_subset (γ : SimpleClosedCurve (𝓡 2) T.carrier) {W : Set T.carrier}
    (hW : IsOpen W) (Θ : ℂ ≃ₜ W) (hγ : γ.range ⊆ W) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → T.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧
      Injective f ∧ f '' sphere 0 1 = γ.range ∧ f '' closedBall 0 1 ⊆ W := by
  obtain ⟨c, hc, hci, hcr⟩ := γ.exists_circleMap
  have hcW : ∀ z, c z ∈ W := fun z => hγ (hcr ▸ mem_range_self z)
  have hj : Topology.IsOpenEmbedding fun z => (Θ z : T.carrier) :=
    hW.isOpenEmbedding_subtypeVal.comp Θ.isOpenEmbedding
  have hback : ∀ z, (Θ (Θ.symm ⟨c z, hcW z⟩) : T.carrier) = c z := fun z =>
    congrArg Subtype.val (Θ.apply_symm_apply _)
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc (γ := fun z => Θ.symm ⟨c z, hcW z⟩)
    (Θ.symm.continuous.comp (hc.subtype_mk hcW))
    fun a b h => hci (congrArg Subtype.val (Θ.symm.injective h))
  have hD : IsDiscMap fun z => (Θ (F z) : T.carrier) :=
    ⟨hj.continuous.comp_continuousOn hFc, hj.injective.comp_injOn hFi⟩
  have hDS : (fun z => (Θ (F z) : T.carrier)) '' sphere 0 1 = γ.range := by
    rw [← image_image (fun z => (Θ z : T.carrier)) F, hFS, ← range_comp, ← hcr]
    exact congrArg Set.range (funext hback)
  obtain ⟨g, hg, hgs, hgd, hgB, hgS⟩ := γ.exists_planeChart_of_isDiscMap hD hDS
  set L := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨g ∘ L, fun v => (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp
      (K := 𝓡 2) (P := T.carrier) ((isLocalDiffeomorph_of_bijective_mfderiv hgs fun z =>
        bijective_mfderiv_of_injective (hgd z)) _), hg.injective.comp L.injective, ?_, ?_⟩
  · rw [image_comp, L.image_sphere, map_zero, hgS]
  · rw [image_comp, L.image_closedBall, map_zero, hgB]
    rintro _ ⟨z, -, rfl⟩
    exact (Θ (F z)).2

omit [ConnectedSpace T.carrier] in
/-- A connected open part of a surface less finitely many points is connected. -/
theorem isPreconnected_open_diff_finite {W : Set T.carrier} (hW : IsOpen W) (hc : IsPreconnected W)
    {F : Set T.carrier} (hF : F.Finite) : IsPreconnected (W \ F) :=
  Manifold.isPreconnected_diff_finite (I := 𝓡 2)
    (Module.finrank_eq_rank' ℝ (EuclideanSpace ℝ (Fin 2)) ▸ by simp) hW hc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hF

variable {f : EuclideanSpace ℝ (Fin 2) → T.carrier} (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f)
  (hfi : Injective f) {A : SimpleClosedCurve (𝓡 2) T.carrier} (hfS : f '' sphere 0 1 = A.range)
include hf hfi hfS

/-- Outside the disc bounded by a curve a connected surface is connected. -/
theorem isPreconnected_compl_closedBall : IsPreconnected (f '' closedBall 0 1)ᶜ := by
  obtain ⟨e, he, hec, -⟩ := A.exists_band T.orientation Skein.Torus.planeOrientation
  obtain ⟨b, hb⟩ := exists_side_of_rim hf hfi he (by rw [hfS]; exact congrArg range (funext hec))
  -- the outer half of the band
  set P := e '' {q : ℝ × ℝ | 0 < coreSide (!b) * q.2}
  have hPc : IsPreconnected P := by
    refine (Convex.isPreconnected ?_).image e he.contMDiff.continuous.continuousOn
    exact convex_halfSpace_gt
      (⟨fun x y => by simp [mul_add], fun t x => by simp [mul_left_comm]⟩ :
        IsLinearMap ℝ fun q : ℝ × ℝ => coreSide (!b) * q.2) 0
  have hPout : P ⊆ (f '' closedBall 0 1)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hb q).2 hq
  have hsub : (f '' closedBall 0 1)ᶜ ⊆ A.rangeᶜ := compl_subset_compl.2
    (hfS ▸ image_mono sphere_subset_closedBall)
  refine isPreconnected_of_forall (e (0, coreSide (!b))) fun z hz => ?_
  -- the component of a point outside reaches the outer half
  set Q := connectedComponentIn A.rangeᶜ z
  have hQ : Q ⊆ (f '' closedBall 0 1)ᶜ := fun y hy h => by
    have hcov : Q ⊆ f '' ball 0 1 ∪ (f '' closedBall 0 1)ᶜ := fun w hw => by
      by_cases hw' : w ∈ f '' closedBall 0 1
      · rw [← ball_union_sphere, image_union, hfS] at hw'
        exact .inl (hw'.resolve_right (connectedComponentIn_subset _ _ hw))
      · exact .inr hw'
    exact (isPreconnected_connectedComponentIn.subset_right_of_subset_union
      (hf.isOpenMap _ isOpen_ball)
      ((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcov
      ⟨z, mem_connectedComponentIn (hsub hz), hz⟩ hy) h
  have hcl : e (0, 0) ∈ closure Q :=
    he.range_subset_closure_connectedComponentIn hec (hsub hz)
      ⟨A 0, PreconnectedSpace.connectedComponent_eq_univ z ▸ mem_univ _, 0, rfl⟩
      ⟨0, (hec 0).symm⟩
  obtain ⟨_, ⟨q, rfl⟩, hqQ⟩ := mem_closure_iff.1 hcl _ he.isOpen_range ⟨_, rfl⟩
  have hqP : e q ∈ P := by
    refine ⟨q, ?_, rfl⟩
    rcases lt_trichotomy (coreSide (!b) * q.2) 0 with h | h | h
    · refine absurd (image_mono ball_subset_closedBall ((hb q).1 ?_)) (hQ hqQ)
      cases b <;> simp [coreSide] at h ⊢ <;> linarith
    · have h0 : q.2 = 0 := (mul_eq_zero.1 h).resolve_left (by cases b <;> simp [coreSide])
      exact absurd ⟨q.1, by rw [← hec, ← h0]⟩ (connectedComponentIn_subset _ _ hqQ)
    · exact h
  exact ⟨Q ∪ P, union_subset hQ hPout, .inr ⟨_, by cases b <;> simp [coreSide], rfl⟩,
    .inl (mem_connectedComponentIn (hsub hz)),
    isPreconnected_connectedComponentIn.union _ hqQ hqP hPc⟩

omit hf hfi hfS

/-- An arc that starts at a point of a plane and leaves every compact set does not separate it. -/
theorem isPreconnected_compl_ray {r : ℝ → ℂ} {u v : ℝ} (huv : u < v) {p : ℂ}
    (hc : ContinuousOn r (Ioo u v)) (hi : InjOn r (Ioo u v)) (hp : p ∉ r '' Ioo u v)
    (hu : Tendsto r (𝓝[>] u) (𝓝 p)) (hv : Tendsto r (𝓝[<] v) (cocompact ℂ)) :
    IsPreconnected (insert p (r '' Ioo u v))ᶜ := by
  let z₀ : Sphere2 := Classical.arbitrary Sphere2
  set σ := Sphere2.complexChart z₀
  have ht : ∀ z, z ∈ σ.target := fun z => Sphere2.complexChart_target z₀ ▸ mem_univ z
  have hsrc : ∀ {w}, w ∈ σ.source ↔ w ≠ z₀ := fun {w} => by
    rw [Sphere2.complexChart_source]; rfl
  have hcont : Continuous σ.symm := continuous_iff_continuousAt.2 fun z =>
    σ.continuousAt_symm (ht z)
  have hne : ∀ z, σ.symm z ≠ z₀ := fun z => hsrc.1 (σ.map_target (ht z))
  have hinj : Injective σ.symm := fun a b h => by
    rw [← σ.right_inv (ht a), h, σ.right_inv (ht b)]
  have hinf : Tendsto σ.symm (cocompact ℂ) (𝓝 z₀) := by
    refine tendsto_def.2 fun V hV => mem_cocompact.2 ?_
    obtain ⟨O, hOV, hO, hz⟩ := _root_.mem_nhds_iff.1 hV
    refine ⟨σ '' Oᶜ, hO.isClosed_compl.isCompact.image_of_continuousOn
      (σ.continuousOn.mono fun w hw => hsrc.2 fun h => hw (h ▸ hz)), fun z hz' => hOV ?_⟩
    by_contra h
    exact hz' ⟨_, h, σ.right_inv (ht z)⟩
  have hX := Sphere2.isFullContinuum_arc (f := σ.symm ∘ r) huv (hcont.comp_continuousOn hc)
    (hinj.comp_injOn hi) (p := σ.symm p) (q := z₀)
    (fun ⟨t, h, he⟩ => hp ⟨t, h, hinj he⟩) (fun ⟨t, _, he⟩ => hne _ he) (hne p)
    ((hcont.tendsto p).comp hu) (hinf.comp hv)
  have hmem : ∀ {w}, w ∈ (insert (σ.symm p) (insert z₀ ((σ.symm ∘ r) '' Ioo u v)))ᶜ →
      w ∈ σ.source := fun hw => hsrc.2 fun h => hw (.inr (.inl h))
  refine Eq.mpr (congrArg IsPreconnected (Set.ext fun z => ?_))
    (hX.isPreconnected_compl.image σ (σ.continuousOn.mono fun w hw => hmem hw))
  refine ⟨fun hz => ⟨σ.symm z, ?_, σ.right_inv (ht z)⟩, ?_⟩
  · rintro (h | h | ⟨t, htI, h⟩)
    exacts [hz (.inl (hinj h)), hne z h, hz (.inr ⟨t, htI, hinj h⟩)]
  · rintro ⟨w, hw, rfl⟩ (h | ⟨t, htI, h⟩)
    · exact hw (.inl (by rw [← h, σ.left_inv (hmem hw)]))
    · exact hw (.inr (.inr ⟨t, htI, by rw [comp_apply, h, σ.left_inv (hmem hw)]⟩))

end BordismPresentation.Separating
