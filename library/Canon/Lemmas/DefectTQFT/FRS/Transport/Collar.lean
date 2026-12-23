/-
The collar, the lines and the faces of a pushed network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Transport.Labels

/-!
# The shifted boundary of a pushed network

A collar of the boundary moves along a diffeomorphism, and with it the shifted boundary and the
faces of a network.

## Main results

* `DefectTQFT.FRS.IsCollar.comp_symm`: the moved collar.
* `DefectTQFT.FRS.Network.isShiftedBoundary_push`: the moved shifted boundary.
* `DefectTQFT.FRS.Network.hasDiscFaces_push`: the moved faces.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- A collar moved along a diffeomorphism is a collar. -/
theorem IsCollar.comp_symm {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y] {d : X → ℝ} {π : X → X}
    (h : IsCollar d π) (g : X ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Y) :
    IsCollar (fun y => d (g.symm y)) fun y => g (π (g.symm y)) := by
  obtain ⟨hdef, hsm, hself, hinjd, hbij⟩ := h
  have hb : ∀ y, g.symm y ∈ (𝓡∂ 2).boundary X ↔ y ∈ (𝓡∂ 2).boundary Y := fun y => by
    rw [← IsLocalDiffeomorph.preimage_boundary (by simp) g.symm.isLocalDiffeomorph, mem_preimage]
  obtain ⟨hz, hr⟩ := Manifold.HalfSpace.regularEquation_comp g.symm hdef.contMDiff
    hdef.eq_zero_iff hdef.mfderiv_ne_zero
  have hgd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g.symm y := fun y =>
    g.symm.mdifferentiable (by simp) y
  refine ⟨⟨hdef.contMDiff.comp g.symm.contMDiff,
    fun y => hdef.nonneg _, hz, hr⟩, fun y hy => ?_, fun y hy => ?_,
    fun y hy v hv1 hv2 => ?_, ?_⟩
  · exact g.contMDiff.contMDiffAt.comp y
      ((hsm _ hy).comp y g.symm.contMDiff.contMDiffAt)
  · show g (π (g.symm y)) = y
    rw [hself _ ((hb y).2 hy), g.apply_symm_apply]
  · have hπd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) π (g.symm y) :=
      (hsm _ hy).mdifferentiableAt (by simp)
    have h1 := (mfderiv_comp_apply y (hdef.contMDiff.mdifferentiableAt (by simp))
      (hgd y) v).symm.trans hv1
    have h2 := (mfderiv_comp_apply y (g := g) (f := π ∘ g.symm)
      (g.mdifferentiable (by simp) _) (hπd.comp y (hgd y)) v).symm.trans hv2
    have h3 := (mfderiv_comp_apply y hπd (hgd y) v).symm.trans
      ((g.mfderivToContinuousLinearEquiv (by simp) (π (g.symm y))).map_eq_zero_iff.1 h2)
    exact (g.symm.mfderivToContinuousLinearEquiv (by simp) y).map_eq_zero_iff.1
      (hinjd _ hy _ h1 h3)
  · refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hbij.mapsTo hy
      exact ⟨(hb _).1 (by rwa [g.symm_apply_apply]), h2⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact g.symm.injective (hbij.injOn hy hy' (Prod.ext (g.injective e1) e2))
    · obtain ⟨x, hx, hxp⟩ := hbij.surjOn (show (g.symm p.1, p.2) ∈
        (𝓡∂ 2).boundary X ×ˢ Icc (0 : ℝ) 1 from ⟨(hb _).2 hp.1, hp.2⟩)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxp
      simp only at e1 e2
      refine ⟨g x, ?_, Prod.ext ?_ ?_⟩
      · show d (g.symm (g x)) ≤ 1
        rwa [g.symm_apply_apply]
      · show g (π (g.symm (g x))) = p.1
        rw [g.symm_apply_apply, e1, g.apply_symm_apply]
      · show d (g.symm (g x)) = p.2
        rw [g.symm_apply_apply, e2]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A} {f : WorldSheet.Iso X Y}

namespace Network

variable {N : Network X} {F : AmbientMap f}

/-- The projections of pushed ribbons. -/
theorem fst_strand_push (r : Fin N.graph.ribbons) (s : ℝ) :
    ((N.push F).strand r s).1 = f.toDiffeomorph (N.strand r s).1 := by
  show (F.toDiffeomorph (N.strand r s)).1 = _
  rw [F.apply_eq]

/-- Membership in the projection of a pushed ribbon. -/
theorem mem_image_strand_push_iff (r : Fin N.graph.ribbons) (x : X.carrier) :
    f.toDiffeomorph x ∈ (fun s => ((N.push F).strand r s).1) '' Icc 0 1 ↔
      x ∈ (fun s => (N.strand r s).1) '' Icc 0 1 := by
  simp only [mem_image, fst_strand_push, EquivLike.apply_eq_iff_eq]

/-- Membership in a pushed square. -/
theorem mem_image_plaque_push_iff (c : Fin N.graph.coupons) (x : X.carrier) :
    f.toDiffeomorph x ∈ (N.push F).plaque c '' RibbonGraphB.unitSquare ↔
      x ∈ N.plaque c '' RibbonGraphB.unitSquare := by
  simp only [mem_image, Network.push, EquivLike.apply_eq_iff_eq]

/-- The boundary line is carried to the boundary line. -/
theorem isOnBoundaryLine_push_iff (x : X.carrier) :
    (N.push F).IsOnBoundaryLine (f.toDiffeomorph x) ↔ N.IsOnBoundaryLine x :=
  or_congr
    (exists_congr fun r =>
      and_congr (endsAsModule_push_iff (N := N) (F := F) r)
        (mem_image_strand_push_iff (N := N) r x))
    (exists_congr fun c =>
      and_congr (boundaryKind_push_iff (N := N) (F := F) c)
        (mem_image_plaque_push_iff (N := N) c x))

/-- The shadow of the pushed network is the image of the shadow. -/
theorem shadow_push : (N.push F).shadow = f.toDiffeomorph '' N.shadow := by
  simp only [Network.shadow, image_union, image_iUnion, image_image]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun c => rfl) (iUnion_congr fun r => ?_)
  refine iUnion_congr_Prop (isPlanar_push_iff (N := N) (F := F) r) fun h =>
    image_congr fun s _ => ?_
  exact fst_strand_push (N := N) r s

/-- Membership in the pushed shadow. -/
theorem mem_shadow_push_iff (x : X.carrier) :
    f.toDiffeomorph x ∈ (N.push F).shadow ↔ x ∈ N.shadow := by
  rw [shadow_push]
  exact f.toDiffeomorph.injective.mem_set_image

/-- **The shifted boundary is carried to a shifted boundary.** -/
theorem isShiftedBoundary_push {d : X.carrier → ℝ} {π : X.carrier → X.carrier}
    (h : N.IsShiftedBoundary d π) :
    (N.push F).IsShiftedBoundary (fun y => d (f.toDiffeomorph.symm y))
      fun y => f.toDiffeomorph (π (f.toDiffeomorph.symm y)) := by
  obtain ⟨hcov, hmod, hbdry, hins, hrest⟩ := h
  refine ⟨fun y hy => ?_, fun r hr s hs => ?_, fun c hc => ?_, fun b y hyπ => ?_,
    fun y hyd => ?_⟩
  · obtain ⟨x, rfl⟩ := f.toDiffeomorph.surjective y
    exact (isOnBoundaryLine_push_iff x).2 (hcov x (by simpa using hy))
  · have e := hmod r ((endsAsModule_push_iff (N := N) (F := F) r).1 hr) s hs
    show d (f.toDiffeomorph.symm ((N.push F).strand r s).1) = 1
    rw [fst_strand_push (N := N) r s, f.toDiffeomorph.symm_apply_apply]
    exact e
  · obtain ⟨x₀, hx₀, hq, hv⟩ := hbdry c ((boundaryKind_push_iff (N := N) (F := F) c).1 hc)
    refine ⟨x₀, hx₀, fun q hqm => ?_, fun y hy => ?_⟩
    · show (d (f.toDiffeomorph.symm (f.toDiffeomorph (N.plaque c q))) = 1 ↔ _) ∧
        (d (f.toDiffeomorph.symm (f.toDiffeomorph (N.plaque c q))) < 1 ↔ _)
      simpa using hq q hqm
    · have hy' : (N.kind c).push f = .boundaryVertex y := hy
      cases hk : N.kind c with
      | boundaryVertex x =>
        rw [hk] at hy'
        simp only [CouponKind.push, CouponKind.boundaryVertex.injEq] at hy'
        obtain ⟨t, ht, e⟩ := hv x hk
        refine ⟨t, ht, ?_⟩
        show f.toDiffeomorph (π (f.toDiffeomorph.symm (f.toDiffeomorph (N.plaque c (x₀, t))))) = _
        rw [f.toDiffeomorph.symm_apply_apply, e, ← hy']
      | vertex => simp [hk, CouponKind.push] at hy'
      | edge => simp [hk, CouponKind.push] at hy'
      | pair b => simp [hk, CouponKind.push] at hy'
      | bulkField b => simp [hk, CouponKind.push] at hy'
      | boundaryField b => simp [hk, CouponKind.push] at hy'
  · obtain ⟨x, rfl⟩ := f.toDiffeomorph.surjective y
    obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
    obtain ⟨hy, hπ⟩ := hyπ
    simp only [Diffeomorph.coe_toEquiv, f.toDiffeomorph.symm_apply_apply] at hy hπ ⊢
    rcases hins b x ⟨hy, f.toDiffeomorph.injective (hπ.trans (f.map_bdryPt b).symm)⟩ with
      ⟨r, hr, hx⟩ | ⟨c, hc, hx⟩
    · exact Or.inl ⟨r, (isBoundaryLeg_push_iff b r).2 hr, (mem_image_strand_push_iff r x).2 hx⟩
    · exact Or.inr ⟨c, (kind_push_iff c (.boundaryField b)).2 hc,
        (mem_image_plaque_push_iff c x).2 hx⟩
  · obtain ⟨x, rfl⟩ := f.toDiffeomorph.surjective y
    obtain ⟨hy, hd⟩ := hyd
    simp only [Diffeomorph.coe_toEquiv, f.toDiffeomorph.symm_apply_apply] at hy hd ⊢
    rcases hrest x ⟨(mem_shadow_push_iff x).1 hy, hd⟩ with h | ⟨b, r, hr, hx⟩
    · exact Or.inl ((isOnBoundaryLine_push_iff x).2 h)
    · exact Or.inr ⟨_, r, (isBoundaryLeg_push_iff b r).2 hr, (mem_image_strand_push_iff r x).2 hx⟩

/-- **The faces are carried to faces.** -/
theorem hasDiscFaces_push {d : X.carrier → ℝ} (h : HasDiscFaces d N.shadow) :
    HasDiscFaces (fun y => d (f.toDiffeomorph.symm y)) (N.push F).shadow := by
  intro y hy hd
  obtain ⟨x, rfl⟩ := f.toDiffeomorph.surjective y
  simp only [Diffeomorph.coe_toEquiv, f.toDiffeomorph.symm_apply_apply] at hy hd ⊢
  have hx : x ∉ N.shadow := fun h => hy ((mem_shadow_push_iff x).2 h)
  obtain ⟨e⟩ := h x hx hd
  have himg : f.toDiffeomorph.toHomeomorph '' connectedComponentIn N.shadowᶜ x =
      connectedComponentIn (N.push F).shadowᶜ (f.toDiffeomorph x) := by
    rw [f.toDiffeomorph.toHomeomorph.image_connectedComponentIn hx, shadow_push,
      image_compl_eq f.toDiffeomorph.toHomeomorph.bijective]
    rfl
  exact ⟨((Homeomorph.setCongr himg).symm.trans
    (f.toDiffeomorph.toHomeomorph.image _).symm).trans e⟩

end Network

end DefectTQFT.FRS

end
