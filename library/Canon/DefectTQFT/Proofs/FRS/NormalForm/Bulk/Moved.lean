/-
Networks of the prescription moved by isotopies of the world sheet near the slice.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Move
import Canon.DefectTQFT.Proofs.FRS.Transport.Collar

/-!
# The prescription under motions

A motion which on the planar ribbons is the product of its restriction to the slice and the
identity, and which fixes the boundary, keeps what the prescription asks of the planar part; the
collar, the shifted boundary and the faces are moved by that restriction.

## Main definitions

* `DefectTQFT.FRS.Network.Motion.IsFlatOnPlanar F`: the condition.

## Main results

* `DefectTQFT.FRS.Network.Motion.isShiftedBoundary_moved`,
  `DefectTQFT.FRS.Network.Motion.hasDiscFaces_moved`: the moved boundary and faces.
-/

open CategoryTheory Set
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network.Motion

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

/-- On the planar ribbons the motion is the product of its restriction to the slice and the
identity, and that restriction fixes the boundary. -/
structure IsFlatOnPlanar (F : N.Motion) : Prop where
  apply : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1,
    F.toDiffeomorph (N.strand r s) = (F.base (N.strand r s).1, (N.strand r s).2)
  differential : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s) v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base (N.strand r s).1 v.1 : EuclideanSpace ℝ (Fin 2)), v.2)
  boundary : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, F.base x = x

variable (F : N.Motion)

/-- The fragments stay put together. -/
theorem isAssembled_moved (h : N.IsAssembled) : F.moved.IsAssembled :=
  h

/-- The restriction to the slice keeps the interior. -/
theorem base_mem_interior {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    F.base x ∈ (𝓡∂ 2).interior X.carrier := by
  rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff] at hx ⊢
  rwa [← IsLocalDiffeomorph.preimage_boundary (by simp) F.base.isLocalDiffeomorph,
    mem_preimage] at hx

variable {F} (hF : F.IsFlatOnPlanar)

include hF

/-- Planar ribbons stay in the slice, over the moved points. -/
theorem IsFlatOnPlanar.strand_eq {r : Fin N.graph.ribbons} (hr : N.IsPlanar r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    F.moved.strand r s = (F.base (N.strand r s).1, (N.strand r s).2) :=
  hF.apply r hr s hs

/-- Planar ribbons stay in the slice. -/
theorem IsFlatOnPlanar.slice
    (h : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    (r : Fin N.graph.ribbons) (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (F.moved.strand r s).2 = 0 := by
  rw [hF.strand_eq hr hs]
  exact h r hr s hs

/-- Planar ribbons stay inside. -/
theorem IsFlatOnPlanar.inside
    (h : ∀ r, N.IsPlanar r → ∀ s ∈ Ioc (0 : ℝ) 1,
      (N.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier)
    (r : Fin N.graph.ribbons) (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (F.moved.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
  rw [hF.strand_eq hr (Ioc_subset_Icc_self hs)]
  exact F.base_mem_interior (h r hr s hs)

/-- Vertical framings stay vertical. -/
theorem IsFlatOnPlanar.framing_eq {r : Fin N.graph.ribbons} (hr : N.IsPlanar r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : N.framing r s = (0, 1)) : F.moved.framing r s = (0, 1) := by
  refine (hF.differential r hr s hs (N.framing r s)).trans ?_
  rw [h]
  exact Prod.ext (ContinuousLinearMap.map_zero _) rfl

/-- The ribbons of the boundary fields start and lean as before. -/
theorem IsFlatOnPlanar.leg {b : X.Bdry} {r : Fin N.graph.ribbons} (hr : N.IsPlanar r)
    (h : N.strand r 0 = (X.bdryPt b, 0) ∧
      (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) → ∀ s ∈ Ioo (0 : ℝ) 1,
        (N.framing r s).1 = 0 ∨ IsPositivePair X.orientation (N.strand r s).1 (N.framing r s).1
          (curveVelocity (N.strand r) s).1)) :
    F.moved.strand r 0 = (X.bdryPt b, 0) ∧
      (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) → ∀ s ∈ Ioo (0 : ℝ) 1,
        (F.moved.framing r s).1 = 0 ∨ IsPositivePair X.orientation (F.moved.strand r s).1
          (F.moved.framing r s).1 (curveVelocity (F.moved.strand r) s).1) := by
  refine ⟨?_, fun hneg s hs => ?_⟩
  · rw [hF.strand_eq hr (left_mem_Icc.2 zero_le_one), h.1, hF.boundary _ (X.bdryPt_boundary b)]
  have hs' := Ioo_subset_Icc_self hs
  have hv : (curveVelocity (F.moved.strand r) s).1 =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base (N.strand r s).1 (curveVelocity (N.strand r) s).1 :
        EuclideanSpace ℝ (Fin 2)) :=
    congrArg Prod.fst
      ((curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs').trans
      (hF.differential r hr s hs' _))
  have hw : (F.moved.framing r s).1 =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base (N.strand r s).1 (N.framing r s).1 :
        EuclideanSpace ℝ (Fin 2)) :=
    congrArg Prod.fst (hF.differential r hr s hs' _)
  rw [hv, hw, hF.strand_eq hr hs']
  rcases h.2 hneg s hs with h0 | hp
  · refine Or.inl ?_
    rw [h0]
    exact ContinuousLinearMap.map_zero
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base (N.strand r s).1)
  · exact Or.inr ((isPositivePair_map_iff F.preserves_base).2 hp)

/-- Membership in a moved planar ribbon. -/
theorem IsFlatOnPlanar.mem_image_strand_iff {r : Fin N.graph.ribbons} (hr : N.IsPlanar r)
    (x : X.carrier) :
    F.base x ∈ (fun s => (F.moved.strand r s).1) '' Icc 0 1 ↔
      x ∈ (fun s => (N.strand r s).1) '' Icc 0 1 := by
  have h : (fun s => (F.moved.strand r s).1) '' Icc 0 1 =
      F.base '' ((fun s => (N.strand r s).1) '' Icc 0 1) := by
    rw [image_image]
    exact image_congr fun s hs => congrArg Prod.fst (hF.strand_eq hr hs)
  rw [h]
  exact (EquivLike.injective F.base).mem_set_image

omit hF in
/-- Membership in a moved square. -/
theorem mem_image_plaque_iff (c : Fin N.graph.coupons) (x : X.carrier) :
    F.base x ∈ F.moved.plaque c '' RibbonGraphB.unitSquare ↔
      x ∈ N.plaque c '' RibbonGraphB.unitSquare := by
  show F.base x ∈ (fun q => F.base (N.plaque c q)) '' _ ↔ _
  rw [← image_image F.base (N.plaque c)]
  exact (EquivLike.injective F.base).mem_set_image

/-- The moved shadow. -/
theorem IsFlatOnPlanar.shadow_moved : F.moved.shadow = F.base '' N.shadow := by
  simp only [Network.shadow, image_union, image_iUnion, image_image]
  refine congrArg₂ (· ∪ ·) rfl (iUnion_congr fun r => iUnion_congr_Prop Iff.rfl fun hr =>
    image_congr fun s hs => congrArg Prod.fst (hF.strand_eq hr hs))

omit hF in
/-- Module ribbons are planar. -/
theorem _root_.DefectTQFT.FRS.Network.EndsAsModule.isPlanar {r : Fin N.graph.ribbons}
    (h : N.EndsAsModule r) : N.IsPlanar r := by
  rintro p above ⟨c, hc, hleg⟩
  obtain ⟨c', hc', hleg'⟩ := h
  rw [(N.graph.eq_of_mem_legs (List.mem_of_getElem? hleg) (List.mem_of_getElem? hleg')).1] at hc
  rcases hc' with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy] at hc

/-- The moved line of the module ribbons. -/
theorem IsFlatOnPlanar.isOnBoundaryLine_iff (x : X.carrier) :
    F.moved.IsOnBoundaryLine (F.base x) ↔ N.IsOnBoundaryLine x :=
  or_congr
    (exists_congr fun _ => and_congr_right fun hr =>
      hF.mem_image_strand_iff hr.isPlanar x)
    (exists_congr fun c => and_congr_right fun _ => F.mem_image_plaque_iff c x)

/-- **The shifted boundary moves along.** -/
theorem IsFlatOnPlanar.isShiftedBoundary_moved {d : X.carrier → ℝ} {π : X.carrier → X.carrier}
    (h : N.IsShiftedBoundary d π) :
    F.moved.IsShiftedBoundary (fun y => d (F.base.symm y))
      fun y => F.base (π (F.base.symm y)) := by
  obtain ⟨hcov, hmod, hbdry, hins, hrest⟩ := h
  refine ⟨fun y hy => ?_, fun r hr s hs => ?_, fun c hc => ?_, fun b y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := F.base.surjective y
    exact (hF.isOnBoundaryLine_iff x).2 (hcov x (by simpa using hy))
  · show d (F.base.symm (F.moved.strand r s).1) = 1
    rw [hF.strand_eq hr.isPlanar hs]
    show d (F.base.symm (F.base (N.strand r s).1)) = 1
    rw [F.base.symm_apply_apply]
    exact hmod r hr s hs
  · obtain ⟨x₀, hx₀, hq, hv⟩ := hbdry c hc
    refine ⟨x₀, hx₀, fun q hqm => ?_, fun y hy => ?_⟩
    · show (d (F.base.symm (F.base (N.plaque c q))) = 1 ↔ _) ∧
        (d (F.base.symm (F.base (N.plaque c q))) < 1 ↔ _)
      rw [F.base.symm_apply_apply]
      exact hq q hqm
    · obtain ⟨t, ht, e⟩ := hv y hy
      refine ⟨t, ht, ?_⟩
      show F.base (π (F.base.symm (F.base (N.plaque c (x₀, t))))) = y.1
      rw [F.base.symm_apply_apply, e, hF.boundary _ y.2.1]
  · obtain ⟨x, rfl⟩ := F.base.surjective y
    obtain ⟨hd, hp⟩ := hy
    simp only [Diffeomorph.coe_toEquiv, F.base.symm_apply_apply] at hd hp
    have hx : x ∈ collarLine d π (X.bdryPt b) := ⟨hd, EquivLike.injective F.base
      (hp.trans (hF.boundary _ (X.bdryPt_boundary b)).symm)⟩
    rcases hins b x hx with ⟨r, hr, hxr⟩ | ⟨c, hc, hxc⟩
    · exact Or.inl ⟨r, hr, (hF.mem_image_strand_iff hr.isPlanar x).2 hxr⟩
    · exact Or.inr ⟨c, hc, (F.mem_image_plaque_iff c x).2 hxc⟩
  · obtain ⟨x, rfl⟩ := F.base.surjective y
    obtain ⟨hy, hd⟩ := hy
    simp only [Diffeomorph.coe_toEquiv, F.base.symm_apply_apply] at hy hd ⊢
    rw [hF.shadow_moved, (EquivLike.injective F.base).mem_set_image] at hy
    rcases hrest x ⟨hy, hd⟩ with h | ⟨b, r, hr, hx⟩
    · exact Or.inl ((hF.isOnBoundaryLine_iff x).2 h)
    · exact Or.inr ⟨b, r, hr, (hF.mem_image_strand_iff hr.isPlanar x).2 hx⟩

/-- **The faces move along.** -/
theorem IsFlatOnPlanar.hasDiscFaces_moved {d : X.carrier → ℝ} (h : HasDiscFaces d N.shadow) :
    HasDiscFaces (fun y => d (F.base.symm y)) F.moved.shadow := by
  intro y hy hd
  obtain ⟨x, rfl⟩ := F.base.surjective y
  simp only [Diffeomorph.coe_toEquiv, F.base.symm_apply_apply] at hy hd ⊢
  rw [hF.shadow_moved, (EquivLike.injective F.base).mem_set_image] at hy
  obtain ⟨e⟩ := h x hy hd
  have himg : F.base.toHomeomorph '' connectedComponentIn N.shadowᶜ x =
      connectedComponentIn F.moved.shadowᶜ (F.base x) := by
    rw [F.base.toHomeomorph.image_connectedComponentIn hy, hF.shadow_moved,
      image_compl_eq F.base.toHomeomorph.bijective]
    rfl
  exact ⟨((Homeomorph.setCongr himg).symm.trans (F.base.toHomeomorph.image _).symm).trans e⟩

end DefectTQFT.FRS.Network.Motion

end
