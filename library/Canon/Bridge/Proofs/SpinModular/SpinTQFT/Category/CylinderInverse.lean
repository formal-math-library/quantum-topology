/-
Spin cylinders of any weight have inverses.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderTracks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordismCongr
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Spin cylinders of any weight have inverses

A spin structure on a cylinder that restricts at both ends to that of the surface is determined,
relative to the frames of the ends, by its transports along the whole tracks of the segment, and
these are constant on paths of frames.  In a gluing of two cylinders a product structure may be
re-marked over the frames of the seam so that it pulls back to a given structure on the first
piece; its pull-back to the second piece is then an inverse.  So a spin bordism from a spin
surface to itself whose manifold is a cylinder has a right inverse among the spin linked bordisms,
whatever its weight.

## Main definitions

* `BordismB.trackValue q p`: the transport along the whole track over a frame of the surface.

## Main results

* `BordismB.isPullback_id_of_trackValue_eq`
* `BordismB.ExtendedSpinBordism.exists_comp_isEquivalent_cylinder`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle
open Canon.SpinLinkedBordism (timeToOne)

noncomputable section

namespace BordismB

variable {M : ClosedOrientedManifold 2}

/-- The transport along the whole track over a frame of the surface. -/
def trackValue (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    (p : Manifold.OrientedFrameBundle M.orientation) : ℤˣ :=
  q.transport.toFun
    (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map (cylinderFrame M).continuous)

variable {σ : Manifold.RigidSpinStructure M.orientation}
  {q q' : Manifold.RigidSpinStructure (cylinder M).orientation}

theorem comap_timeFrame_zero
    (h : (cylinder M).IsSpinRestriction (cylinder M).inCollar 1 q σ) :
    q.transport.comap (timeFrame M ⟨0, by simp⟩) = σ.transport :=
  h.comap_eq _ fun p => isEndFrame_cylinderFrame_zero p

theorem comap_timeFrame_one
    (h : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ) :
    q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport :=
  h.comap_eq _ fun p => isEndFrame_cylinderFrame_one p

/-- A structure is carried by the tracks from any time to the time one. -/
theorem toFun_timeFrame_one (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    {t₁ t₂ : Icc (0 : ℝ) 1} (θ : Path t₁ t₂) {p₁ p₂ : Manifold.OrientedFrameBundle M.orientation}
    (γ : Path p₁ p₂) :
    q.transport.toFun ((θ.prod γ).map (cylinderFrame M).continuous) =
      q.transport.toFun (((timeToOne t₁).prod (Path.refl p₁)).map (cylinderFrame M).continuous) *
        ((q.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ *
          (q.transport.toFun
            (((timeToOne t₂).prod (Path.refl p₂)).map (cylinderFrame M).continuous))⁻¹) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hh : (((timeToOne t₁).prod (Path.refl p₁)).trans
      (((Path.refl (⟨1, by simp⟩ : Icc (0 : ℝ) 1)).prod γ).trans
        ((timeToOne t₂).symm.prod (Path.refl p₂)))).Homotopic (θ.prod γ) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy
      (Classical.choice (SimplyConnectedSpace.paths_homotopic _ θ))
      ((Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl γ))⟩
  have hmid : q.transport.toFun
      (((Path.refl (⟨1, by simp⟩ : Icc (0 : ℝ) 1)).prod γ).map (cylinderFrame M).continuous) =
      (q.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ :=
    q.transport.toFun_congr _ _ fun _ => rfl
  have hsym : ((timeToOne t₂).symm.prod (Path.refl p₂)) =
      ((timeToOne t₂).prod (Path.refl p₂)).symm := rfl
  rw [← q.transport.map_homotopic (hh.map (cylinderFrame M)), Path.map_trans, Path.map_trans,
    PathTransport.map_trans, PathTransport.map_trans, hmid, hsym, ← Path.map_symm,
    PathTransport.toFun_symm]

theorem timeToOne_one_toFun (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    (p : Manifold.OrientedFrameBundle M.orientation) :
    q.transport.toFun (((timeToOne ⟨1, by simp⟩).prod (Path.refl p)).map
      (cylinderFrame M).continuous) = 1 := by
  refine (q.transport.toFun_congr _ (Path.refl (cylinderFrame M (⟨1, by simp⟩, p)))
    fun s => ?_).trans (PathTransport.map_refl _ _)
  exact congrArg (fun t => cylinderFrame M (t, p)) (Subtype.ext (by simp [timeToOne]))

/-- The restriction at the time zero is that at the time one, turned by the track values. -/
theorem comap_timeFrame_zero_toFun (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    {a b : Manifold.OrientedFrameBundle M.orientation} (γ : Path a b) :
    (q.transport.comap (timeFrame M ⟨0, by simp⟩)).toFun γ =
      trackValue q a * (q.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ *
        trackValue q b := by
  refine Eq.trans ?_ ((toFun_timeFrame_one q (Path.refl ⟨0, by simp⟩) γ).trans ?_)
  · exact q.transport.toFun_congr _ _ fun _ => rfl
  · rw [Int.units_inv_eq_self, mul_assoc]
    rfl

/-- With both restrictions equal, the track values are constant along paths. -/
theorem trackValue_eq_of_path
    (h₀ : q.transport.comap (timeFrame M ⟨0, by simp⟩) = σ.transport)
    (h₁ : q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport)
    {a b : Manifold.OrientedFrameBundle M.orientation} (γ : Path a b) :
    trackValue q a = trackValue q b := by
  have e := comap_timeFrame_zero_toFun q γ
  rw [h₀, h₁] at e
  have e' : trackValue q a * trackValue q b = 1 := by
    rw [mul_right_comm] at e
    exact right_eq_mul.1 e
  rw [← inv_eq_of_mul_eq_one_right e', Int.units_inv_eq_self]

/-- The marks that make a structure trivial along the tracks. -/
def cylinderMark (q : Manifold.RigidSpinStructure (cylinder M).orientation) :
    Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ :=
  Function.extend (cylinderFrame M) (fun z => q.transport.toFun
    (((timeToOne z.1).prod (Path.refl z.2)).map (cylinderFrame M).continuous)) 1

theorem cylinderMark_cylinderFrame (q : Manifold.RigidSpinStructure (cylinder M).orientation)
    (z : Icc (0 : ℝ) 1 × Manifold.OrientedFrameBundle M.orientation) :
    cylinderMark q (cylinderFrame M z) = q.transport.toFun
      (((timeToOne z.1).prod (Path.refl z.2)).map (cylinderFrame M).continuous) :=
  (cylinderFrame_injective M).extend_apply _ _ _

/-- With these marks a structure with the restriction of a surface at the time one is a
product. -/
theorem isProductSpin_gauge_cylinderMark
    (h₁ : q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport) :
    IsProductSpin σ (q.gauge (cylinderMark q)) := by
  intro a b γ' p₁ p₂ γ hA
  let θ : Path ((cylinderDiffeomorph M a.1.1).1) ((cylinderDiffeomorph M b.1.1).1) :=
    γ'.map (continuous_fst.comp ((cylinderDiffeomorph M).continuous.comp
      (continuous_fst.comp continuous_subtype_val)))
  have he : ∀ s, γ' s = cylinderFrame M ((θ.prod γ) s) := fun s => eq_cylinderFrame (hA s)
  show (q.transport.gauge (cylinderMark q)).toFun γ' = σ.toFun γ
  rw [(q.transport.gauge (cylinderMark q)).toFun_congr γ'
    ((θ.prod γ).map (cylinderFrame M).continuous) he, PathTransport.gauge_toFun,
    toFun_timeFrame_one, h₁, cylinderMark_cylinderFrame, cylinderMark_cylinderFrame]
  simp only [mul_assoc, mul_one, inv_mul_cancel, inv_mul_cancel_left]
  rfl

/-- The frames of the ends of a cylinder are adapted frames at the times zero and one. -/
theorem exists_timeFrame_of_mem_endFrames
    {a : Manifold.OrientedFrameBundle (cylinder M).orientation}
    (ha : a ∈ (cylinder M).endFrames) :
    ∃ p, timeFrame M ⟨0, by simp⟩ p = a ∨ timeFrame M ⟨1, by simp⟩ p = a := by
  rcases ha with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨p, Or.inl ((isEndFrame_cylinderFrame_zero p).eq hp)⟩
  · exact ⟨p, Or.inr ((isEndFrame_cylinderFrame_one p).eq hp)⟩

/-- **A structure on the cylinder is determined by its restriction and its track values**,
relative to the frames of the ends. -/
theorem isPullback_id_of_trackValue_eq
    (h₁ : q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport)
    (h₁' : q'.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport)
    (h : ∀ p, trackValue q p = trackValue q' p) :
    q'.IsPullback id q (cylinder M).endFrames := by
  obtain ⟨u, hu, e⟩ := (isProductSpin_gauge_cylinderMark h₁).exists_gauge two_pos
    (isProductSpin_gauge_cylinderMark h₁')
  have hsq : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
  refine Manifold.RigidSpinStructure.isPullback_id_iff.2
    ⟨fun a => cylinderMark q a * u a * cylinderMark q' a, fun a ha => ?_,
      Manifold.RigidSpinStructure.transport_injective (PathTransport.ext' fun {a b} γ => ?_)⟩
  · obtain ⟨p, rfl | rfl⟩ := exists_timeFrame_of_mem_endFrames ha
    · show cylinderMark q (cylinderFrame M _) * u (cylinderFrame M _) *
        cylinderMark q' (cylinderFrame M _) = 1
      rw [hu, mul_one, cylinderMark_cylinderFrame, cylinderMark_cylinderFrame]
      exact (congrArg (· * trackValue q' p) (h p)).trans (hsq _)
    · show cylinderMark q (cylinderFrame M _) * u (cylinderFrame M _) *
        cylinderMark q' (cylinderFrame M _) = 1
      rw [hu, mul_one, cylinderMark_cylinderFrame, cylinderMark_cylinderFrame]
      exact (congrArg₂ (· * ·) (timeToOne_one_toFun q p) (timeToOne_one_toFun q' p)).trans
        (one_mul _)
  · have hγ := congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) e
    simp only [Manifold.RigidSpinStructure.transport_gauge, PathTransport.gauge_toFun,
      Int.units_inv_eq_self] at hγ ⊢
    calc q'.transport.toFun γ = (cylinderMark q' a * cylinderMark q' a) * q'.transport.toFun γ *
          (cylinderMark q' b * cylinderMark q' b) := by rw [hsq, hsq, one_mul, mul_one]
      _ = cylinderMark q' a * (cylinderMark q' a * q'.transport.toFun γ * cylinderMark q' b) *
          cylinderMark q' b := by simp only [mul_assoc]
      _ = _ := by rw [hγ]; ac_rfl

namespace ExtendedSpinBordism

variable {S : ExtendedSpinSurface}

/-- **A structure on a cylinder with any weight has a right inverse.** -/
theorem exists_comp_isEquivalent_cylinder (n : ℤ)
    (q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
    (h₀ : (cylinder S.toExtendedSurface.surface).IsSpinRestriction
      (cylinder S.toExtendedSurface.surface).inCollar 1 q S.spin)
    (h₁ : (cylinder S.toExtendedSurface.surface).IsSpinRestriction
      (cylinder S.toExtendedSurface.surface).outCollar (-1) q S.spin) :
    ∃ (A P : ExtendedSpinBordism S S), A.toExtendedBordismB.toBordismB =
        cylinder S.toExtendedSurface.surface ∧ P.IsCylinder ∧
      ((ExtendedSpinBordism.mk (S := S) (T := S) ⟨cylinder S.toExtendedSurface.surface, n⟩ q
        h₀ h₁).toLinked.comp
        A.toLinked).IsEquivalent P.toLinked := by
  let M := S.toExtendedSurface.surface
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder (cylinder M)
  obtain ⟨q₀, hq₀⟩ := exists_isProductSpin S.spin
  have hP₁ := h.preserves_left
  have hP₂ := h.preserves_right
  have hC₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := h.contMDiff_left.of_le (by simp)
  have hC₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := h.contMDiff_right.of_le (by simp)
  have hemb : Injective (push hP₁ hC₁) :=
    (isEmbedding_push hP₁ hC₁
      (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding).injective
  -- the frames of the seam
  let seam : Manifold.OrientedFrameBundle M.orientation →
      Manifold.OrientedFrameBundle (cylinder M).orientation :=
    fun p => push hP₁ hC₁ (timeFrame M ⟨1, by simp⟩ p)
  have hseam : Injective seam := fun p p' e =>
    congrArg Prod.snd (cylinderFrame_injective M (hemb e))
  have hin : ∀ p, push hP₁ hC₁ (timeFrame M ⟨0, by simp⟩ p) = timeFrame M ⟨0, by simp⟩ p := fun p =>
    ((isEndFrame_cylinderFrame_zero p).push hP₁ hC₁
      (cylinder M).isLocalDiffeomorph_inCollar.contMDiff h.exists_inCollar).eq
        (isEndFrame_cylinderFrame_zero p)
  have hout : ∀ p, push hP₂ hC₂ (timeFrame M ⟨1, by simp⟩ p) = timeFrame M ⟨1, by simp⟩ p :=
    fun p => ((isEndFrame_cylinderFrame_one p).push hP₂ hC₂
      (cylinder M).isLocalDiffeomorph_outCollar.contMDiff h.exists_outCollar).eq
        (isEndFrame_cylinderFrame_one p)
  -- the marks over the seam
  let r₁ := Manifold.RigidSpinStructure.comap hP₁ hC₁ q₀
  let W := Function.extend seam (fun p => trackValue r₁ p * trackValue q p) 1
  have hW₁ : ∀ p, W (seam p) = trackValue r₁ p * trackValue q p := fun p =>
    hseam.extend_apply _ _ _
  have hW₀ : ∀ a ∈ (cylinder M).endFrames, W a = 1 := fun a ha => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨p, rfl⟩
    obtain ⟨p', e | e⟩ := exists_timeFrame_of_mem_endFrames ha
    · refine absurd (congrArg Prod.fst
        (cylinderFrame_injective M (hemb ((hin p').trans e)))) ?_
      simp
    · have e' : j₁ ((timeFrame M ⟨1, by simp⟩ p).1.1) = j₂ ((timeFrame M ⟨1, by simp⟩ p').1.1) :=
        congrArg (fun b : Manifold.OrientedFrameBundle (cylinder M).orientation => b.1.1)
          (e.symm.trans (hout p').symm)
      obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 e'
      exact (cylinder M).inCollar_ne_outCollar _ _
        (hy.symm.trans (isEndFrame_cylinderFrame_one p').1)
  have hWin : ∀ p, W (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hW₀ _ (Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩)
  have hWout : ∀ p, W (timeFrame M ⟨1, by simp⟩ p) = 1 := fun p =>
    hW₀ _ (Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩)
  let r := q₀.gauge W
  have hr : q₀.IsPullback id r (cylinder M).endFrames := by
    refine Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨W, hW₀,
      Manifold.RigidSpinStructure.transport_injective ?_⟩
    simp [r, PathTransport.gauge_gauge, PathTransport.gauge_one]
  have hr' : r.IsPullback id q₀ (cylinder M).endFrames :=
    Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨W, hW₀, rfl⟩
  have hid : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 (id : (cylinder M).carrier → _) := contMDiff_id
  have hr₀ : (cylinder M).IsSpinRestriction (cylinder M).inCollar 1 r S.spin :=
    hq₀.isSpinRestriction_inCollar.of_isPullback (Manifold.Orientation.Preserves.id _) hid
      (cylinder M).isLocalDiffeomorph_inCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hr
      fun p _ hp => Or.inl ⟨p, hp⟩
  have hr₁ : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) r S.spin :=
    hq₀.isSpinRestriction_outCollar.of_isPullback (Manifold.Orientation.Preserves.id _) hid
      (cylinder M).isLocalDiffeomorph_outCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hr
      fun p _ hp => Or.inr ⟨p, hp⟩
  -- the first piece
  let q' := Manifold.RigidSpinStructure.comap hP₁ hC₁ r
  have hq0 := comap_timeFrame_zero (σ := S.spin) h₀
  have hq1 := comap_timeFrame_one (σ := S.spin) h₁
  have hr1in : r₁.transport.comap (timeFrame M ⟨0, by simp⟩) = S.spin.transport := by
    refine PathTransport.ext' fun {a b} γ => Eq.trans ?_
      (congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ)
        (comap_timeFrame_zero hq₀.isSpinRestriction_inCollar))
    exact q₀.transport.toFun_congr _ _ fun t => hin (γ t)
  have hq'track : ∀ p, trackValue q' p = trackValue q p := fun p => by
    have e : trackValue q' p =
        W (push hP₁ hC₁ (timeFrame M ⟨0, by simp⟩ p)) * trackValue r₁ p * W (seam p) :=
      (PathTransport.gauge_toFun _ _ _).trans (by rw [Int.units_inv_eq_self]; rfl)
    rw [e, hin, hWin, hW₁, one_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  have hq'out : q'.transport.comap (timeFrame M ⟨1, by simp⟩) = S.spin.transport := by
    refine PathTransport.ext' fun {a b} γ => ?_
    have e : (q'.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ =
        W (seam a) * (r₁.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ * W (seam b) := by
      refine (PathTransport.gauge_toFun _ _ _).trans ?_
      rw [Int.units_inv_eq_self]
      rfl
    have e₀ := comap_timeFrame_zero_toFun r₁ γ
    rw [hr1in] at e₀
    have hc := trackValue_eq_of_path hq0 hq1 γ
    have hsq : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
    rw [e, e₀, hW₁, hW₁, ← hc]
    calc _ = (trackValue q a * trackValue q a) * (trackValue r₁ a *
          (r₁.transport.comap (timeFrame M ⟨1, by simp⟩)).toFun γ * trackValue r₁ b) := by ac_rfl
      _ = _ := by rw [hsq, one_mul]
  have hq₁ : q.IsPullback j₁ r (cylinder M).endFrames :=
    (isPullback_id_of_trackValue_eq hq'out hq1 hq'track).comp
      (Manifold.Orientation.Preserves.id _) hP₁ hP₁ contMDiff_id hC₁
      (Manifold.RigidSpinStructure.isPullback_comap hP₁ hC₁ r) fun _ _ => mem_univ _
  -- the second piece
  let qA := Manifold.RigidSpinStructure.comap hP₂ hC₂ r
  have hA₁ : (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) qA S.spin := fun a b γ => by
    refine ⟨_, _, γ.map (timeFrame M ⟨1, by simp⟩).continuous,
      fun t => isEndFrame_cylinderFrame_one (γ t), ?_⟩
    refine Eq.trans (r.transport.toFun_congr _ (γ.map (timeFrame M ⟨1, by simp⟩).continuous)
      fun t => hout (γ t)) ?_
    exact congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) (comap_timeFrame_one hr₁)
  have hA₀ : (cylinder M).IsSpinRestriction (cylinder M).inCollar 1 qA S.spin := fun a b γ => by
    obtain ⟨oT, hS⟩ := h.exists_isSeamCover
    obtain ⟨a₂, ha₂, ha⟩ := h.exists_inFrame hS (by simp)
    refine ⟨_, _, γ.map (timeFrame M ⟨0, by simp⟩).continuous,
      fun t => isEndFrame_cylinderFrame_zero (γ t), ?_⟩
    refine Eq.trans (r.transport.toFun_congr _
      ((γ.map (timeFrame M ⟨1, by simp⟩).continuous).map (push hP₁ hC₁).continuous) fun t => ?_)
      (congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) hq'out)
    show push hP₂ hC₂ (timeFrame M ⟨0, by simp⟩ (γ t)) = seam (γ t)
    rw [show timeFrame M ⟨0, by simp⟩ (γ t) = a₂ (γ t) from
      ((ha₂ (γ t)).eq (isEndFrame_cylinderFrame_zero (γ t))).symm]
    exact (ha (γ t)).symm.trans (congrArg _
      (((cylinder M).isEndFrame_outFrame _ (γ t)).eq (isEndFrame_cylinderFrame_one (γ t))))
  obtain ⟨β, hβ, hL⟩ := S.toExtendedSurface.isLagrangian
  let c : ℤ := β.maslovIndexB ((cylinder M).pushLagrangian S.toExtendedSurface.lagrangian)
    S.toExtendedSurface.lagrangian ((cylinder M).pullLagrangian S.toExtendedSurface.lagrangian)
  let A : ExtendedSpinBordism S S := ⟨⟨cylinder M, c - n⟩, qA, hA₀, hA₁⟩
  let R : ExtendedSpinBordism S S := ⟨ExtendedBordismB.cylinder M S.toExtendedSurface.isLagrangian
    S.toExtendedSurface.isLagrangian, r, hr₀, hr₁⟩
  let P : ExtendedSpinBordism S S := ⟨ExtendedBordismB.cylinder M S.toExtendedSurface.isLagrangian
    S.toExtendedSurface.isLagrangian, q₀, hq₀.isSpinRestriction_inCollar,
    hq₀.isSpinRestriction_outCollar⟩
  have hglue : IsGluing ⟨⟨cylinder M, n⟩, q, h₀, h₁⟩ A R j₁ j₂ :=
    ⟨⟨h, β, hβ, show (0 : ℤ) = n + (c - n) - c by ring⟩, hq₁,
      (Manifold.RigidSpinStructure.isPullback_comap hP₂ hC₂ r).mono (subset_univ _)⟩
  refine ⟨A, P, rfl, ExtendedSpinBordism.isCylinder_iff.2 ⟨q₀, hq₀.isSpinRestriction_inCollar,
      hq₀.isSpinRestriction_outCollar, hq₀, rfl⟩,
    hglue.toLinked_comp_isEquivalent.trans
    (R.toLinked_isEquivalent P (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl hr')⟩

/-- A spin bordism from a spin surface to itself whose manifold is a cylinder is a structure on
the cylinder. -/
theorem exists_toLinked_isEquivalent_cylinder (W : ExtendedSpinBordism S S)
    (hW : W.toExtendedBordismB.toBordismB.Equiv (cylinder S.toExtendedSurface.surface)) :
    ∃ (n : ℤ) (q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
      (h₀ : _) (h₁ : _), W.toLinked.IsEquivalent
        (ExtendedSpinBordism.mk (S := S) (T := S) ⟨cylinder S.toExtendedSurface.surface, n⟩ q
          h₀ h₁).toLinked := by
  obtain ⟨ψ, hψ, hi, ho⟩ := hW
  have hψ' : (cylinder S.toExtendedSurface.surface).orientation.Preserves
      W.toExtendedBordismB.toBordismB.orientation ψ.symm := fun y =>
    Manifold.Orientation.PreservesAt.of_comp_left (hψ (ψ.symm y))
      (by
        rw [show ⇑ψ ∘ ⇑ψ.symm = id from funext ψ.apply_symm_apply]
        exact (cylinder S.toExtendedSurface.surface).orientation.preservesAt_id y)
      (ψ.mdifferentiable (by simp) _) (ψ.symm.mdifferentiable (by simp) _)
  have hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 ψ.symm := ψ.symm.contMDiff.of_le (by simp)
  let q := Manifold.RigidSpinStructure.comap hψ' hd W.spin
  have hq : W.spin.IsPullback ψ q univ := by
    refine ((Manifold.RigidSpinStructure.isPullback_comap hψ' hd W.spin).symm hψ' hψ hd hc
      ψ.symm_apply_apply ψ.apply_symm_apply).mono fun p _ => ?_
    rw [image_univ]
    exact mem_range_push _ _ _ ⟨ψ p.1.1, ψ.symm_apply_apply _⟩
  refine ⟨W.toExtendedBordismB.weight, q, ?_, ?_, ?_⟩
  · exact W.restricts_in.of_isPullback hψ hc
      W.toExtendedBordismB.toBordismB.isLocalDiffeomorph_inCollar.contMDiff hi hq
      fun _ _ _ => mem_univ _
  · exact W.restricts_out.of_isPullback hψ hc
      W.toExtendedBordismB.toBordismB.isLocalDiffeomorph_outCollar.contMDiff ho hq
      fun _ _ _ => mem_univ _
  · exact W.toLinked_isEquivalent _ ψ hψ hi ho rfl (hq.mono (subset_univ _))

/-- **A spin bordism on a cylinder has a right inverse**, whatever its weight. -/
theorem exists_comp_isEquivalent_isCylinder (W : ExtendedSpinBordism S S)
    (hW : W.toExtendedBordismB.toBordismB.Equiv (cylinder S.toExtendedSurface.surface)) :
    ∃ (A P : ExtendedSpinBordism S S), A.toExtendedBordismB.toBordismB =
        cylinder S.toExtendedSurface.surface ∧ P.IsCylinder ∧
      (W.toLinked.comp A.toLinked).IsEquivalent P.toLinked := by
  obtain ⟨n, q, h₀, h₁, hq⟩ := W.exists_toLinked_isEquivalent_cylinder hW
  obtain ⟨A, P, hA, hP, he⟩ := exists_comp_isEquivalent_cylinder n q h₀ h₁
  exact ⟨A, P, hA, hP, (hq.comp (Canon.SpinLinkedBordism.IsEquivalent.refl _)).trans he⟩

end ExtendedSpinBordism

end BordismB

end
