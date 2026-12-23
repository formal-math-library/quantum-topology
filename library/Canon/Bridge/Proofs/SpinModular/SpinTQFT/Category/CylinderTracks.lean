/-
The frames along the segments of a cylinder of spin linked bordisms.
-/
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Comp
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Cylinder

/-!
# Frames along the segments of a cylinder

The adapted frames of the cylinder over the target, carried back to the plain cylinder, join the
frames of the two ends along the segments.  The structure of a cylinder is trivial along these
tracks, and a structure that restricts to the surface at one end and is trivial along the tracks
is unique relative to the frames of the two ends.

## Main definitions

* `Canon.SpinLinkedBordism.track`: the frames along the segments.

## Main results

* `Canon.SpinLinkedBordism.track_zero`, `track_one`, `cylinder_toFun_track`
* `Canon.SpinLinkedBordism.isPullback_id_of_track`: uniqueness.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Module TopologicalSpace

noncomputable section

namespace Canon.SpinLinkedBordism

open _root_.Manifold.OrientedFrameBundle

variable {S T : BordismB.ExtendedSpinSurface}
  (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
  (hg : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation g)

/-- A cylinder has no link. -/
theorem mem_linkFree_plainCylinder (x : (plainCylinder g hg).bordism.carrier) :
    x ∈ (plainCylinder g hg).linkFree := by
  rintro ⟨v, hv, -⟩
  simp only [FramedLink.support, mem_iUnion, mem_range] at hv
  obtain ⟨i, -⟩ := hv
  exact Fin.elim0 i

/-- The cylinder over the target read inside the complement of the link. -/
def freeCopyInv (y : (BordismB.cylinder T.toExtendedSurface.surface).carrier) :
    (plainCylinder g hg).linkFree :=
  ⟨(cylinderCopy g hg).symm y, mem_linkFree_plainCylinder g hg _⟩

theorem freeCopy_freeCopyInv (y : (BordismB.cylinder T.toExtendedSurface.surface).carrier) :
    freeCopy g hg (freeCopyInv g hg y) = y :=
  (cylinderCopy g hg).apply_symm_apply y

theorem freeCopyInv_freeCopy (x : (plainCylinder g hg).linkFree) :
    freeCopyInv g hg (freeCopy g hg x) = x :=
  Subtype.ext ((cylinderCopy g hg).symm_apply_apply _)

theorem contMDiff_freeCopyInv : ContMDiff (𝓡∂ (2 + 1)) (collarModel 2) 1 (freeCopyInv g hg) :=
  fun x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp (𝓡∂ (2 + 1)) (collarModel 2) 1) (freeCopyInv g hg) ..).1
    (((cylinderCopy g hg).symm.contMDiff.of_le (by simp)).contMDiffAt (x := x))

theorem preserves_freeCopyInv :
    (BordismB.cylinder T.toExtendedSurface.surface).orientation.Preserves
    (plainCylinder g hg).freeOrientation (freeCopyInv g hg) := fun y => by
  have h : (plainCylinder g hg).freeOrientation.PreservesAt (plainCylinder g hg).freeOrientation
      (freeCopyInv g hg ∘ freeCopy g hg) (freeCopyInv g hg y) := by
    rw [show freeCopyInv g hg ∘ freeCopy g hg = id from funext (freeCopyInv_freeCopy g hg)]
    exact (plainCylinder g hg).freeOrientation.preservesAt_id _
  exact freeCopy_freeCopyInv g hg y ▸ _root_.Manifold.Orientation.PreservesAt.of_comp_right
    (preserves_freeCopy g hg (freeCopyInv g hg y)) h
    ((contMDiff_freeCopyInv g hg).mdifferentiable one_ne_zero _)
    ((contMDiff_freeCopy g hg).mdifferentiable one_ne_zero _)

/-- The frames of the cylinder over the target carried to those of the plain cylinder. -/
abbrev pullCopy :=
  pushMap (preserves_freeCopyInv g hg) (contMDiff_freeCopyInv g hg) finrank_copy_eq.symm

theorem pullCopy_pushCopy
    (a : _root_.Manifold.OrientedFrameBundle (plainCylinder g hg).freeOrientation) :
    pullCopy g hg (pushCopy g hg a) = a := by
  refine Subtype.ext (Prod.ext (freeCopyInv_freeCopy g hg a.1.1) (funext fun k => ?_))
  show tangentMap _ _ (freeCopyInv g hg) (tangentMap _ _ (freeCopy g hg) (a.1.2 _)) = _
  rw [← tangentMap_comp_at _ ((contMDiff_freeCopyInv g hg).mdifferentiable one_ne_zero _)
      ((contMDiff_freeCopy g hg).mdifferentiable one_ne_zero _),
    show freeCopyInv g hg ∘ freeCopy g hg = id from funext (freeCopyInv_freeCopy g hg),
    tangentMap_id]
  rfl

theorem pushCopy_pullCopy
    (a : _root_.Manifold.OrientedFrameBundle
      (BordismB.cylinder T.toExtendedSurface.surface).orientation) :
    pushCopy g hg (pullCopy g hg a) = a := by
  refine Subtype.ext (Prod.ext (freeCopy_freeCopyInv g hg a.1.1) (funext fun k => ?_))
  show tangentMap _ _ (freeCopy g hg) (tangentMap _ _ (freeCopyInv g hg) (a.1.2 _)) = _
  rw [← tangentMap_comp_at _ ((contMDiff_freeCopy g hg).mdifferentiable one_ne_zero _)
      ((contMDiff_freeCopyInv g hg).mdifferentiable one_ne_zero _),
    show freeCopy g hg ∘ freeCopyInv g hg = id from funext (freeCopy_freeCopyInv g hg),
    tangentMap_id]
  rfl

/-- **The tracks**: the frame at the time `t` over a frame of the target surface. -/
def track : C(Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation,
    _root_.Manifold.OrientedFrameBundle (plainCylinder g hg).freeOrientation) :=
  (pullCopy g hg).comp (BordismB.cylinderFrame T.toExtendedSurface.surface)

theorem pushCopy_track
    (z : Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    pushCopy g hg (track g hg z) = BordismB.cylinderFrame T.toExtendedSurface.surface z :=
  pushCopy_pullCopy g hg _

/-- Different times or frames have different tracks. -/
theorem track_injective : Function.Injective (track g hg) := fun z z' h =>
  BordismB.cylinderFrame_injective _
    (((pushCopy_track g hg z).symm.trans (congrArg _ h)).trans (pushCopy_track g hg z'))

/-- The tracks start at the frames of the incoming end. -/
theorem track_zero
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    track g hg (⟨0, by simp⟩, push hg (g.contMDiff.of_le (by simp)) p) =
      (plainCylinder g hg).inFreeFrame p := by
  show pullCopy g hg (BordismB.cylinderFrame _ _) = _
  rw [← pushCopy_inFreeFrame g hg p, pullCopy_pushCopy]

/-- The tracks end at the frames of the outgoing end. -/
theorem track_one
    (p : _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    track g hg (⟨1, by simp⟩, p) = (plainCylinder g hg).outFreeFrame p := by
  show pullCopy g hg (BordismB.cylinderFrame _ _) = _
  rw [← pushCopy_outFreeFrame g hg p, pullCopy_pushCopy]

/-- The structure of a cylinder along the tracks is that of the target surface. -/
theorem cylinder_toFun_track
    (hσ : T.spin.transport.comap (push hg (g.contMDiff.of_le (by simp))) = S.spin.transport)
    {t₁ t₂ : Icc (0 : ℝ) 1} (θ : Path t₁ t₂)
    {p₁ p₂ : _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation}
    (γ : Path p₁ p₂) :
    (cylinder g hg hσ).spin.transport.toFun ((θ.prod γ).map (track g hg).continuous) =
      T.spin.transport.toFun γ := by
  refine Eq.trans ?_ ((BordismB.exists_isProductSpin T.spin).choose_spec.toFun_cylinderFrame γ θ)
  exact (BordismB.exists_isProductSpin T.spin).choose.transport.toFun_congr _ _
    fun s => pushCopy_track g hg ((θ.prod γ) s)

/-- The segment of times from `t` to `1`. -/
def timeToOne (t : Icc (0 : ℝ) 1) : Path t (⟨1, by simp⟩ : Icc (0 : ℝ) 1) where
  toFun s := ⟨(1 - (s : ℝ)) * t + s, by
    have h₁ := t.2.1; have h₂ := t.2.2; have h₃ := s.2.1; have h₄ := s.2.2
    constructor
    · nlinarith
    · nlinarith⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

/-- The marks that make a structure trivial along all the tracks. -/
def trackMark (q : _root_.Manifold.RigidSpinStructure (plainCylinder g hg).freeOrientation) :
    _root_.Manifold.OrientedFrameBundle (plainCylinder g hg).freeOrientation → ℤˣ :=
  Function.extend (track g hg)
    (fun z => q.transport.toFun
      (((timeToOne z.1).prod (Path.refl z.2)).map (track g hg).continuous)) 1

variable {q q' : _root_.Manifold.RigidSpinStructure (plainCylinder g hg).freeOrientation}

theorem trackMark_track (z : Icc (0 : ℝ) 1 ×
      _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    trackMark g hg q (track g hg z) = q.transport.toFun
      (((timeToOne z.1).prod (Path.refl z.2)).map (track g hg).continuous) :=
  (track_injective g hg).extend_apply _ _ _

/-- The marks fix the frames of the two ends when the whole tracks have the value one. -/
theorem trackMark_freeEndFrames
    (h : ∀ p, q.transport.toFun
      (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map (track g hg).continuous) = 1)
    {a : _root_.Manifold.OrientedFrameBundle (plainCylinder g hg).freeOrientation}
    (ha : a ∈ (plainCylinder g hg).freeEndFrames) : trackMark g hg q a = 1 := by
  rcases ha with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [← track_zero, trackMark_track]
    exact h _
  · rw [← track_one, trackMark_track]
    refine (q.transport.toFun_congr _ (Path.refl (track g hg (⟨1, by simp⟩, p))) fun s => ?_).trans
      (PathTransport.map_refl _ _)
    exact congrArg (fun t => track g hg (t, p)) (Subtype.ext (by simp [timeToOne]))

/-- With these marks a structure that restricts at the outgoing end is a product structure. -/
theorem isProductSpin_gauge_trackMark
    (hout : q.transport.comap (plainCylinder g hg).outFreeFrame = T.spin.transport) :
    BordismB.IsProductSpin T.spin (_root_.Manifold.RigidSpinStructure.comapMap
      (preserves_freeCopyInv g hg) (contMDiff_freeCopyInv g hg) finrank_copy_eq.symm
      (q.gauge (trackMark g hg q))) := by
  intro a b γ' p₁ p₂ γ hA
  let X := T.toExtendedSurface.surface
  let θ : Path ((BordismB.cylinderDiffeomorph X a.1.1).1)
      ((BordismB.cylinderDiffeomorph X b.1.1).1) :=
    γ'.map (continuous_fst.comp ((BordismB.cylinderDiffeomorph X).continuous.comp
      (continuous_fst.comp continuous_subtype_val)))
  have he : ∀ s, γ' s = BordismB.cylinderFrame X ((θ.prod γ) s) := fun s =>
    BordismB.eq_cylinderFrame (hA s)
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let one : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let t₁ := (BordismB.cylinderDiffeomorph X a.1.1).1
  let t₂ := (BordismB.cylinderDiffeomorph X b.1.1).1
  have hh : (((timeToOne t₁).prod (Path.refl p₁)).trans (((Path.refl one).prod γ).trans
      ((timeToOne t₂).symm.prod (Path.refl p₂)))).Homotopic (θ.prod γ) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy
      (Classical.choice (SimplyConnectedSpace.paths_homotopic _ θ))
      ((Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl γ))⟩
  have hsym : ((timeToOne t₂).symm.prod (Path.refl p₂)) =
      ((timeToOne t₂).prod (Path.refl p₂)).symm := rfl
  have hmid : q.transport.toFun (((Path.refl one).prod γ).map (track g hg).continuous) =
      T.spin.transport.toFun γ := by
    rw [← hout]
    exact q.transport.toFun_congr _ _ fun s => track_one g hg (γ s)
  have hkey : q.transport.toFun ((θ.prod γ).map (track g hg).continuous) =
      trackMark g hg q (track g hg (t₁, p₁)) * (T.spin.transport.toFun γ *
        (trackMark g hg q (track g hg (t₂, p₂)))⁻¹) := by
    rw [← q.transport.map_homotopic (hh.map (track g hg)), Path.map_trans, Path.map_trans,
      PathTransport.map_trans, PathTransport.map_trans, hmid, hsym, ← Path.map_symm,
      PathTransport.toFun_symm, trackMark_track, trackMark_track]
  show (q.transport.gauge (trackMark g hg q)).toFun (γ'.map (pullCopy g hg).continuous) = _
  rw [(q.transport.gauge (trackMark g hg q)).toFun_congr _
    ((θ.prod γ).map (track g hg).continuous) fun s => congrArg (pullCopy g hg) (he s)]
  rw [PathTransport.gauge_toFun, hkey]
  simp only [t₁, t₂, mul_assoc, mul_one, inv_mul_cancel, inv_mul_cancel_left]
  rfl

/-- **Uniqueness.**  Structures on the plain cylinder that restrict to the surface at the outgoing
end and are trivial along the whole tracks differ by marks fixing the frames of the two ends. -/
theorem isPullback_id_of_track
    (hout : q.transport.comap (plainCylinder g hg).outFreeFrame = T.spin.transport)
    (hout' : q'.transport.comap (plainCylinder g hg).outFreeFrame = T.spin.transport)
    (h : ∀ p, q.transport.toFun
      (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map (track g hg).continuous) = 1)
    (h' : ∀ p, q'.transport.toFun
      (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map (track g hg).continuous) = 1) :
    q'.IsPullback id q (plainCylinder g hg).freeEndFrames := by
  obtain ⟨u, hu, e⟩ := (isProductSpin_gauge_trackMark g hg hout).exists_gauge (by norm_num)
    (isProductSpin_gauge_trackMark g hg hout')
  refine _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2
    ⟨fun a => trackMark g hg q a * u (pushCopy g hg a) * trackMark g hg q' a, fun a ha => ?_,
      _root_.Manifold.RigidSpinStructure.transport_injective ?_⟩
  · have hz : ∃ z, track g hg z = a := by
      rcases ha with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨_, track_zero g hg p⟩
      · exact ⟨_, track_one g hg p⟩
    obtain ⟨z, rfl⟩ := hz
    show trackMark g hg q (track g hg z) * u (pushCopy g hg (track g hg z)) *
      trackMark g hg q' (track g hg z) = 1
    rw [trackMark_freeEndFrames g hg h ha, trackMark_freeEndFrames g hg h' ha, pushCopy_track, hu,
      one_mul, one_mul]
  · refine PathTransport.ext' fun {a b} γ => ?_
    have hγ := congrArg (fun τ : PathTransport _ ℤˣ =>
      τ.toFun (γ.map (pushCopy g hg).continuous)) e
    have hback : ∀ r : _root_.Manifold.RigidSpinStructure (plainCylinder g hg).freeOrientation,
        (r.transport.comap (pullCopy g hg)).toFun (γ.map (pushCopy g hg).continuous) =
          r.transport.toFun γ := fun r =>
      r.transport.toFun_congr _ _ fun s => pullCopy_pushCopy g hg (γ s)
    have hq : ((q'.gauge (trackMark g hg q')).transport.toFun γ) =
        (u (pushCopy g hg a))⁻¹ * (q.gauge (trackMark g hg q)).transport.toFun γ *
          u (pushCopy g hg b) := by
      rw [← hback, ← hback]
      exact hγ
    simp only [_root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.gauge_toFun,
      Int.units_inv_eq_self] at hq ⊢
    have hsq : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
    calc q'.transport.toFun γ = (trackMark g hg q' a * trackMark g hg q' a) * q'.transport.toFun γ *
          (trackMark g hg q' b * trackMark g hg q' b) := by rw [hsq, hsq, one_mul, mul_one]
      _ = trackMark g hg q' a * (trackMark g hg q' a * q'.transport.toFun γ *
          trackMark g hg q' b) * trackMark g hg q' b := by simp only [mul_assoc]
      _ = _ := by rw [hq]; ac_rfl

/-- The whole tracks have the value one in a cylinder. -/
theorem cylinder_toFun_track_refl
    (hσ : T.spin.transport.comap (push hg (g.contMDiff.of_le (by simp))) = S.spin.transport)
    (p : _root_.Manifold.OrientedFrameBundle T.toExtendedSurface.surface.orientation) :
    (cylinder g hg hσ).spin.transport.toFun
      (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map (track g hg).continuous) = 1 :=
  (cylinder_toFun_track g hg hσ _ (Path.refl p)).trans (PathTransport.map_refl _ _)

end Canon.SpinLinkedBordism

end
