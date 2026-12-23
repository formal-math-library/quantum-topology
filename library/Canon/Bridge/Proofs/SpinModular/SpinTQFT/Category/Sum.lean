/-
Disjoint unions of spin surfaces and of spin linked bordisms.
-/
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.EndFrameMap
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Pullback
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SumBordism
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic

/-!
# Disjoint unions

The spin structure of a disjoint union is the one that restricts exactly to the parts; so is that
of the disjoint union of two spin linked bordisms on the complement of their links.

## Main definitions

* `BordismB.ExtendedSpinSurface.disjointUnion`, `Canon.SpinLinkedBordism.sum`.

## Main results

* `BordismB.ExtendedSpinSurface.isSum_disjointUnion`, `eq_of_isSum`.
* `Canon.SpinLinkedBordism.isEquivalent_sum`: the criterion for equivalences of sums.
* `Canon.SpinLinkedBordism.IsEquivalent.sum`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB.ExtendedSpinSurface

variable (S S' : ExtendedSpinSurface)

theorem existsUnique_sumSpin :
    ∃! σ : Manifold.RigidSpinStructure
        (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation,
      Manifold.RigidSpinStructure.comap
          (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
            S'.toExtendedSurface.surface.orientation)
          ContMDiff.inl σ = S.spin ∧
        Manifold.RigidSpinStructure.comap
          (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
            S'.toExtendedSurface.surface.orientation)
          ContMDiff.inr σ = S'.spin :=
  Manifold.existsUnique_comap_of_disjoint _ _ ContMDiff.inl ContMDiff.inr
    Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr range_inl_union_range_inr
    range_inl_inter_range_inr S.spin S'.spin

/-- The disjoint union of two spin surfaces. -/
def disjointUnion : ExtendedSpinSurface :=
  ⟨S.toExtendedSurface.sum S'.toExtendedSurface, (existsUnique_sumSpin S S').choose⟩

/-- The disjoint union restricts exactly to the first part. -/
theorem comap_inl_disjointUnion :
    (S.disjointUnion S').spin.transport.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inl) = S.spin.transport :=
  congrArg Manifold.RigidSpinStructure.transport (existsUnique_sumSpin S S').choose_spec.1.1

/-- The disjoint union restricts exactly to the second part. -/
theorem comap_inr_disjointUnion :
    (S.disjointUnion S').spin.transport.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inr) = S'.spin.transport :=
  congrArg Manifold.RigidSpinStructure.transport (existsUnique_sumSpin S S').choose_spec.1.2

/-- A structure on the disjoint union restricting exactly to both parts is that of the union. -/
theorem eq_disjointUnion_spin
    {σ : Manifold.RigidSpinStructure
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation}
    (h : σ.transport.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inl) = S.spin.transport)
    (h' : σ.transport.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inr) = S'.spin.transport) :
    σ = (S.disjointUnion S').spin :=
  (existsUnique_sumSpin S S').choose_spec.2 σ
    ⟨Manifold.RigidSpinStructure.transport_injective h,
      Manifold.RigidSpinStructure.transport_injective h'⟩

/-- A transport on the frames of a disjoint union that restricts to the structures of both parts
is that of the union. -/
theorem transport_disjointUnion_ext
    {τ : PathTransport (Manifold.OrientedFrameBundle
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation) ℤˣ}
    (h : τ.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inl) = S.spin.transport)
    (h' : τ.comap (Manifold.OrientedFrameBundle.push
      (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inr) = S'.spin.transport) :
    τ = (S.disjointUnion S').spin.transport := by
  exact PathTransport.eq_of_comap_frames_sum S.toExtendedSurface.surface.orientation
    S'.toExtendedSurface.surface.orientation (h.trans (comap_inl_disjointUnion S S').symm)
    (h'.trans (comap_inr_disjointUnion S S').symm)

/-- The disjoint union is one. -/
theorem isSum_disjointUnion : SpinSurface.IsSum S S' (S.disjointUnion S').spin := by
  have h := (existsUnique_sumSpin S S').choose_spec.1
  exact ⟨h.1 ▸ Manifold.RigidSpinStructure.isPullback_comap _ _ _,
    h.2 ▸ Manifold.RigidSpinStructure.isPullback_comap _ _ _⟩

/-- There is one disjoint union. -/
theorem eq_of_isSum
    {σ : Manifold.RigidSpinStructure
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation}
    (h : SpinSurface.IsSum S S' σ) : σ = (S.disjointUnion S').spin := by
  refine eq_disjointUnion_spin S S' ?_ ?_
  · exact (h.1.comap_transport_eq
      (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inl (ContinuousMap.id _)
      fun _ => mem_univ _)
  · exact (h.2.comap_transport_eq
      (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inr (ContinuousMap.id _)
      fun _ => mem_univ _)

end BordismB.ExtendedSpinSurface

namespace Canon.LinkedBordism

variable {S T S' T' : BordismB.ExtendedSurface} (M : LinkedBordism S.toOther T.toOther)
  (N : LinkedBordism S'.toOther T'.toOther)

theorem push_sumInlFree_inFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    push (M.preserves_sumInlFree N) (M.contMDiff_sumInlFree N) (M.inFreeFrame p) =
      (M.sumOver N).inFreeFrame (push
        (_root_.Manifold.Orientation.preserves_inl S.surface.orientation S'.surface.orientation)
        ContMDiff.inl p) :=
  push_inFreeFrame_map (M.bordism.preserves_sumOver_inl N.bordism)
    (M.bordism.contMDiff_one_sumOver_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_sumOver_iff N x).2 hx) _ _
    (fun _ => Eventually.of_forall fun _ => rfl) p

theorem push_sumInrFree_inFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle S'.surface.orientation) :
    push (M.preserves_sumInrFree N) (M.contMDiff_sumInrFree N) (N.inFreeFrame p) =
      (M.sumOver N).inFreeFrame (push
        (_root_.Manifold.Orientation.preserves_inr S.surface.orientation S'.surface.orientation)
        ContMDiff.inr p) :=
  push_inFreeFrame_map (M.bordism.preserves_sumOver_inr N.bordism)
    (M.bordism.contMDiff_one_sumOver_inr N.bordism)
    (fun x hx => (M.inr_mem_linkFree_sumOver_iff N x).2 hx) _ _
    (fun _ => Eventually.of_forall fun _ => rfl) p

theorem push_sumInlFree_outFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    push (M.preserves_sumInlFree N) (M.contMDiff_sumInlFree N) (M.outFreeFrame p) =
      (M.sumOver N).outFreeFrame (push
        (_root_.Manifold.Orientation.preserves_inl T.surface.orientation T'.surface.orientation)
        ContMDiff.inl p) :=
  push_outFreeFrame_map (M.bordism.preserves_sumOver_inl N.bordism)
    (M.bordism.contMDiff_one_sumOver_inl N.bordism)
    (fun x hx => (M.inl_mem_linkFree_sumOver_iff N x).2 hx) _ _
    (fun _ => Eventually.of_forall fun _ => rfl) p

theorem push_sumInrFree_outFreeFrame
    (p : _root_.Manifold.OrientedFrameBundle T'.surface.orientation) :
    push (M.preserves_sumInrFree N) (M.contMDiff_sumInrFree N) (N.outFreeFrame p) =
      (M.sumOver N).outFreeFrame (push
        (_root_.Manifold.Orientation.preserves_inr T.surface.orientation T'.surface.orientation)
        ContMDiff.inr p) :=
  push_outFreeFrame_map (M.bordism.preserves_sumOver_inr N.bordism)
    (M.bordism.contMDiff_one_sumOver_inr N.bordism)
    (fun x hx => (M.inr_mem_linkFree_sumOver_iff N x).2 hx) _ _
    (fun _ => Eventually.of_forall fun _ => rfl) p

end Canon.LinkedBordism

namespace Canon.SpinLinkedBordism

/-- Transports pulled back along two commuting squares of maps agree. -/
theorem comap_frames_sum {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (τ : PathTransport D ℤˣ) (a : C(C, D)) (i : C(A, C))
    (j : C(B, D)) {f : C(A, B)} (e : ∀ x, j (f x) = a (i x)) :
    (τ.comap a).comap i = (τ.comap j).comap f := by
  rw [← PathTransport.comap_comp, ← PathTransport.comap_comp]
  exact congrArg _ (ContinuousMap.ext fun x => (e x).symm)

variable {S T S' T' : BordismB.ExtendedSpinSurface}

theorem existsUnique_sum (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    ∃! q : _root_.Manifold.RigidSpinStructure
        (M.toLinkedBordism.sumOver N.toLinkedBordism).freeOrientation,
      _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInlFree N.toLinkedBordism)
          (M.contMDiff_sumInlFree _) q = M.spin ∧
        _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInrFree N.toLinkedBordism)
          (M.contMDiff_sumInrFree _) q = N.spin :=
  _root_.Manifold.existsUnique_comap_of_disjoint _ _ (M.contMDiff_sumInlFree _)
    (M.contMDiff_sumInrFree _) (M.isClosedEmbedding_sumInlFree _)
    (M.isClosedEmbedding_sumInrFree _) (M.range_sumInlFree_union _) (M.range_sumInlFree_inter _)
    M.spin N.spin

/-- The disjoint union of two spin linked bordisms. -/
def sum (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    SpinLinkedBordism (S.disjointUnion S') (T.disjointUnion T') where
  toLinkedBordism := M.toLinkedBordism.sumOver N.toLinkedBordism
  spin := (existsUnique_sum M N).choose
  restricts_in :=
    have h := (existsUnique_sum M N).choose_spec.1
    BordismB.ExtendedSpinSurface.transport_disjointUnion_ext S S'
      (((comap_frames_sum _ _ _ _ (M.toLinkedBordism.push_sumInlFree_inFreeFrame _)).trans
        (congrArg (fun q => q.transport.comap M.inFreeFrame) h.1)).trans M.restricts_in)
      (((comap_frames_sum _ _ _ _ (M.toLinkedBordism.push_sumInrFree_inFreeFrame _)).trans
        (congrArg (fun q => q.transport.comap N.inFreeFrame) h.2)).trans N.restricts_in)
  restricts_out :=
    have h := (existsUnique_sum M N).choose_spec.1
    BordismB.ExtendedSpinSurface.transport_disjointUnion_ext T T'
      (((comap_frames_sum _ _ _ _ (M.toLinkedBordism.push_sumInlFree_outFreeFrame _)).trans
        (congrArg (fun q => q.transport.comap M.outFreeFrame) h.1)).trans M.restricts_out)
      (((comap_frames_sum _ _ _ _ (M.toLinkedBordism.push_sumInrFree_outFreeFrame _)).trans
        (congrArg (fun q => q.transport.comap N.outFreeFrame) h.2)).trans N.restricts_out)
  twisted := by
    intro x hx
    rw [LinkedBordism.image_sumOver] at hx
    have h := (existsUnique_sum M N).choose_spec.1
    obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := hx
    · exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.map
        (M.bordism.preserves_sumOver_inl N.bordism)
        (M.bordism.contMDiff_one_sumOver_inl N.bordism)
        (fun x hx => (M.inl_mem_linkFree_sumOver_iff N.toLinkedBordism x).2 hx)
        (h.1 ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _) (M.twisted a ha)
    · exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.map
        (M.bordism.preserves_sumOver_inr N.bordism)
        (M.bordism.contMDiff_one_sumOver_inr N.bordism)
        (fun x hx => (M.inr_mem_linkFree_sumOver_iff N.toLinkedBordism x).2 hx)
        (h.2 ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _) (N.twisted b hb)

/-- The sum restricts exactly to the first part. -/
theorem comap_sum_inl (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInlFree N.toLinkedBordism)
      (M.contMDiff_sumInlFree _) (M.sum N).spin = M.spin :=
  (existsUnique_sum M N).choose_spec.1.1

/-- The sum restricts exactly to the second part. -/
theorem comap_sum_inr (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInrFree N.toLinkedBordism)
      (M.contMDiff_sumInrFree _) (M.sum N).spin = N.spin :=
  (existsUnique_sum M N).choose_spec.1.2

/-- The frames of the ends of a disjoint union are carried from frames of the ends of the parts. -/
theorem mem_freeEndFrames_sum {M : SpinLinkedBordism S T} {N : SpinLinkedBordism S' T'}
    {p : _root_.Manifold.OrientedFrameBundle
      (M.toLinkedBordism.sumOver N.toLinkedBordism).freeOrientation}
    (hp : p ∈ (M.toLinkedBordism.sumOver N.toLinkedBordism).freeEndFrames) :
    (∃ a ∈ M.freeEndFrames,
        push (M.preserves_sumInlFree N.toLinkedBordism) (M.contMDiff_sumInlFree _) a = p) ∨
      ∃ b ∈ N.freeEndFrames,
        push (M.preserves_sumInrFree N.toLinkedBordism) (M.contMDiff_sumInrFree _) b = p := by
  rcases hp with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases PathTransport.exists_frame_sum r with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨a, rfl⟩, M.toLinkedBordism.push_sumInlFree_inFreeFrame _ a⟩
    · exact Or.inr ⟨_, Or.inl ⟨b, rfl⟩, M.toLinkedBordism.push_sumInrFree_inFreeFrame _ b⟩
  · rcases PathTransport.exists_frame_sum r with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨a, rfl⟩, M.toLinkedBordism.push_sumInlFree_outFreeFrame _ a⟩
    · exact Or.inr ⟨_, Or.inr ⟨b, rfl⟩, M.toLinkedBordism.push_sumInrFree_outFreeFrame _ b⟩

/-- A structure on the complement in a disjoint union that pulls back to both parts relative to
their ends is isomorphic, relative to the ends, to one that restricts exactly to them. -/
theorem isPullback_id_sum {M : SpinLinkedBordism S T} {N : SpinLinkedBordism S' T'}
    {q₀ q : _root_.Manifold.RigidSpinStructure
      (M.toLinkedBordism.sumOver N.toLinkedBordism).freeOrientation}
    (h₀ : _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInlFree N.toLinkedBordism)
      (M.contMDiff_sumInlFree _) q₀ = M.spin)
    (h₀' : _root_.Manifold.RigidSpinStructure.comap (M.preserves_sumInrFree N.toLinkedBordism)
      (M.contMDiff_sumInrFree _) q₀ = N.spin)
    (h₁ : M.spin.IsPullback (M.sumInlFree N.toLinkedBordism) q M.freeEndFrames)
    (h₂ : N.spin.IsPullback (M.sumInrFree N.toLinkedBordism) q N.freeEndFrames) :
    q₀.IsPullback id q (M.toLinkedBordism.sumOver N.toLinkedBordism).freeEndFrames := by
  classical
  have hP₁ := M.preserves_sumInlFree N.toLinkedBordism
  have hC₁ := M.contMDiff_sumInlFree N.toLinkedBordism
  have hP₂ := M.preserves_sumInrFree N.toLinkedBordism
  have hC₂ := M.contMDiff_sumInrFree N.toLinkedBordism
  obtain ⟨k, hk, hk₁, e₁⟩ := h₁.exists_gauge_eq_comap hP₁ hC₁
    (_root_.Manifold.OrientedFrameBundle.isEmbedding_push hP₁ hC₁
      (M.isClosedEmbedding_sumInlFree _).isEmbedding).injective
  obtain ⟨l, hl, hl₁, e₂⟩ := h₂.exists_gauge_eq_comap hP₂ hC₂
    (_root_.Manifold.OrientedFrameBundle.isEmbedding_push hP₂ hC₂
      (M.isClosedEmbedding_sumInrFree _).isEmbedding).injective
  have hne : ∀ a b, push hP₁ hC₁ a ≠ push hP₂ hC₂ b := fun a b e =>
    Sum.inl_ne_inr (congrArg Subtype.val (congrArg proj e))
  have hkb : ∀ b, k (push hP₂ hC₂ b) = 1 := fun b => hk₁ _ fun ⟨a, ha⟩ => hne a b ha
  have hla : ∀ a, l (push hP₁ hC₁ a) = 1 := fun a => hl₁ _ fun ⟨b, hb⟩ => hne a b hb.symm
  have e : q₀ = q.gauge fun p => k p * l p := by
    refine ((existsUnique_sum M N).unique ⟨?_, ?_⟩ ⟨h₀, h₀'⟩).symm
    · refine Eq.trans (_root_.Manifold.RigidSpinStructure.transport_injective ?_) e₁.symm
      simp only [_root_.Manifold.RigidSpinStructure.transport_comap,
        _root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.comap_gauge]
      exact congrArg _ (funext fun a => by simp only [comp_apply, hla, mul_one])
    · refine Eq.trans (_root_.Manifold.RigidSpinStructure.transport_injective ?_) e₂.symm
      simp only [_root_.Manifold.RigidSpinStructure.transport_comap,
        _root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.comap_gauge]
      exact congrArg _ (funext fun a => by simp only [comp_apply, hkb, one_mul])
  refine _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨_, fun p hp => ?_, e⟩
  rcases mem_freeEndFrames_sum hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [hk a ha, hla, one_mul]
  · rw [hkb, hl b hb, one_mul]

/-- A diffeomorphism from a disjoint union that preserves orientation, collars and framed points is
an equivalence once it pulls a structure isomorphic to that of the target back to both parts. -/
theorem isEquivalent_sum (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T')
    (K : SpinLinkedBordism (S.disjointUnion S') (T.disjointUnion T'))
    (hw : (M.sum N).weight = K.weight)
    (φ : (M.sum N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier)
    (hφ : (M.sum N).bordism.orientationB.Preserves K.bordism.orientationB φ)
    (hin : ∀ x, φ ∘ (M.sum N).bordism.inCollar =ᶠ[𝓝 (x, 0)] K.bordism.inCollar)
    (hout : ∀ y, φ ∘ (M.sum N).bordism.outCollar =ᶠ[𝓝 (y, 0)] K.bordism.outCollar)
    (hl : tangentMap (collarModel 2) (collarModel 2) φ '' (M.sum N).link.support =
      K.link.support)
    (q : _root_.Manifold.RigidSpinStructure K.freeOrientation)
    (hq : q.IsPullback id K.spin K.freeEndFrames) {f₁ : M.linkFree → K.linkFree}
    (hf₁ : ∀ x, (f₁ x : K.bordism.carrier) = φ (Sum.inl x.1))
    (h₁ : M.spin.IsPullback f₁ q M.freeEndFrames) {f₂ : N.linkFree → K.linkFree}
    (hf₂ : ∀ x, (f₂ x : K.bordism.carrier) = φ (Sum.inr x.1))
    (h₂ : N.spin.IsPullback f₂ q N.freeEndFrames) : (M.sum N).IsEquivalent K := by
  have hK : ∀ x ∈ (M.sum N).linkFree, φ x ∈ K.linkFree := fun x hx =>
    mem_linkFree_of_image_support φ hl hx
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hP : (M.sum N).freeOrientation.Preserves K.freeOrientation
      (_root_.Manifold.opensMap φ hK) :=
    _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  have e₁ : _root_.Manifold.opensMap φ hK ∘ M.sumInlFree N.toLinkedBordism = f₁ :=
    funext fun x => Subtype.ext (hf₁ x).symm
  have e₂ : _root_.Manifold.opensMap φ hK ∘ M.sumInrFree N.toLinkedBordism = f₂ :=
    funext fun x => Subtype.ext (hf₂ x).symm
  have hP₁ : M.freeOrientation.Preserves K.freeOrientation f₁ :=
    e₁ ▸ hP.comp (M.preserves_sumInlFree N.toLinkedBordism) (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_sumInlFree N.toLinkedBordism).mdifferentiable one_ne_zero)
  have hP₂ : N.freeOrientation.Preserves K.freeOrientation f₂ :=
    e₂ ▸ hP.comp (M.preserves_sumInrFree N.toLinkedBordism) (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_sumInrFree N.toLinkedBordism).mdifferentiable one_ne_zero)
  have hi := isPullback_id_sum (M := M) (N := N)
    (q := _root_.Manifold.RigidSpinStructure.comap hP hC q) (comap_sum_inl M N) (comap_sum_inr M N)
    (h₁.comap_right (M.preserves_sumInlFree _) hP hP₁ (M.contMDiff_sumInlFree _) hC e₁)
    (h₂.comap_right (M.preserves_sumInrFree _) hP hP₂ (M.contMDiff_sumInrFree _) hC e₂)
  refine ⟨hw, φ, hK, hφ, hin, hout, hl, ?_⟩
  have hb : (_root_.Manifold.RigidSpinStructure.comap hP hC q).IsPullback
      (_root_.Manifold.opensMap φ hK) K.spin (M.sum N).freeEndFrames :=
    ((_root_.Manifold.RigidSpinStructure.isPullback_comap hP hC q).mono (subset_univ _)).comp hP
      (_root_.Manifold.Orientation.Preserves.id _) hP hC contMDiff_id hq
      fun p hp => push_mem_freeEndFrames hφ hc hK hin hout hp
  exact hi.comp (_root_.Manifold.Orientation.Preserves.id _) hP hP contMDiff_id hC hb
    fun p hp => by rwa [_root_.Manifold.OrientedFrameBundle.push_id]

/-- **Disjoint union respects equivalence.** -/
theorem IsEquivalent.sum {M M' : SpinLinkedBordism S T} {N N' : SpinLinkedBordism S' T'}
    (h : M.IsEquivalent M') (h' : N.IsEquivalent N') :
    (M.sum N).IsEquivalent (M'.sum N') := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  obtain ⟨hw', ψ, hK', hψ, hin', hout', hl', hq'⟩ := h'
  let Φ : (M.sum N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M'.sum N').bordism.carrier := φ.sumCongr ψ
  have hΦ : (M.sum N).bordism.orientationB.Preserves (M'.sum N').bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ).sumMap
        ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hψ)
        (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp)))
  have hc₁ : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hc₂ : ContMDiff (collarModel 2) (collarModel 2) 1 ψ := ψ.contMDiff.of_le (by simp)
  refine isEquivalent_sum M N (M'.sum N') (show M.weight + N.weight = _ by rw [hw, hw']; rfl)
    Φ hΦ (Bordism.eventuallyEq_sumProdMap hin hin') (Bordism.eventuallyEq_sumProdMap hout hout')
    ?_ (M'.sum N').spin (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M'.sumInlFree N'.toLinkedBordism ∘ _root_.Manifold.opensMap φ hK) (fun _ => rfl) ?_
    (f₂ := M'.sumInrFree N'.toLinkedBordism ∘ _root_.Manifold.opensMap ψ hK') (fun _ => rfl) ?_
  · refine (LinkedBordism.image_support_sum M.toLinkedBordism N.toLinkedBordism
      fun x _ => Φ.mdifferentiable (by simp) x).trans ?_
    refine Eq.trans (congrArg₂ _ ?_ ?_)
      (M'.toLinkedBordism.support_sumOver N'.toLinkedBordism).symm
    · rw [← hl]
      exact (image_image_tangentMap (fun _ _ => φ.mdifferentiable (by simp) _) fun _ _ =>
        ((M'.bordism.contMDiff_one_sumOver_inl N'.bordism).mdifferentiable one_ne_zero) _).symm
    · rw [← hl']
      exact (image_image_tangentMap (fun _ _ => ψ.mdifferentiable (by simp) _) fun _ _ =>
        ((M'.bordism.contMDiff_one_sumOver_inr N'.bordism).mdifferentiable one_ne_zero) _).symm
  · have hP := _root_.Manifold.Orientation.Preserves.opensMap hc₁ hK fun x _ => hφ x
    have hC := _root_.Manifold.contMDiff_opensMap hc₁ hK
    exact hq.comp hP (M'.preserves_sumInlFree _) ((M'.preserves_sumInlFree _).comp hP
      ((M'.contMDiff_sumInlFree _).mdifferentiable one_ne_zero) (hC.mdifferentiable one_ne_zero))
      hC (M'.contMDiff_sumInlFree _)
      (comap_sum_inl M' N' ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _)
      fun p _ => mem_univ _
  · have hP := _root_.Manifold.Orientation.Preserves.opensMap hc₂ hK' fun x _ => hψ x
    have hC := _root_.Manifold.contMDiff_opensMap hc₂ hK'
    exact hq'.comp hP (M'.preserves_sumInrFree _) ((M'.preserves_sumInrFree _).comp hP
      ((M'.contMDiff_sumInrFree _).mdifferentiable one_ne_zero) (hC.mdifferentiable one_ne_zero))
      hC (M'.contMDiff_sumInrFree _)
      (comap_sum_inr M' N' ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _)
      fun p _ => mem_univ _

end Canon.SpinLinkedBordism

end
