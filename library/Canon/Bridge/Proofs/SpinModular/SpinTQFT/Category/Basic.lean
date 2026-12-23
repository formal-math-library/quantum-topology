/-
Spin bordisms with framed links, the spin structure on the complement of the link.
-/
import Canon.Bordism.SpinBordism
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.EndFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Twisted
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Spin linked bordisms

A spin linked bordism between spin surfaces is a weighted bordism with a framed link and a spin
structure in rigid form on the complement of the link, which restricts exactly to those of the
surfaces on the frames made from the ends and is twisted at every point of the link.  Two of them
are equivalent when their weights agree and an orientation-preserving diffeomorphism, equal to
the collars near the ends, carries framed points to framed points and pulls one spin structure
back to the other by an isomorphism that fixes the marks over the frames of the ends.

## Main definitions

* `Canon.SpinLinkedBordism S T`, with `IsEquivalent`.

## Main results

* `Canon.SpinLinkedBordism.IsEquivalent.refl`, `symm`, `trans`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

namespace LinkedBordism

/-- The complement of the link. -/
def linkFree {X Y : ExtendedSurface} (M : LinkedBordism X Y) : Opens M.bordism.carrier :=
  ⟨(M.link.image)ᶜ, by
    rw [M.link.image_eq_iUnion, isOpen_compl_iff]
    exact isClosed_iUnion_of_finite M.link.isClosed_range_curve⟩

@[simp]
theorem mem_linkFree {X Y : ExtendedSurface} {M : LinkedBordism X Y} {x : M.bordism.carrier} :
    x ∈ M.linkFree ↔ x ∉ M.link.image :=
  Iff.rfl

/-- The orientation of the complement of the link. -/
abbrev freeOrientation {X Y : ExtendedSurface} (M : LinkedBordism X Y) :
    Manifold.Orientation (collarModel 2) M.linkFree :=
  M.bordism.orientationB.restrictOpens M.linkFree

variable {S T : BordismB.ExtendedSurface}

/-- The frames of the complement made from the frames of the incoming end. -/
def inFreeFrame (M : LinkedBordism S.toOther T.toOther) :
    C(Manifold.OrientedFrameBundle S.surface.orientation,
      Manifold.OrientedFrameBundle M.freeOrientation) :=
  toPart (U := M.linkFree) M.bordism.inFrame fun p h =>
    (notMem_zeroSections M.bordism (M.link_subset_interior h)).1 ⟨p.1.1, rfl⟩

/-- The frames of the complement made from the frames of the outgoing end. -/
def outFreeFrame (M : LinkedBordism S.toOther T.toOther) :
    C(Manifold.OrientedFrameBundle T.surface.orientation,
      Manifold.OrientedFrameBundle M.freeOrientation) :=
  toPart (U := M.linkFree) M.bordism.outFrame fun p h =>
    (notMem_zeroSections M.bordism (M.link_subset_interior h)).2 ⟨p.1.1, rfl⟩

/-- The frames of the complement made from the frames of the two ends. -/
def freeEndFrames (M : LinkedBordism S.toOther T.toOther) :
    Set (Manifold.OrientedFrameBundle M.freeOrientation) :=
  range M.inFreeFrame ∪ range M.outFreeFrame

end LinkedBordism

/-- A **spin linked bordism**: a linked bordism with a rigid spin structure on the complement of
the link that restricts exactly to the spin structures of the ends and is twisted on the link. -/
structure SpinLinkedBordism (S T : BordismB.ExtendedSpinSurface) extends
    LinkedBordism S.toExtendedSurface.toOther T.toExtendedSurface.toOther where
  /-- The spin structure on the complement of the link. -/
  spin : Manifold.RigidSpinStructure toLinkedBordism.freeOrientation
  restricts_in : spin.transport.comap toLinkedBordism.inFreeFrame = S.spin.transport
  restricts_out : spin.transport.comap toLinkedBordism.outFreeFrame = T.spin.transport
  twisted : ∀ x ∈ toLinkedBordism.link.image, spin.IsTwistedAt x

/-- Near-equal maps carry a frame to one frame. -/
theorem pushMap_pushMap_eq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ E' H'}
    {P : Type*} {W W' : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
    [TopologicalSpace W] [ChartedSpace H' W] [IsManifold I 1 W] [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I 1 W'] {oP : Manifold.Orientation J P}
    {o : Manifold.Orientation I W} {o' : Manifold.Orientation I W'} {c : P → W} {c' : P → W'}
    {f : W → W'} (hc : oP.Preserves o c) (hcd : ContMDiff J I 1 c) (h : finrank ℝ E = finrank ℝ E')
    (hc' : oP.Preserves o' c') (hcd' : ContMDiff J I 1 c') (hf : o.Preserves o' f)
    (hfd : ContMDiff I I 1 f) (p : Manifold.OrientedFrameBundle oP)
    (he : f ∘ c =ᶠ[𝓝 (proj p)] c') :
    push hf hfd (pushMap hc hcd h p) = pushMap hc' hcd' h p := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine Subtype.ext (Prod.ext he.self_of_nhds (funext fun i => ?_))
  show tangentMap I I f (tangentMap J I c (p.1.2 _)) = tangentMap J I c' (p.1.2 _)
  refine (tangentMap_comp_at _ (hfd.mdifferentiable one_ne_zero _)
    (hcd.mdifferentiable one_ne_zero _)).symm.trans (tangentMap_eq_of_eventuallyEq ?_)
  simp only [Fin.cast_eq_self, hv]
  exact he

namespace SpinLinkedBordism

variable {S T : BordismB.ExtendedSpinSurface}

/-- Equal weights and an orientation-preserving diffeomorphism equal to the collars near the ends
that carries framed points to framed points and pulls the spin structure back relative to the
frames of the ends. -/
def IsEquivalent (M N : SpinLinkedBordism S T) : Prop :=
  M.weight = N.weight ∧
    ∃ (φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.bordism.carrier)
      (hK : ∀ x ∈ M.linkFree, φ x ∈ N.linkFree),
      M.bordism.orientationB.Preserves N.bordism.orientationB φ ∧
      (∀ x, φ ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar) ∧
      (∀ y, φ ∘ M.bordism.outCollar =ᶠ[𝓝 (y, 0)] N.bordism.outCollar) ∧
      tangentMap (collarModel 2) (collarModel 2) φ '' M.link.support = N.link.support ∧
      M.spin.IsPullback (Manifold.opensMap φ hK) N.spin M.freeEndFrames

/-- A diffeomorphism carrying framed points to framed points carries the complement of the link
to the complement. -/
theorem mem_linkFree_of_image_support {X Y : ExtendedSurface} {M N : LinkedBordism X Y}
    (φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.bordism.carrier)
    (h : tangentMap (collarModel 2) (collarModel 2) φ '' M.link.support = N.link.support)
    {x : M.bordism.carrier} (hx : x ∈ M.linkFree) : φ x ∈ N.linkFree := by
  rintro ⟨v, hv, hvx⟩
  rw [← h] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact hx ⟨w, hw, φ.injective hvx⟩

/-- A map agreeing with the collars carries the frames of the ends to those of the ends. -/
theorem push_inFreeFrame {S T : BordismB.ExtendedSurface}
    {M : LinkedBordism S.toOther T.toOther} {T' : BordismB.ExtendedSurface}
    {N : LinkedBordism S.toOther T'.toOther} {f : M.bordism.carrier → N.bordism.carrier}
    (hf : M.bordism.orientationB.Preserves N.bordism.orientationB f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    (hK : ∀ x ∈ M.linkFree, f x ∈ N.linkFree)
    (hin : ∀ x, f ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar)
    (p : Manifold.OrientedFrameBundle S.surface.orientation) :
    push (Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hf x)
        (Manifold.contMDiff_opensMap hc hK) (M.inFreeFrame p) = N.inFreeFrame p := by
  refine (Manifold.OrientedFrameBundle.isEmbedding_push_val _ N.linkFree).injective ?_
  refine (push_val_push_opensMap hc hK hf _).trans
    (((congrArg (push hf hc) (push_toPart M.bordism.inFrame _ p)).trans ?_).trans
      (push_toPart N.bordism.inFrame _ p).symm)
  exact pushMap_pushMap_eq M.bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq N.bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap N.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
      (by simp)) hf hc _
    ((continuous_swap.tendsto' _ ((p.1.1, 0) : _ × EuclideanHalfSpace 1) rfl).eventually
      (hin p.1.1))

/-- A map agreeing with the collars carries the frames of the outgoing end to those of it. -/
theorem push_outFreeFrame {S T : BordismB.ExtendedSurface}
    {M : LinkedBordism S.toOther T.toOther} {S' : BordismB.ExtendedSurface}
    {N : LinkedBordism S'.toOther T.toOther} {f : M.bordism.carrier → N.bordism.carrier}
    (hf : M.bordism.orientationB.Preserves N.bordism.orientationB f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    (hK : ∀ x ∈ M.linkFree, f x ∈ N.linkFree)
    (hout : ∀ x, f ∘ M.bordism.outCollar =ᶠ[𝓝 (x, 0)] N.bordism.outCollar)
    (p : Manifold.OrientedFrameBundle T.surface.orientation) :
    push (Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hf x)
        (Manifold.contMDiff_opensMap hc hK) (M.outFreeFrame p) = N.outFreeFrame p := by
  refine (Manifold.OrientedFrameBundle.isEmbedding_push_val _ N.linkFree).injective ?_
  refine (push_val_push_opensMap hc hK hf _).trans
    (((congrArg (push hf hc) (push_toPart M.bordism.outFrame _ p)).trans ?_).trans
      (push_toPart N.bordism.outFrame _ p).symm)
  exact pushMap_pushMap_eq M.bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq N.bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap N.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
      (by simp)) hf hc _
    ((continuous_swap.tendsto' _ ((p.1.1, 0) : _ × EuclideanHalfSpace 1) rfl).eventually
      (hout p.1.1))

/-- A diffeomorphism agreeing with the collars carries end frames to end frames. -/
theorem push_mem_freeEndFrames {M N : SpinLinkedBordism S T}
    {f : M.bordism.carrier → N.bordism.carrier}
    (hf : M.bordism.orientationB.Preserves N.bordism.orientationB f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    (hK : ∀ x ∈ M.linkFree, f x ∈ N.linkFree)
    (hin : ∀ x, f ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar)
    (hout : ∀ x, f ∘ M.bordism.outCollar =ᶠ[𝓝 (x, 0)] N.bordism.outCollar)
    {p : Manifold.OrientedFrameBundle M.freeOrientation} (hp : p ∈ M.freeEndFrames) :
    push (Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hf x)
        (Manifold.contMDiff_opensMap hc hK) p ∈ N.freeEndFrames := by
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨q, (push_inFreeFrame hf hc hK hin q).symm⟩
  · exact Or.inr ⟨q, (push_outFreeFrame hf hc hK hout q).symm⟩

/-- Every spin linked bordism is equivalent to itself. -/
theorem IsEquivalent.refl (M : SpinLinkedBordism S T) : M.IsEquivalent M :=
  ⟨rfl, Diffeomorph.refl _ _ _, fun _ h => h, Manifold.Orientation.Preserves.id _,
    fun _ => .rfl, fun _ => .rfl, by
      show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = _
      rw [tangentMap_id, image_id],
    Manifold.RigidSpinStructure.isPullback_id _ _⟩

/-- Equivalence is symmetric. -/
theorem IsEquivalent.symm {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N) :
    N.IsEquivalent M := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  have hd := φ.mdifferentiable (by simp)
  have hd' := φ.symm.mdifferentiable (by simp)
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (collarModel 2) (collarModel 2) 1 φ.symm := φ.symm.contMDiff.of_le (by simp)
  have hφ' : N.bordism.orientationB.Preserves M.bordism.orientationB φ.symm :=
    hφ.of_inverse φ.apply_symm_apply hd hd'
  have hl' : tangentMap (collarModel 2) (collarModel 2) φ.symm '' N.link.support =
      M.link.support := by
    rw [← hl, image_image_tangentMap (fun _ _ => hd _) fun _ _ => hd' _,
      show φ.symm ∘ φ = id from funext φ.symm_apply_apply, tangentMap_id, image_id]
  have hK' : ∀ x ∈ N.linkFree, φ.symm x ∈ M.linkFree := fun x hx =>
    mem_linkFree_of_image_support φ.symm hl' hx
  have hin' : ∀ x, φ.symm ∘ N.bordism.inCollar =ᶠ[𝓝 (x, 0)] M.bordism.inCollar :=
    fun x => (hin x).mono fun p hp => φ.symm_apply_eq.2 hp.symm
  have hout' : ∀ y, φ.symm ∘ N.bordism.outCollar =ᶠ[𝓝 (y, 0)] M.bordism.outCollar :=
    fun y => (hout y).mono fun p hp => φ.symm_apply_eq.2 hp.symm
  refine ⟨hw.symm, φ.symm, hK', hφ', hin', hout', hl',
    (hq.symm (Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
      (Manifold.Orientation.Preserves.opensMap hc' hK' fun x _ => hφ' x)
      (Manifold.contMDiff_opensMap hc hK) (Manifold.contMDiff_opensMap hc' hK')
      (fun x => Subtype.ext (φ.apply_symm_apply _))
      fun x => Subtype.ext (φ.symm_apply_apply _)).mono ?_⟩
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact ⟨_, Or.inl ⟨p, rfl⟩, push_inFreeFrame hφ hc hK hin p⟩
  · exact ⟨_, Or.inr ⟨p, rfl⟩, push_outFreeFrame hφ hc hK hout p⟩

/-- Equivalence is transitive. -/
theorem IsEquivalent.trans {M N P : SpinLinkedBordism S T} (h : M.IsEquivalent N)
    (h' : N.IsEquivalent P) : M.IsEquivalent P := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  obtain ⟨hw', ψ, hK', hψ, hin', hout', hl', hq'⟩ := h'
  have hd := φ.mdifferentiable (by simp)
  have hd' := ψ.mdifferentiable (by simp)
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (collarModel 2) (collarModel 2) 1 ψ := ψ.contMDiff.of_le (by simp)
  refine ⟨hw.trans hw', φ.trans ψ, fun x hx => hK' _ (hK x hx), hψ.comp hφ hd' hd,
    fun x => ?_, fun y => ?_, ?_, ?_⟩
  · filter_upwards [hin x, hin' x] with p hp hp'
    simp_all
  · filter_upwards [hout y, hout' y] with p hp hp'
    simp_all
  · show tangentMap (collarModel 2) (collarModel 2) (ψ ∘ φ) '' _ = _
    rw [← image_image_tangentMap (fun _ _ => hd _) fun _ _ => hd' _, hl, hl']
  · exact hq.comp (Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
      (Manifold.Orientation.Preserves.opensMap hc' hK' fun x _ => hψ x)
      (Manifold.Orientation.Preserves.opensMap (hc'.comp hc) (fun x hx => hK' _ (hK x hx))
        fun x _ => hψ.comp hφ hd' hd x)
      (Manifold.contMDiff_opensMap hc hK) (Manifold.contMDiff_opensMap hc' hK') hq'
      fun p hp => push_mem_freeEndFrames hφ hc hK hin hout hp

end SpinLinkedBordism

end Canon

end
