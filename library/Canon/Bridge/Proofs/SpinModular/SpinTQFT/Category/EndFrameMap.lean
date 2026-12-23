/-
Frames of the ends under maps of bordisms that move the ends by maps of surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Basic

/-!
# End frames under maps of the ends

A map of bordisms that carries a collar to a collar, moved by an orientation-preserving map of the
surfaces, carries the frame made from a frame of the end to the frame made from its image.

## Main results

* `Manifold.OrientedFrameBundle.push_pushMap_slice`
* `push_inFreeFrame_map`, `push_outFreeFrame_map`: the same for the complements of links.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace Manifold.OrientedFrameBundle

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P P' : Type v} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  [TopologicalSpace P'] [ChartedSpace G P'] [IsManifold J 1 P']
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W W' : Type v} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  [TopologicalSpace W'] [ChartedSpace K W'] [IsManifold L 1 W']
  {oR : Orientation I R} {oP : Orientation J P} {oP' : Orientation J P'}
  {o : Orientation L W} {o' : Orientation L W'}
  {c : R × P → W} {c' : R × P' → W'} {g : P → P'} {f : W → W'}

/-- Slice frames carried by `c` and then by `f` are those carried by `c'` from the images under
`g`, where `f ∘ c` is `c'` after `g`. -/
theorem push_pushMap_slice (hg : oP.Preserves oP' g) (hgd : ContMDiff J J 1 g)
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (h : finrank ℝ (E × F) = finrank ℝ D) (hc' : (oR.prod oP').Preserves o' c')
    (hcd' : ContMDiff (I.prod J) L 1 c') (hf : o.Preserves o' f) (hfd : ContMDiff L L 1 f)
    (r : R) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I r)) (hb : b.orientation = oR.toFun r)
    (p : OrientedFrameBundle oP) (he : f ∘ c =ᶠ[𝓝 (r, p.1.1)] c' ∘ Prod.map id g) :
    push hf hfd (pushMap hc hcd h (slice oP r b hb p)) =
      pushMap hc' hcd' h (slice oP' r b hb (push hg hgd p)) := by
  refine Subtype.ext (Prod.ext he.self_of_nhds (funext fun k => ?_))
  show tangentMap L L f (tangentMap (I.prod J) L c
      ((slice oP r b hb p).1.2 (Fin.cast h.symm k))) =
    tangentMap (I.prod J) L c' ((slice oP' r b hb (push hg hgd p)).1.2 (Fin.cast h.symm k))
  have hP : MDifferentiable J J g := hgd.mdifferentiable one_ne_zero
  have hd : ∀ a w, tangentMap (I.prod J) (I.prod J) (Prod.map id g)
      ⟨(r, p.1.1), ((a : E), (w : F))⟩ = ⟨(r, g p.1.1), (a, mfderiv J J g p.1.1 w)⟩ := fun a w => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (I.prod J) (I.prod J) (Prod.map id g) (r, p.1.1) (a, w) = _
    refine (DFunLike.congr_fun (mfderiv_prodMap mdifferentiableAt_id (hP p.1.1)) (a, w)).trans ?_
    simp only [mfderiv_id]
    rfl
  rw [← tangentMap_comp_at _ (hfd.mdifferentiable one_ne_zero _)
    (hcd.mdifferentiable one_ne_zero _)]
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective (Fin.cast h.symm k)
  rw [← hl]
  cases l with
  | inl i =>
    rw [slice_inl, slice_inl, Canon.tangentMap_eq_of_eventuallyEq he,
      tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _)
        ((mdifferentiable_id.prodMap hP) _)]
    exact congrArg (tangentMap (I.prod J) L c')
      ((hd _ _).trans (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl (map_zero _)))))
  | inr i =>
    rw [slice_inr, slice_inr, Canon.tangentMap_eq_of_eventuallyEq he,
      tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _)
        ((mdifferentiable_id.prodMap hP) _)]
    refine congrArg (tangentMap (I.prod J) L c')
      ((hd _ _).trans (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl ?_))))
    obtain ⟨c₀, -, hv⟩ := p.2
    show mfderiv J J g p.1.1 (p.1.2 i).2 = mfderiv J J g (p.1.2 i).proj (p.1.2 i).2
    rw [show (p.1.2 i).proj = p.1.1 from congrArg Bundle.TotalSpace.proj (hv i)]

end Manifold.OrientedFrameBundle

namespace Canon

open Manifold.OrientedFrameBundle

variable {S T S' T' : BordismB.ExtendedSurface}

namespace LinkedBordism

variable {M : LinkedBordism S.toOther T.toOther} {N : LinkedBordism S'.toOther T'.toOther}
  {f : M.bordism.carrier → N.bordism.carrier}

/-- A map carrying the incoming collar to the incoming collar, moved by `g`, carries the incoming
frames to the incoming frames, moved by `g`. -/
theorem push_inFreeFrame_map (hf : M.bordism.orientationB.Preserves N.bordism.orientationB f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    (hK : ∀ x ∈ M.linkFree, f x ∈ N.linkFree) {g : S.surface.carrier → S'.surface.carrier}
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hin : ∀ x, f ∘ M.bordism.inCollar =ᶠ[𝓝 (x, 0)] N.bordism.inCollar ∘ Prod.map g id)
    (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    push (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hf x)
        (_root_.Manifold.contMDiff_opensMap hc hK) (M.inFreeFrame p) =
      N.inFreeFrame (push hg hgd p) := by
  refine (isEmbedding_push_val _ N.linkFree).injective ?_
  refine (push_val_push_opensMap hc hK hf _).trans
    (((congrArg (push hf hc) (push_toPart M.bordism.inFrame _ p)).trans ?_).trans
      (push_toPart N.bordism.inFrame _ (push hg hgd p)).symm)
  exact push_pushMap_slice hg hgd M.bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq N.bordism.preserves_inCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap N.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le
      (by simp)) hf hc 0 _ BordismB.orientation_halfLineBasis p
    ((continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0) rfl).eventually
      (hin p.1.1))

/-- A map carrying the outgoing collar to the outgoing collar, moved by `g`, carries the outgoing
frames to the outgoing frames, moved by `g`. -/
theorem push_outFreeFrame_map (hf : M.bordism.orientationB.Preserves N.bordism.orientationB f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    (hK : ∀ x ∈ M.linkFree, f x ∈ N.linkFree) {g : T.surface.carrier → T'.surface.carrier}
    (hg : T.surface.orientation.Preserves T'.surface.orientation g)
    (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hout : ∀ x, f ∘ M.bordism.outCollar =ᶠ[𝓝 (x, 0)] N.bordism.outCollar ∘ Prod.map g id)
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    push (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hf x)
        (_root_.Manifold.contMDiff_opensMap hc hK) (M.outFreeFrame p) =
      N.outFreeFrame (push hg hgd p) := by
  refine (isEmbedding_push_val _ N.linkFree).injective ?_
  refine (push_val_push_opensMap hc hK hf _).trans
    (((congrArg (push hf hc) (push_toPart M.bordism.outFrame _ p)).trans ?_).trans
      (push_toPart N.bordism.outFrame _ (push hg hgd p)).symm)
  exact push_pushMap_slice hg hgd M.bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap M.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
      (by simp)) Bordism.finrank_collar_eq N.bordism.preserves_outCollar_swap
    ((Bordism.isLocalDiffeomorph_comp_swap N.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le
      (by simp)) hf hc 0 _ BordismB.orientation_negHalfLineBasis p
    ((continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0) rfl).eventually
      (hout p.1.1))

end LinkedBordism

end Canon

end
