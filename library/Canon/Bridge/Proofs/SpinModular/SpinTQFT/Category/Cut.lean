/-
Spin linked bordisms cut along a surface.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Restriction

/-!
# Cutting

A spin linked bordism whose manifold is a composite of two linked bordisms without links is a
composite of spin linked bordisms, the middle surface with the restricted spin structure.

## Main results

* `Canon.SpinLinkedBordism.exists_cut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T : BordismB.ExtendedSpinSurface} {U : BordismB.ExtendedSurface}

/-- **A spin linked bordism is cut by a decomposition of its manifold.** -/
theorem exists_cut (X : SpinLinkedBordism S T)
    (m : LinkedBordism S.toExtendedSurface.toOther U.toOther)
    (n : LinkedBordism U.toOther T.toExtendedSurface.toOther) (hm : m.link.support = ∅)
    (hn : n.link.support = ∅) (hw : (m.comp n).weight = X.weight)
    (φ : (m.comp n).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ X.bordism.carrier)
    (hφ : (m.comp n).bordism.orientationB.Preserves X.bordism.orientationB φ)
    (hin : ∀ x, φ ∘ (m.comp n).bordism.inCollar =ᶠ[𝓝 (x, 0)] X.bordism.inCollar)
    (hout : ∀ y, φ ∘ (m.comp n).bordism.outCollar =ᶠ[𝓝 (y, 0)] X.bordism.outCollar)
    (hl : X.link.support = ∅) :
    ∃ (σ : _root_.Manifold.RigidSpinStructure U.surface.orientation)
      (M : SpinLinkedBordism S ⟨U, σ⟩) (N : SpinLinkedBordism ⟨U, σ⟩ T),
      M.toLinkedBordism = m ∧ N.toLinkedBordism = n ∧ (M.comp N).IsEquivalent X := by
  have hK : ∀ x ∈ (m.comp n).linkFree, φ x ∈ X.linkFree := fun x _ => by
    rintro ⟨v, hv, -⟩
    rw [hl] at hv
    exact hv
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hP := _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  let q := _root_.Manifold.RigidSpinStructure.comap hP hC X.spin
  let qm := _root_.Manifold.RigidSpinStructure.comap (m.preserves_inlFree n) (m.contMDiff_inlFree n) q
  let qn := _root_.Manifold.RigidSpinStructure.comap (m.preserves_inrFree n) (m.contMDiff_inrFree n) q
  let σ := n.restrictIn qn
  have htw : ∀ {A B : ExtendedSurface} (L : LinkedBordism A B), L.link.support = ∅ →
      L.link.image = ∅ := fun L h => by rw [FramedLink.image, h, image_empty]
  let M : SpinLinkedBordism S ⟨U, σ⟩ :=
    { toLinkedBordism := m
      spin := qm
      restricts_in := by
        refine Eq.trans ?_ X.restricts_in
        simp only [qm, q, _root_.Manifold.RigidSpinStructure.transport_comap,
          ← PathTransport.comap_comp]
        refine congrArg _ (ContinuousMap.ext fun p => ?_)
        exact (congrArg (push hP hC) (m.pushInl_inFreeFrame n p)).trans
          (push_inFreeFrame hφ hc hK hin p)
      restricts_out := by
        show qm.transport.comap m.outFreeFrame = (n.restrictIn qn).transport
        simp only [qm, qn, LinkedBordism.transport_restrictIn,
          _root_.Manifold.RigidSpinStructure.transport_comap, ← PathTransport.comap_comp]
        refine congrArg _ (ContinuousMap.ext fun p => ?_)
        exact m.pushInl_outFreeFrame n p
      twisted := fun x hx => absurd hx (by rw [htw m hm]; exact notMem_empty x) }
  let N : SpinLinkedBordism ⟨U, σ⟩ T :=
    { toLinkedBordism := n
      spin := qn
      restricts_in := rfl
      restricts_out := by
        refine Eq.trans ?_ X.restricts_out
        simp only [qn, q, _root_.Manifold.RigidSpinStructure.transport_comap,
          ← PathTransport.comap_comp]
        refine congrArg _ (ContinuousMap.ext fun p => ?_)
        exact (congrArg (push hP hC) (m.pushInr_outFreeFrame n p)).trans
          (push_outFreeFrame hφ hc hK hout p)
      twisted := fun x hx => absurd hx (by rw [htw n hn]; exact notMem_empty x) }
  refine ⟨σ, M, N, rfl, rfl, isEquivalent_comp M N X hw φ hφ hin hout ?_ X.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := _root_.Manifold.opensMap φ hK ∘ m.inlFree n) (fun _ => rfl) ?_
    (f₂ := _root_.Manifold.opensMap φ hK ∘ m.inrFree n) (fun _ => rfl) ?_⟩
  · rw [hl, show (M.comp N).link.support = ∅ from
      (LinkedBordism.support_comp m n).trans (by simp [hm, hn]; rfl)]
    exact image_empty _
  · exact ((_root_.Manifold.RigidSpinStructure.isPullback_comap (m.preserves_inlFree n)
      (m.contMDiff_inlFree n) q).mono (subset_univ _)).comp (m.preserves_inlFree n) hP
      (hP.comp (m.preserves_inlFree n) (hC.mdifferentiable one_ne_zero)
        ((m.contMDiff_inlFree n).mdifferentiable one_ne_zero))
      (m.contMDiff_inlFree n) hC (_root_.Manifold.RigidSpinStructure.isPullback_comap hP hC X.spin)
      fun p _ => mem_univ _
  · exact ((_root_.Manifold.RigidSpinStructure.isPullback_comap (m.preserves_inrFree n)
      (m.contMDiff_inrFree n) q).mono (subset_univ _)).comp (m.preserves_inrFree n) hP
      (hP.comp (m.preserves_inrFree n) (hC.mdifferentiable one_ne_zero)
        ((m.contMDiff_inrFree n).mdifferentiable one_ne_zero))
      (m.contMDiff_inrFree n) hC (_root_.Manifold.RigidSpinStructure.isPullback_comap hP hC X.spin)
      fun p _ => mem_univ _

end Canon.SpinLinkedBordism

end
