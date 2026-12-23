/-
Composition respects equivalence of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Comp
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Pullback

/-!
# Composition respects equivalence

A diffeomorphism from a composite is an equivalence when, up to marks fixing the end frames, it
pulls the spin structure of the target back to the two factors.  So composition respects
equivalence.

## Main results

* `Canon.SpinLinkedBordism.isEquivalent_comp`: the criterion.
* `Canon.SpinLinkedBordism.IsEquivalent.comp`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T U : BordismB.ExtendedSpinSurface}

/-- A diffeomorphism from a composite that preserves orientation, collars and framed points is
an equivalence once it pulls a structure isomorphic to that of the target back to both factors. -/
theorem isEquivalent_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    (K : SpinLinkedBordism S U) (hw : (M.comp N).weight = K.weight)
    (φ : (M.comp N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier)
    (hφ : (M.comp N).bordism.orientationB.Preserves K.bordism.orientationB φ)
    (hin : ∀ x, φ ∘ (M.comp N).bordism.inCollar =ᶠ[𝓝 (x, 0)] K.bordism.inCollar)
    (hout : ∀ y, φ ∘ (M.comp N).bordism.outCollar =ᶠ[𝓝 (y, 0)] K.bordism.outCollar)
    (hl : tangentMap (collarModel 2) (collarModel 2) φ '' (M.comp N).link.support =
      K.link.support)
    (q : _root_.Manifold.RigidSpinStructure K.freeOrientation)
    (hq : q.IsPullback id K.spin K.freeEndFrames) {f₁ : M.linkFree → K.linkFree}
    (hf₁ : ∀ x, (f₁ x : K.bordism.carrier) = φ ((M.bordism.gluing N.bordism).inl x.1))
    (h₁ : M.spin.IsPullback f₁ q M.freeEndFrames) {f₂ : N.linkFree → K.linkFree}
    (hf₂ : ∀ x, (f₂ x : K.bordism.carrier) = φ ((M.bordism.gluing N.bordism).inr x.1))
    (h₂ : N.spin.IsPullback f₂ q N.freeEndFrames) : (M.comp N).IsEquivalent K := by
  have hK : ∀ x ∈ (M.comp N).linkFree, φ x ∈ K.linkFree := fun x hx =>
    mem_linkFree_of_image_support φ hl hx
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hd : MDifferentiable (collarModel 2) (collarModel 2) φ := φ.mdifferentiable (by simp)
  have hP : (M.comp N).freeOrientation.Preserves K.freeOrientation
      (_root_.Manifold.opensMap φ hK) :=
    _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  have e₁ : _root_.Manifold.opensMap φ hK ∘ M.inlFree N.toLinkedBordism = f₁ :=
    funext fun x => Subtype.ext (hf₁ x).symm
  have e₂ : _root_.Manifold.opensMap φ hK ∘ M.inrFree N.toLinkedBordism = f₂ :=
    funext fun x => Subtype.ext (hf₂ x).symm
  have hP₁ : M.freeOrientation.Preserves K.freeOrientation f₁ :=
    e₁ ▸ hP.comp (M.preserves_inlFree N.toLinkedBordism) (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_inlFree N.toLinkedBordism).mdifferentiable one_ne_zero)
  have hP₂ : N.freeOrientation.Preserves K.freeOrientation f₂ :=
    e₂ ▸ hP.comp (M.preserves_inrFree N.toLinkedBordism) (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_inrFree N.toLinkedBordism).mdifferentiable one_ne_zero)
  have h : IsSpinComp M N (_root_.Manifold.RigidSpinStructure.comap hP hC q) :=
    ⟨h₁.comap_right (M.preserves_inlFree _) hP hP₁ (M.contMDiff_inlFree _) hC e₁,
      h₂.comap_right (M.preserves_inrFree _) hP hP₂ (M.contMDiff_inrFree _) hC e₂⟩
  refine ⟨hw, φ, hK, hφ, hin, hout, hl, ?_⟩
  have hi := h.isPullback_id (isSpinComp_comp M N)
  have hb : (_root_.Manifold.RigidSpinStructure.comap hP hC q).IsPullback
      (_root_.Manifold.opensMap φ hK) K.spin (M.comp N).freeEndFrames :=
    ((_root_.Manifold.RigidSpinStructure.isPullback_comap hP hC q).mono (subset_univ _)).comp hP
      (_root_.Manifold.Orientation.Preserves.id _) hP hC contMDiff_id hq
      fun p hp => push_mem_freeEndFrames hφ hc hK hin hout hp
  exact hi.comp (_root_.Manifold.Orientation.Preserves.id _) hP hP contMDiff_id hC hb
    fun p hp => by rwa [_root_.Manifold.OrientedFrameBundle.push_id]

/-- **Composition respects equivalence.** -/
theorem IsEquivalent.comp {M M' : SpinLinkedBordism S T} {N N' : SpinLinkedBordism T U}
    (h : M.IsEquivalent M') (h' : N.IsEquivalent N') :
    (M.comp N).IsEquivalent (M'.comp N') := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  obtain ⟨hw', ψ, hK', hψ, hin', hout', hl', hq'⟩ := h'
  have oφ : IsOrientationPreserving M.bordism.orientation M'.bordism.orientation φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ
  have oψ : IsOrientationPreserving N.bordism.orientation N'.bordism.orientation ψ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hψ
  let G := M.bordism.gluing N.bordism
  let G' := M'.bordism.gluing N'.bordism
  let Φ : (M.comp N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M'.comp N').bordism.carrier := Manifold.CollarGluing.congr (G := G) (G' := G') hout hin'
  have hΦ : (M.comp N).bordism.orientationB.Preserves (M'.comp N').bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (Manifold.CollarGluing.isOrientationPreserving_congr
        (hc₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
        (hc₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
        (hc₁' := M'.bordism.isOrientationPreserving_gluing₁ N'.bordism)
        (hc₂' := M'.bordism.isOrientationReversing_gluing₂ N'.bordism)
        hout hin' oφ oψ)
  have hc₁ : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  have hc₂ : ContMDiff (collarModel 2) (collarModel 2) 1 ψ := ψ.contMDiff.of_le (by simp)
  refine isEquivalent_comp M N (M'.comp N') ?_ Φ hΦ
    (fun x => (hin x).mono fun p hp => congrArg G'.inl hp)
    (fun z => (hout' z).mono fun p hp => congrArg G'.inr hp) ?_ (M'.comp N').spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M'.inlFree N'.toLinkedBordism ∘ _root_.Manifold.opensMap φ hK) (fun _ => rfl) ?_
    (f₂ := M'.inrFree N'.toLinkedBordism ∘ _root_.Manifold.opensMap ψ hK') (fun _ => rfl) ?_
  · show M.weight + N.weight - maslovIndex _ _ _ _ = M'.weight + N'.weight - maslovIndex _ _ _ _
    have e₁ : M.bordism.IsEquivalent M'.bordism := ⟨φ, oφ, hin, hout⟩
    have e₂ : N.bordism.IsEquivalent N'.bordism := ⟨ψ, oψ, hin', hout'⟩
    rw [hw, hw', M.bordism.pushLagrangian_eq, M'.bordism.pushLagrangian_eq,
      N.bordism.pullLagrangian_eq, N'.bordism.pullLagrangian_eq, e₁.boundaryRelation_eq,
      e₂.boundaryRelation_eq]
  · have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
    refine (LinkedBordism.image_support_comp M.toLinkedBordism N.toLinkedBordism
      fun x _ => hd x).trans ?_
    refine Eq.trans (congrArg₂ _ ?_ ?_)
      (M'.toLinkedBordism.support_comp N'.toLinkedBordism).symm
    · rw [← hl]
      refine Eq.trans ?_ (image_image_tangentMap
        (fun _ _ => φ.mdifferentiable (by simp) _)
        fun _ _ => ((M'.bordism.contMDiff_one_gluing_inl N'.bordism).mdifferentiable
          one_ne_zero) _).symm
      exact congrArg₂ _ (congrArg _ (funext fun w =>
        Manifold.CollarGluing.congr_inl (G := G) (G' := G') hout hin' w)) rfl
    · rw [← hl']
      refine Eq.trans ?_ (image_image_tangentMap
        (fun _ _ => ψ.mdifferentiable (by simp) _)
        fun _ _ => ((M'.bordism.contMDiff_one_gluing_inr N'.bordism).mdifferentiable
          one_ne_zero) _).symm
      exact congrArg₂ _ (congrArg _ (funext fun w =>
        Manifold.CollarGluing.congr_inr (G := G) (G' := G') hout hin' w)) rfl
  · have hP := _root_.Manifold.Orientation.Preserves.opensMap hc₁ hK fun x _ => hφ x
    have hC := _root_.Manifold.contMDiff_opensMap hc₁ hK
    exact hq.comp hP (M'.preserves_inlFree _) ((M'.preserves_inlFree _).comp hP
      ((M'.contMDiff_inlFree _).mdifferentiable one_ne_zero) (hC.mdifferentiable one_ne_zero))
      hC (M'.contMDiff_inlFree _) (isSpinComp_comp M' N').1
      fun p hp => push_mem_freeEndFrames hφ hc₁ hK hin hout hp
  · have hP := _root_.Manifold.Orientation.Preserves.opensMap hc₂ hK' fun x _ => hψ x
    have hC := _root_.Manifold.contMDiff_opensMap hc₂ hK'
    exact hq'.comp hP (M'.preserves_inrFree _) ((M'.preserves_inrFree _).comp hP
      ((M'.contMDiff_inrFree _).mdifferentiable one_ne_zero) (hC.mdifferentiable one_ne_zero))
      hC (M'.contMDiff_inrFree _) (isSpinComp_comp M' N').2
      fun p hp => push_mem_freeEndFrames hψ hc₂ hK' hin' hout' hp

end Canon.SpinLinkedBordism

end
