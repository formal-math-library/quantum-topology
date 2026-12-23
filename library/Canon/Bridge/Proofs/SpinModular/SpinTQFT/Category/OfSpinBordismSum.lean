/-
Disjoint unions of spin bordisms as spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordismCongr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Bordism.Monoidal

/-!
# Disjoint unions of spin bordisms

A disjoint union of two spin bordisms with a spin structure that pulls back to theirs relative to
the ends is the disjoint union of the spin linked bordisms.

## Main results

* `BordismB.ExtendedSpinBordism.toLinked_sum_isEquivalent`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB.ExtendedSpinBordism

variable {S T S' T' : ExtendedSpinSurface}

/-- **A disjoint union of spin bordisms is the one of spin linked bordisms.** -/
theorem toLinked_sum_isEquivalent (W : ExtendedSpinBordism S T) (W' : ExtendedSpinBordism S' T')
    (X : ExtendedSpinBordism (S.disjointUnion S') (T.disjointUnion T'))
    (hX : X.toExtendedBordismB = W.toExtendedBordismB.sum W'.toExtendedBordismB)
    (q : Manifold.RigidSpinStructure
      (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.orientation)
    (hq : HEq X.spin q)
    (h₁ : W.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inl q W.toExtendedBordismB.toBordismB.endFrames)
    (h₂ : W'.spin.IsPullback
      (M' := (W.toExtendedBordismB.sum W'.toExtendedBordismB).toBordismB.carrier)
      Sum.inr q W'.toExtendedBordismB.toBordismB.endFrames) :
    (W.toLinked.sum W'.toLinked).IsEquivalent X.toLinked := by
  obtain ⟨E, s, hin, hout⟩ := X
  subst hX
  obtain rfl := eq_of_heq hq
  let E₁ := W.toExtendedBordismB
  let E₂ := W'.toExtendedBordismB
  let ψ : (E₁.toBordismB.toOther.carrier ⊕ E₂.toBordismB.toOther.carrier) ≃ₘ^∞⟮Canon.collarModel 2,
      𝓡∂ (2 + 1)⟯ (E₁.toBordismB.carrier ⊕ E₂.toBordismB.carrier) :=
    let f := E₁.toBordismB.toOtherDiffeomorph
    let g := E₂.toBordismB.toOtherDiffeomorph
    { toEquiv := f.symm.toEquiv.sumCongr g.symm.toEquiv
      contMDiff_toFun :=
        (ContMDiff.inl.comp f.symm.contMDiff).sumElim (ContMDiff.inr.comp g.symm.contMDiff)
      contMDiff_invFun := (ContMDiff.inl.comp f.contMDiff).sumElim (ContMDiff.inr.comp g.contMDiff) }
  let φ : (W.toLinked.sum W'.toLinked).bordism.carrier ≃ₘ^∞⟮Canon.collarModel 2,
      Canon.collarModel 2⟯ (E₁.sum E₂).toBordismB.toOther.carrier :=
    ψ.trans (E₁.sum E₂).toBordismB.toOtherDiffeomorph
  have hφ : (W.toLinked.sum W'.toLinked).bordism.orientationB.Preserves
      (E₁.sum E₂).toBordismB.toOther.orientationB φ := by
    have hl := preserves_toOtherDiffeomorph_conj (W := E₁.toBordismB)
      (Z := (E₁.sum E₂).toBordismB) ContMDiff.inl
      (Manifold.Orientation.preserves_inl E₁.toBordismB.orientation E₂.toBordismB.orientation)
    have hr := preserves_toOtherDiffeomorph_conj (W := E₂.toBordismB)
      (Z := (E₁.sum E₂).toBordismB) ContMDiff.inr
      (Manifold.Orientation.preserves_inr E₁.toBordismB.orientation E₂.toBordismB.orientation)
    simp only [Canon.Bordism.orientationB, Manifold.Orientation.ofOther_toOther] at hl hr
    show (Manifold.Orientation.ofOther
      ((OverCollarModel.orientation E₁.toBordismB.carrier E₁.toBordismB.orientation).toOther.sum
        (OverCollarModel.orientation E₂.toBordismB.carrier
          E₂.toBordismB.orientation).toOther)).Preserves (Manifold.Orientation.ofOther
      (OverCollarModel.orientation (E₁.sum E₂).toBordismB.carrier
        (E₁.sum E₂).toBordismB.orientation).toOther) _
    rw [← Manifold.Orientation.toOther_sum, Manifold.Orientation.ofOther_toOther,
      Manifold.Orientation.ofOther_toOther]
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨hl, hr⟩
  refine Canon.SpinLinkedBordism.isEquivalent_sum W.toLinked W'.toLinked _ rfl φ hφ
    (fun x => Eventually.of_forall fun p => ?_) (fun x => Eventually.of_forall fun p => ?_) ?_
    _ (Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := Manifold.opensMap ((E₁.sum E₂).toBordismB.toOtherDiffeomorph ∘ Sum.inl ∘
      E₁.toBordismB.toOtherDiffeomorph.symm) fun _ _ => (E₁.sum E₂).linkFree_toLinkedEmpty _)
    (fun x => rfl) (E₁.isPullback_comapModel_freeBack (E₁.sum E₂) ContMDiff.inl
      (Manifold.Orientation.preserves_inl E₁.toBordismB.orientation E₂.toBordismB.orientation) h₁)
    (f₂ := Manifold.opensMap ((E₁.sum E₂).toBordismB.toOtherDiffeomorph ∘ Sum.inr ∘
      E₂.toBordismB.toOtherDiffeomorph.symm) fun _ _ => (E₁.sum E₂).linkFree_toLinkedEmpty _)
    (fun x => rfl) (E₂.isPullback_comapModel_freeBack (E₁.sum E₂) ContMDiff.inr
      (Manifold.Orientation.preserves_inr E₁.toBordismB.orientation E₂.toBordismB.orientation) h₂)
  · obtain ⟨x | x, t⟩ := p <;> rfl
  · obtain ⟨x | x, t⟩ := p <;> rfl
  · refine Eq.trans ?_ (E₁.sum E₂).support_link_toLinkedEmpty.symm
    refine (congrArg _ ((Canon.LinkedBordism.support_sumOver _ _).trans ?_)).trans (image_empty _)
    exact (congrArg₂ _ ((congrArg _ E₁.support_link_toLinkedEmpty).trans (image_empty _))
      ((congrArg _ E₂.support_link_toLinkedEmpty).trans (image_empty _))).trans (union_empty _)

end BordismB.ExtendedSpinBordism

end
