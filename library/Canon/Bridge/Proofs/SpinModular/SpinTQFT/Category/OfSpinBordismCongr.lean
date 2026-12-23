/-
Diffeomorphic and glued spin bordisms as spin linked bordisms.
-/
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordism

/-!
# Diffeomorphisms and gluings of spin bordisms

Diffeomorphic spin bordisms give equivalent spin linked bordisms, and a gluing gives one
equivalent to the composite.

## Main results

* `BordismB.ExtendedSpinBordism.toLinked_isEquivalent`: along diffeomorphisms.
* `BordismB.ExtendedSpinBordism.IsGluing.toLinked_comp_isEquivalent`: along gluings.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

/-- A map of 3-manifolds that preserves orientations does so over `ℝ² × [0, ∞)`. -/
theorem preserves_toOtherDiffeomorph_conj {A B C D : ClosedOrientedManifold 2} {W : BordismB A B}
    {Z : BordismB C D} {f : W.carrier → Z.carrier} (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f)
    (hf : W.orientation.Preserves Z.orientation f) :
    W.toOther.orientationB.Preserves Z.toOther.orientationB
      (Z.toOtherDiffeomorph ∘ f ∘ W.toOtherDiffeomorph.symm) :=
  (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 fun x => by
    obtain ⟨x, rfl⟩ := W.toOtherPoint.surjective x
    exact IsGluing.preservesOrientationAt_toOtherPoint (hc.mdifferentiable one_ne_zero x) (hf x)

/-- A map of 3-manifolds, read over `ℝ² × [0, ∞)`, is as differentiable. -/
theorem contMDiff_toOtherDiffeomorph_conj {A B C D : ClosedOrientedManifold 2} {W : BordismB A B}
    {Z : BordismB C D} {f : W.carrier → Z.carrier}
    (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f) :
    ContMDiff (Canon.collarModel 2) (Canon.collarModel 2) 1
      (Z.toOtherDiffeomorph ∘ f ∘ W.toOtherDiffeomorph.symm) :=
  (Z.toOtherDiffeomorph.contMDiff.of_le (by simp)).comp
    (hc.comp (W.toOtherDiffeomorph.symm.contMDiff.of_le (by simp)))

namespace ExtendedBordismB

variable {M N : ExtendedSurface}

/-- Spin structures pulled back along a map are pulled back over `ℝ² × [0, ∞)`. -/
theorem isPullback_comapModel_freeBack {M' N' : ExtendedSurface} (E : ExtendedBordismB M N)
    (E' : ExtendedBordismB M' N') {f : E.toBordismB.carrier → E'.toBordismB.carrier}
    (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f)
    (hf : E.toBordismB.orientation.Preserves E'.toBordismB.orientation f)
    {q : Manifold.RigidSpinStructure E.toBordismB.orientation}
    {q' : Manifold.RigidSpinStructure E'.toBordismB.orientation}
    (hq : q.IsPullback f q' E.toBordismB.endFrames) :
    (q.comapModel E.preserves_freeBack E.contMDiff_freeBack finrank_collarModel).IsPullback
      (Manifold.opensMap (E'.toBordismB.toOtherDiffeomorph ∘ f ∘
        E.toBordismB.toOtherDiffeomorph.symm) fun _ _ => E'.linkFree_toLinkedEmpty _)
      (q'.comapModel E'.preserves_freeBack E'.contMDiff_freeBack finrank_collarModel)
      E.toLinkedEmpty.freeEndFrames := by
  refine Manifold.RigidSpinStructure.IsPullback.comapModel E.preserves_freeBack
    E.contMDiff_freeBack E'.preserves_freeBack E'.contMDiff_freeBack finrank_collarModel
    (Manifold.Orientation.Preserves.opensMap (contMDiff_toOtherDiffeomorph_conj hc) _
      fun x _ => preserves_toOtherDiffeomorph_conj hc hf x)
    (Manifold.contMDiff_opensMap (contMDiff_toOtherDiffeomorph_conj hc) _) hf hc
    (funext fun x => E'.toBordismB.toOtherDiffeomorph.symm_apply_apply _) hq fun p hp => ?_
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨q, E.isEndFrame_backFrame_in q⟩
  · exact Or.inr ⟨q, E.isEndFrame_backFrame_out q⟩

theorem support_link_toLinkedEmpty (W : ExtendedBordismB M N) :
    W.toLinkedEmpty.link.support = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

end ExtendedBordismB

namespace ExtendedSpinBordism

variable {S S' S'' : ExtendedSpinSurface}

/-- **Diffeomorphic spin bordisms give equivalent spin linked bordisms.** -/
theorem toLinked_isEquivalent (W W' : ExtendedSpinBordism S S')
    (ψ : W.toExtendedBordismB.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W'.toExtendedBordismB.toBordismB.carrier)
    (hψ : W.toExtendedBordismB.toBordismB.orientation.Preserves
      W'.toExtendedBordismB.toBordismB.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.inCollar p) =
        W'.toExtendedBordismB.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.toExtendedSurface.surface.carrier,
      p.1.1 0 < ε → ψ (W.toExtendedBordismB.toBordismB.outCollar p) =
        W'.toExtendedBordismB.toBordismB.outCollar p)
    (hw : W.toExtendedBordismB.weight = W'.toExtendedBordismB.weight)
    (hq : W.spin.IsPullback ψ W'.spin W.toExtendedBordismB.toBordismB.endFrames) :
    W.toLinked.IsEquivalent W'.toLinked := by
  let E := W.toExtendedBordismB
  let E' := W'.toExtendedBordismB
  let φ := E.toBordismB.toOtherDiffeomorph.symm.trans (ψ.trans E'.toBordismB.toOtherDiffeomorph)
  have hc : ∀ {A : Type} [TopologicalSpace A] (x : A) {ε : ℝ}, 0 < ε →
      ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), p.swap.1.1 0 < ε := fun x ε hε =>
    (Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simpa using hε)
  have hφ : E.toBordismB.toOther.orientationB.Preserves E'.toBordismB.toOther.orientationB φ :=
    preserves_toOtherDiffeomorph_conj (ψ.contMDiff.of_le (by simp)) hψ
  have hK : ∀ x ∈ E.toLinkedEmpty.linkFree, φ x ∈ E'.toLinkedEmpty.linkFree := fun x _ =>
    E'.linkFree_toLinkedEmpty _
  refine ⟨hw, φ, hK, hφ, fun p => ?_, fun p => ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, he⟩ := hin
    filter_upwards [hc p hε] with q hq'
    exact congrArg E'.toBordismB.toOtherPoint (he q.swap hq')
  · obtain ⟨ε, hε, he⟩ := hout
    filter_upwards [hc p hε] with q hq'
    exact congrArg E'.toBordismB.toOtherPoint (he q.swap hq')
  · exact (congrArg _ E.support_link_toLinkedEmpty).trans
      ((image_empty _).trans E'.support_link_toLinkedEmpty.symm)
  · exact E.isPullback_comapModel_freeBack E' (ψ.contMDiff.of_le (by simp)) hψ hq

/-- **A gluing of spin bordisms is the composite** of spin linked bordisms. -/
theorem IsGluing.toLinked_comp_isEquivalent {W₁ : ExtendedSpinBordism S S'} {W₂ : ExtendedSpinBordism S' S''}
    {X : ExtendedSpinBordism S S''}
    {j₁ : W₁.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
    {j₂ : W₂.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) :
    (W₁.toLinked.comp W₂.toLinked).IsEquivalent X.toLinked := by
  obtain ⟨he, hq₁, hq₂⟩ := h
  have hg := he.1
  let E₁ := W₁.toExtendedBordismB
  let E₂ := W₂.toExtendedBordismB
  let E := X.toExtendedBordismB
  obtain ⟨φ, hφ, hin, hout, hl, hr⟩ := hg.exists_toOtherDiffeomorph
  have hc₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := hg.contMDiff_left.of_le (by simp)
  have hc₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := hg.contMDiff_right.of_le (by simp)
  refine Canon.SpinLinkedBordism.isEquivalent_comp W₁.toLinked W₂.toLinked X.toLinked
    he.weight_eq_other.symm φ ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hφ) hin hout ?_
    X.toLinked.spin (Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := Manifold.opensMap (E.toBordismB.toOtherDiffeomorph ∘ j₁ ∘
      E₁.toBordismB.toOtherDiffeomorph.symm) fun _ _ => E.linkFree_toLinkedEmpty _)
    (fun x => ?_) (E₁.isPullback_comapModel_freeBack E hc₁ hg.preserves_left hq₁)
    (f₂ := Manifold.opensMap (E.toBordismB.toOtherDiffeomorph ∘ j₂ ∘
      E₂.toBordismB.toOtherDiffeomorph.symm) fun _ _ => E.linkFree_toLinkedEmpty _)
    (fun x => ?_) (E₂.isPullback_comapModel_freeBack E hc₂ hg.preserves_right hq₂)
  · refine Eq.trans ?_ (E.support_link_toLinkedEmpty).symm
    refine (Canon.LinkedBordism.image_support_comp _ _
      fun _ _ => φ.mdifferentiable (by simp) _).trans ?_
    exact (congrArg₂ _ ((congrArg _ E₁.support_link_toLinkedEmpty).trans (image_empty _))
      ((congrArg _ E₂.support_link_toLinkedEmpty).trans (image_empty _))).trans (union_empty _)
  · exact ((hl (E₁.freeBack x)).symm.trans
      (congrArg (fun z => φ ((E₁.toBordismB.toOther.gluing E₂.toBordismB.toOther).inl z))
        (E₁.toBordismB.toOtherDiffeomorph.apply_symm_apply x.1)))
  · exact ((hr (E₂.freeBack x)).symm.trans
      (congrArg (fun z => φ ((E₁.toBordismB.toOther.gluing E₂.toBordismB.toOther).inr z))
        (E₂.toBordismB.toOtherDiffeomorph.apply_symm_apply x.1)))

end ExtendedSpinBordism

end BordismB

end
