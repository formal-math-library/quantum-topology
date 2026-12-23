/-
Changing the Lagrangian subspace of a spin surface.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Components
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Cylinder
import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units

/-!
# Changing the Lagrangian subspace

A spin linked bordism can be read between other Lagrangian subspaces of its ends; they enter a
composite only in the weight.  The identity cylinder, read between two Lagrangian subspaces of one
spin surface, has weight zero, and there and back composed it is the composite of two identity
cylinders: the Maslov index of `L`, `L'`, `L` vanishes.  So it is invertible once identity cylinders
are units.

## Main definitions

* `Canon.SpinLinkedBordism.readBetween M hL hL'`.
* `Canon.SpinLinkedBordism.changeLagrangian S L hL L' hL'`.

## Main results

* `Canon.SpinLinkedBordism.comp_readBetween`
* `Canon.SpinLinkedBordism.changeLagrangian_comp`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle AlgebraicTopology

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T U : BordismB.ExtendedSpinSurface}

/-- A spin linked bordism read between other Lagrangian subspaces of its ends. -/
def readBetween (M : SpinLinkedBordism S T) {L L'}
    (hL : S.toExtendedSurface.surface.IsLagrangianB L)
    (hL' : T.toExtendedSurface.surface.IsLagrangianB L') :
    SpinLinkedBordism (S.withLagrangian L hL) (T.withLagrangian L' hL') where
  bordism := M.bordism
  weight := M.weight
  link := M.link
  link_subset_interior := M.link_subset_interior
  spin := M.spin
  restricts_in := M.restricts_in
  restricts_out := M.restricts_out
  twisted := M.twisted

/-- The Lagrangian subspaces enter a composite only in the weight. -/
theorem comp_readBetween (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) {L L₁ L'}
    (hL : S.toExtendedSurface.surface.IsLagrangianB L)
    (h₁ : T.toExtendedSurface.surface.IsLagrangianB L₁)
    (hL' : U.toExtendedSurface.surface.IsLagrangianB L')
    (hw : ((M.readBetween hL h₁).comp (N.readBetween h₁ hL')).weight = (M.comp N).weight) :
    ((M.readBetween hL h₁).comp (N.readBetween h₁ hL')).IsEquivalent
      ((M.comp N).readBetween hL hL') := by
  let M₁ := M.readBetween hL h₁
  let N₁ := N.readBetween h₁ hL'
  let K := (M.comp N).readBetween hL hL'
  let G := M₁.bordism.gluing N₁.bordism
  let G' := M.bordism.gluing N.bordism
  have hout : ∀ y, ∀ᶠ p in 𝓝 (y, 0), Diffeomorph.refl (collarModel 2) M.bordism.carrier ∞
      (G.collar₁ p) = G'.collar₁ p := fun _ => .of_forall fun _ => rfl
  have hin : ∀ y, ∀ᶠ p in 𝓝 (y, 0), Diffeomorph.refl (collarModel 2) N.bordism.carrier ∞
      (G.collar₂ p) = G'.collar₂ p := fun _ => .of_forall fun _ => rfl
  let Φ : (M₁.comp N₁).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier :=
    Manifold.CollarGluing.congr (G := G) (G' := G') hout hin
  have hΦ : (M₁.comp N₁).bordism.orientationB.Preserves K.bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (Manifold.CollarGluing.isOrientationPreserving_congr
        (hc₁ := M₁.bordism.isOrientationPreserving_gluing₁ N₁.bordism)
        (hc₂ := M₁.bordism.isOrientationReversing_gluing₂ N₁.bordism)
        (hc₁' := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
        (hc₂' := M.bordism.isOrientationReversing_gluing₂ N.bordism)
        hout hin (isOrientationPreserving_id _) (isOrientationPreserving_id _))
  refine isEquivalent_comp M₁ N₁ K hw Φ hΦ (fun _ => .rfl) (fun _ => .rfl) ?_
    (M.comp N).spin (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M.inlFree N.toLinkedBordism) (fun _ => rfl) (isSpinComp_comp M N).1
    (f₂ := M.inrFree N.toLinkedBordism) (fun _ => rfl) (isSpinComp_comp M N).2
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  exact (LinkedBordism.image_support_comp M₁.toLinkedBordism N₁.toLinkedBordism
    fun x _ => hd x).trans (M.toLinkedBordism.support_comp N.toLinkedBordism).symm

variable (S)

/-- The identity carries the spin structure exactly. -/
theorem comap_push_refl :
    S.spin.transport.comap (push
        (_root_.Manifold.Orientation.Preserves.id S.toExtendedSurface.surface.orientation)
        contMDiff_id) = S.spin.transport :=
  (congrArg S.spin.transport.comap (ContinuousMap.ext fun p => push_id _ _ p :
    push (o' := S.toExtendedSurface.surface.orientation)
      (_root_.Manifold.Orientation.Preserves.id S.toExtendedSurface.surface.orientation)
      contMDiff_id = ContinuousMap.id _)).trans rfl

/-- The identity cylinder between two Lagrangian subspaces. -/
def changeLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ S.toExtendedSurface.surface.carrier ℝ 1))
    (hL : S.toExtendedSurface.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.toExtendedSurface.surface.carrier ℝ 1))
    (hL' : S.toExtendedSurface.surface.IsLagrangianB L') :
    SpinLinkedBordism (S.withLagrangian L hL) (S.withLagrangian L' hL') :=
  (cylinder (Diffeomorph.refl _ _ _) (_root_.Manifold.Orientation.Preserves.id _)
    (comap_push_refl S)).readBetween hL hL'

variable {S}
variable {L L' : Submodule ℝ (singularCohomologyB ℝ S.toExtendedSurface.surface.carrier ℝ 1)}
  {hL : S.toExtendedSurface.surface.IsLagrangianB L}
  {hL' : S.toExtendedSurface.surface.IsLagrangianB L'}

/-- Two identity cylinders, there and back, have weight zero. -/
theorem weight_changeLagrangian_comp :
    ((changeLagrangian S L hL L' hL').comp (changeLagrangian S L' hL' L hL)).weight = 0 := by
  let X := (S.withLagrangian L hL).toExtendedSurface.toOther
  let Y := (S.withLagrangian L' hL').toExtendedSurface.toOther
  let a := (changeLagrangian S L hL L' hL').toLinkedBordism.toWeightedBordism
  let b := (changeLagrangian S L' hL' L hL).toLinkedBordism.toWeightedBordism
  have hX : ExtendedSurface.PreservesLagrangian (S := X) (T := X) (Diffeomorph.refl _ _ _) :=
    LinkedBordism.preservesLagrangian_refl X
  have h₁ : relationImage (ExtendedSurface.relation (S := X) (T := Y)
      a.homMk.bordism) X.lagrangian = X.lagrangian :=
    ExtendedSurface.relationImage_ofDiffeomorph
      (hφ := isOrientationPreserving_id X.surface.orientation) hX
  have h₂ : relationPreimage (ExtendedSurface.relation (S := Y) (T := X)
      b.homMk.bordism) X.lagrangian = X.lagrangian :=
    ExtendedSurface.relationPreimage_ofDiffeomorph
      (hφ := isOrientationPreserving_id X.surface.orientation) hX
  show (a.comp b).weight = 0
  refine (congrArg ExtendedSurface.Hom.weight (WeightedBordism.homMk_comp a b)).trans ?_
  have := Y.surface.finiteDimensional_realFirstCohomology
  have h₃ := maslovIndex_self_outer Y.surface.cupForm_isAlt X.lagrangian Y.lagrangian
  rw [ExtendedSurface.comp_weight, ExtendedSurface.gluingDefect_eq, h₁, h₂]
  show (0 : ℤ) + 0 - _ = 0
  rw [zero_add, zero_sub, neg_eq_zero]
  exact h₃

/-- **There and back is the composite of two identity cylinders.** -/
theorem changeLagrangian_comp :
    ((changeLagrangian S L hL L' hL').comp (changeLagrangian S L' hL' L hL)).IsEquivalent
      ((changeLagrangian S L hL L hL).comp (changeLagrangian S L hL L hL)) := by
  have h := weight_changeLagrangian_comp (S := S) (hL := S.toExtendedSurface.isLagrangian)
    (hL' := S.toExtendedSurface.isLagrangian)
  exact (comp_readBetween _ _ hL hL' hL (weight_changeLagrangian_comp.trans h.symm)).trans
    (comp_readBetween _ _ hL hL hL (weight_changeLagrangian_comp.trans h.symm)).symm

end Canon.SpinLinkedBordism

end
