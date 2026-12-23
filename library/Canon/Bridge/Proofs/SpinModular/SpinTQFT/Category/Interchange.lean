/-
Composition commutes with disjoint union.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Sum

/-!
# The interchange of composition and disjoint union

## Main results

* `Canon.SpinLinkedBordism.sum_comp_sum`: the disjoint union of two composites is equivalent to
  the composite of the disjoint unions.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

namespace LinkedBordism

variable {S T U S' T' U' : BordismB.ExtendedSurface}

/-- The weights of the composite of disjoint unions are the same in both forms. -/
theorem weight_sumOver_comp (M : LinkedBordism S.toOther T.toOther)
    (N : LinkedBordism T.toOther U.toOther) (M' : LinkedBordism S'.toOther T'.toOther)
    (N' : LinkedBordism T'.toOther U'.toOther) :
    ((M.sumOver M').comp (N.sumOver N')).weight = ((M.sum M').comp (N.sum N')).weight := by
  refine congrArg (M.weight + M'.weight + (N.weight + N'.weight) - ·) ?_
  show maslovIndex (ClosedOrientedManifold.cupForm
      ⟨T.surface.carrier ⊕ T'.surface.carrier,
        (T.surface.orientation.sum T'.surface.orientation).toOther⟩)
      ((M.bordism.sum M'.bordism).pushLagrangian (S.sum S').toOther.lagrangian)
      (T.sum T').toOther.lagrangian
      ((N.bordism.sum N'.bordism).pullLagrangian (U.sum U').toOther.lagrangian) = _
  rw [BordismB.ClosedOrientedManifold.toOther_sum_orientation,
    show (S.sum S').toOther.lagrangian = (S.toOther.disjointUnion S'.toOther).lagrangian from
      BordismB.ExtendedSurface.map_sumLagrangian S S',
    show (T.sum T').toOther.lagrangian = (T.toOther.disjointUnion T'.toOther).lagrangian from
      BordismB.ExtendedSurface.map_sumLagrangian T T',
    show (U.sum U').toOther.lagrangian = (U.toOther.disjointUnion U'.toOther).lagrangian from
      BordismB.ExtendedSurface.map_sumLagrangian U U']
  rfl

end LinkedBordism

namespace SpinLinkedBordism

variable {S T U S' T' U' : BordismB.ExtendedSpinSurface}

/-- A map from a composite pulls back, relative to the frames of its ends, when it does from both
factors. -/
theorem isPullback_comp_of {M : SpinLinkedBordism S T} {N : SpinLinkedBordism T U}
    {q₀ : _root_.Manifold.RigidSpinStructure
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation} (h₀ : IsSpinComp M N q₀)
    {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) 1 W] {o : _root_.Manifold.Orientation (collarModel 2) W}
    {f : (M.toLinkedBordism.comp N.toLinkedBordism).linkFree → W}
    (hf : (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation.Preserves o f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f)
    {q : _root_.Manifold.RigidSpinStructure o}
    (h₁ : M.spin.IsPullback (f ∘ M.inlFree N.toLinkedBordism) q M.freeEndFrames)
    (h₂ : N.spin.IsPullback (f ∘ M.inrFree N.toLinkedBordism) q N.freeEndFrames) :
    q₀.IsPullback f q (M.toLinkedBordism.comp N.toLinkedBordism).freeEndFrames := by
  have h : IsSpinComp M N (_root_.Manifold.RigidSpinStructure.comap hf hc q) :=
    ⟨h₁.comap_right (M.preserves_inlFree _) hf (hf.comp (M.preserves_inlFree _)
        (hc.mdifferentiable one_ne_zero) ((M.contMDiff_inlFree _).mdifferentiable one_ne_zero))
        (M.contMDiff_inlFree _) hc rfl,
      h₂.comap_right (M.preserves_inrFree _) hf (hf.comp (M.preserves_inrFree _)
        (hc.mdifferentiable one_ne_zero) ((M.contMDiff_inrFree _).mdifferentiable one_ne_zero))
        (M.contMDiff_inrFree _) hc rfl⟩
  exact (h.isPullback_id h₀).comp (_root_.Manifold.Orientation.Preserves.id _) hf hf contMDiff_id hc
    (_root_.Manifold.RigidSpinStructure.isPullback_comap hf hc q) fun _ _ => mem_univ _

/-- **Composition commutes with disjoint union.** -/
theorem sum_comp_sum (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    (M' : SpinLinkedBordism S' T') (N' : SpinLinkedBordism T' U') :
    ((M.comp N).sum (M'.comp N')).IsEquivalent ((M.sum M').comp (N.sum N')) := by
  have hS : Manifold.CollarGluing.SumData (M.bordism.gluing N.bordism)
      (M'.bordism.gluing N'.bordism)
      ((M.sum M').bordism.gluing (N.sum N').bordism) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  let K := (M.sum M').comp (N.sum N')
  let Φ : ((M.comp N).sum (M'.comp N')).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      K.bordism.carrier := hS.diffeomorph
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hΦ : ((M.comp N).sum (M'.comp N')).bordism.orientationB.Preserves
      K.bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (hS.isOrientationPreserving_diffeomorph
        (a₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
        (a₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
        (b₁ := M'.bordism.isOrientationPreserving_gluing₁ N'.bordism)
        (b₂ := M'.bordism.isOrientationReversing_gluing₂ N'.bordism)
        (c₁ := (M.sum M').bordism.isOrientationPreserving_gluing₁ (N.sum N').bordism)
        (c₂ := (M.sum M').bordism.isOrientationReversing_gluing₂ (N.sum N').bordism))
  have hl : tangentMap (collarModel 2) (collarModel 2) Φ ''
      ((M.comp N).sum (M'.comp N')).link.support = K.link.support := by
    have hl₁ : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2)
        (collarModel 2) (Φ ∘ (Sum.inl : (M.comp N).bordism.carrier → _)) x := fun x _ =>
      (hd _).comp x ((isLocalDiffeomorph_inl (n := ∞)).mdifferentiable (by simp) x)
    have hr₁ : ∀ x, (collarModel 2).IsInteriorPoint x → MDifferentiableAt (collarModel 2)
        (collarModel 2) (Φ ∘ (Sum.inr : (M'.comp N').bordism.carrier → _)) x := fun x _ =>
      (hd _).comp x ((isLocalDiffeomorph_inr (n := ∞)).mdifferentiable (by simp) x)
    refine (LinkedBordism.image_support_sum (M.comp N).toLinkedBordism (M'.comp N').toLinkedBordism
      fun x _ => hd x).trans ?_
    refine (congrArg₂ _ (LinkedBordism.image_support_comp M.toLinkedBordism N.toLinkedBordism hl₁)
      (LinkedBordism.image_support_comp M'.toLinkedBordism N'.toLinkedBordism hr₁)).trans ?_
    refine Eq.trans ?_ (LinkedBordism.support_comp (M.sum M').toLinkedBordism
      (N.sum N').toLinkedBordism).symm
    refine (union_union_union_comm _ _ _ _).trans (congrArg₂ _ ?_ ?_)
    · exact (LinkedBordism.image_support_sum M.toLinkedBordism M'.toLinkedBordism fun x hx =>
        (LinkedBordism.isLocalDiffeomorphAt_inl (M.sum M').bordism (N.sum N').bordism
            hx).mdifferentiableAt (by simp)).symm
    · exact (LinkedBordism.image_support_sum N.toLinkedBordism N'.toLinkedBordism fun x hx =>
        (LinkedBordism.isLocalDiffeomorphAt_inr (M.sum M').bordism (N.sum N').bordism
            hx).mdifferentiableAt (by simp)).symm
  have hK : ∀ x ∈ ((M.comp N).sum (M'.comp N')).linkFree, Φ x ∈ K.linkFree := fun x hx =>
    mem_linkFree_of_image_support Φ hl hx
  have hP := _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hΦ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  refine isEquivalent_sum (M.comp N) (M'.comp N') K
    ((WeightedBordism.weight_sum_comp_sum M.toWeightedBordism N.toWeightedBordism
      M'.toWeightedBordism N'.toWeightedBordism).symm.trans
      (LinkedBordism.weight_sumOver_comp M.toLinkedBordism N.toLinkedBordism M'.toLinkedBordism
        N'.toLinkedBordism).symm) Φ hΦ
    (fun x => Eventually.of_forall ?_) (fun x => Eventually.of_forall ?_) hl K.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := _root_.Manifold.opensMap Φ hK ∘ (M.comp N).sumInlFree (M'.comp N').toLinkedBordism)
    (fun _ => rfl) ?_
    (f₂ := _root_.Manifold.opensMap Φ hK ∘ (M.comp N).sumInrFree (M'.comp N').toLinkedBordism)
    (fun _ => rfl) ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · rintro ⟨a | a, t⟩ <;> rfl
  · have hP₁ := hP.comp ((M.comp N).preserves_sumInlFree (M'.comp N').toLinkedBordism)
      (hC.mdifferentiable one_ne_zero)
      (((M.comp N).contMDiff_sumInlFree _).mdifferentiable one_ne_zero)
    have hC₁ := hC.comp ((M.comp N).contMDiff_sumInlFree (M'.comp N').toLinkedBordism)
    have hM := (_root_.Manifold.RigidSpinStructure.isPullback_comap
      (M.preserves_sumInlFree M'.toLinkedBordism) (M.contMDiff_sumInlFree _)
      (M.sum M').spin).mono (subset_univ M.freeEndFrames)
    rw [comap_sum_inl] at hM
    have hN := (_root_.Manifold.RigidSpinStructure.isPullback_comap
      (N.preserves_sumInlFree N'.toLinkedBordism) (N.contMDiff_sumInlFree _)
      (N.sum N').spin).mono (subset_univ N.freeEndFrames)
    rw [comap_sum_inl] at hN
    have h₁ := hM.comp (M.preserves_sumInlFree M'.toLinkedBordism)
      ((M.sum M').preserves_inlFree (N.sum N').toLinkedBordism)
      (((M.sum M').preserves_inlFree _).comp (M.preserves_sumInlFree _)
        (((M.sum M').contMDiff_inlFree _).mdifferentiable one_ne_zero)
        ((M.contMDiff_sumInlFree _).mdifferentiable one_ne_zero))
      (M.contMDiff_sumInlFree _) ((M.sum M').contMDiff_inlFree _)
      (isSpinComp_comp (M.sum M') (N.sum N')).1 (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact Or.inl ⟨_, (M.toLinkedBordism.push_sumInlFree_inFreeFrame _ p).symm⟩
        · exact Or.inr ⟨_, (M.toLinkedBordism.push_sumInlFree_outFreeFrame _ p).symm⟩)
    have h₂ := hN.comp (N.preserves_sumInlFree N'.toLinkedBordism)
      ((M.sum M').preserves_inrFree (N.sum N').toLinkedBordism)
      (((M.sum M').preserves_inrFree _).comp (N.preserves_sumInlFree _)
        (((M.sum M').contMDiff_inrFree _).mdifferentiable one_ne_zero)
        ((N.contMDiff_sumInlFree _).mdifferentiable one_ne_zero))
      (N.contMDiff_sumInlFree _) ((M.sum M').contMDiff_inrFree _)
      (isSpinComp_comp (M.sum M') (N.sum N')).2 (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact Or.inl ⟨_, (N.toLinkedBordism.push_sumInlFree_inFreeFrame _ p).symm⟩
        · exact Or.inr ⟨_, (N.toLinkedBordism.push_sumInlFree_outFreeFrame _ p).symm⟩)
    exact isPullback_comp_of (isSpinComp_comp M N) hP₁ hC₁ h₁ h₂
  · have hP₁ := hP.comp ((M.comp N).preserves_sumInrFree (M'.comp N').toLinkedBordism)
      (hC.mdifferentiable one_ne_zero)
      (((M.comp N).contMDiff_sumInrFree _).mdifferentiable one_ne_zero)
    have hC₁ := hC.comp ((M.comp N).contMDiff_sumInrFree (M'.comp N').toLinkedBordism)
    have hM := (_root_.Manifold.RigidSpinStructure.isPullback_comap
      (M.preserves_sumInrFree M'.toLinkedBordism) (M.contMDiff_sumInrFree _)
      (M.sum M').spin).mono (subset_univ M'.freeEndFrames)
    rw [comap_sum_inr] at hM
    have hN := (_root_.Manifold.RigidSpinStructure.isPullback_comap
      (N.preserves_sumInrFree N'.toLinkedBordism) (N.contMDiff_sumInrFree _)
      (N.sum N').spin).mono (subset_univ N'.freeEndFrames)
    rw [comap_sum_inr] at hN
    have h₁ := hM.comp (M.preserves_sumInrFree M'.toLinkedBordism)
      ((M.sum M').preserves_inlFree (N.sum N').toLinkedBordism)
      (((M.sum M').preserves_inlFree _).comp (M.preserves_sumInrFree _)
        (((M.sum M').contMDiff_inlFree _).mdifferentiable one_ne_zero)
        ((M.contMDiff_sumInrFree _).mdifferentiable one_ne_zero))
      (M.contMDiff_sumInrFree _) ((M.sum M').contMDiff_inlFree _)
      (isSpinComp_comp (M.sum M') (N.sum N')).1 (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact Or.inl ⟨_, (M.toLinkedBordism.push_sumInrFree_inFreeFrame _ p).symm⟩
        · exact Or.inr ⟨_, (M.toLinkedBordism.push_sumInrFree_outFreeFrame _ p).symm⟩)
    have h₂ := hN.comp (N.preserves_sumInrFree N'.toLinkedBordism)
      ((M.sum M').preserves_inrFree (N.sum N').toLinkedBordism)
      (((M.sum M').preserves_inrFree _).comp (N.preserves_sumInrFree _)
        (((M.sum M').contMDiff_inrFree _).mdifferentiable one_ne_zero)
        ((N.contMDiff_sumInrFree _).mdifferentiable one_ne_zero))
      (N.contMDiff_sumInrFree _) ((M.sum M').contMDiff_inrFree _)
      (isSpinComp_comp (M.sum M') (N.sum N')).2 (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · exact Or.inl ⟨_, (N.toLinkedBordism.push_sumInrFree_inFreeFrame _ p).symm⟩
        · exact Or.inr ⟨_, (N.toLinkedBordism.push_sumInrFree_outFreeFrame _ p).symm⟩)
    exact isPullback_comp_of (isSpinComp_comp M' N') hP₁ hC₁ h₁ h₂

end SpinLinkedBordism

end Canon

end
