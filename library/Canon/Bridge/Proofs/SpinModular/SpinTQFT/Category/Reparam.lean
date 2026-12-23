/-
Spin linked bordisms with reparametrised ends.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SpinIso
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Assoc

/-!
# Reparametrised ends

An isomorphism of spin surfaces moves an end of a spin linked bordism.  Moving an end respects
equivalence and commutes with composition and disjoint union, and an isomorphism may be moved
across the seam of a composite.

## Main definitions

* `Canon.SpinLinkedBordism.postcomp`, `Canon.SpinLinkedBordism.precomp`.

## Main results

* `Canon.SpinLinkedBordism.postcomp_comp`, `comp_postcomp`, `precomp_comp`, `sum_postcomp`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (SpinIso)

noncomputable section

namespace Canon

namespace LinkedBordism

section Weights

variable {S S' T T' U U' : ExtendedSurface}

/-- Moving the outgoing end before or after gluing gives one weight. -/
theorem weight_comp_postcomp (M : LinkedBordism S T) (N : LinkedBordism T U)
    (φ : U.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U'.surface.carrier)
    (hφ : IsOrientationPreserving U.surface.orientation U'.surface.orientation φ)
    (h : ExtendedSurface.PreservesLagrangian φ) :
    (M.comp (N.postcomp φ hφ)).weight = ((M.comp N).postcomp φ hφ).weight :=
  (((IsEquivalent.refl M).comp (N.comp_cylinder φ hφ h).symm).trans
    ((M.comp_assoc N _).symm.trans ((M.comp N).comp_cylinder φ hφ h))).weight_eq

/-- Moving the incoming end before or after gluing gives one weight. -/
theorem weight_precomp_comp (φ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hφ : IsOrientationPreserving S'.surface.orientation S.surface.orientation φ)
    (h : ExtendedSurface.PreservesLagrangian φ) (M : LinkedBordism S T) (N : LinkedBordism T U) :
    ((precomp φ hφ M).comp N).weight = (precomp φ hφ (M.comp N)).weight :=
  (((cylinder_comp φ hφ h M).symm.comp (IsEquivalent.refl N)).trans
    ((comp_assoc _ M N).trans (cylinder_comp φ hφ h (M.comp N)))).weight_eq

/-- Moving a diffeomorphism across the seam keeps the weight. -/
theorem weight_comp_precomp (M : LinkedBordism S T) (N : LinkedBordism T' U)
    (φ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hφ : IsOrientationPreserving T.surface.orientation T'.surface.orientation φ)
    (h : ExtendedSurface.PreservesLagrangian φ) :
    (M.comp (precomp φ hφ N)).weight = ((M.postcomp φ hφ).comp N).weight :=
  (((IsEquivalent.refl M).comp (cylinder_comp φ hφ h N).symm).trans
    ((M.comp_assoc _ N).symm.trans
      ((M.comp_cylinder φ hφ h).comp (IsEquivalent.refl N)))).weight_eq

end Weights

variable {S S' T T' : BordismB.ExtendedSpinSurface}
  (M : LinkedBordism S.toExtendedSurface.toOther T.toExtendedSurface.toOther)

/-- The identity map fixes framed points. -/
theorem image_tangentMap_id {A : Type} [TopologicalSpace A]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
    (V : Set (TangentBundle (collarModel 2) A)) :
    tangentMap (collarModel 2) (collarModel 2) id '' V = V := by
  rw [tangentMap_id, image_id]

/-- The outgoing frames of a bordism with its outgoing end moved. -/
theorem outFreeFrame_postcomp (g : SpinIso T T')
    (p : _root_.Manifold.OrientedFrameBundle T'.toExtendedSurface.surface.orientation) :
    (M.postcomp g.toDiffeomorph g.isOrientationPreserving :
        LinkedBordism _ T'.toExtendedSurface.toOther).outFreeFrame p =
      M.outFreeFrame (push g.symm.preserves g.symm.contMDiff p) :=
  Eq.trans (_root_.Manifold.OrientedFrameBundle.push_id
      (o := (M.postcomp g.toDiffeomorph g.isOrientationPreserving :
        LinkedBordism _ T'.toExtendedSurface.toOther).freeOrientation) _ _ _).symm
    (push_outFreeFrame_map (M := (M.postcomp g.toDiffeomorph g.isOrientationPreserving :
        LinkedBordism S.toExtendedSurface.toOther T'.toExtendedSurface.toOther)) (N := M)
      (f := id) (_root_.Manifold.Orientation.Preserves.id _) contMDiff_id (fun _ h => h)
      g.symm.preserves g.symm.contMDiff (fun _ => Eventually.of_forall fun _ => rfl) p)

/-- The incoming frames of a bordism with its incoming end moved. -/
theorem inFreeFrame_precomp (g : SpinIso S' S)
    (p : _root_.Manifold.OrientedFrameBundle S'.toExtendedSurface.surface.orientation) :
    (LinkedBordism.precomp g.toDiffeomorph g.isOrientationPreserving M :
        LinkedBordism S'.toExtendedSurface.toOther T.toExtendedSurface.toOther).inFreeFrame p =
      M.inFreeFrame (push g.preserves g.contMDiff p) := by
  let P : LinkedBordism S'.toExtendedSurface.toOther T.toExtendedSurface.toOther :=
    LinkedBordism.precomp g.toDiffeomorph g.isOrientationPreserving M
  have h := push_inFreeFrame_map (M := P) (N := M) (f := id)
    (_root_.Manifold.Orientation.Preserves.id P.bordism.orientationB) contMDiff_id (fun _ h => h)
    g.preserves g.contMDiff (fun _ => Eventually.of_forall fun _ => rfl) p
  exact (_root_.Manifold.OrientedFrameBundle.push_id (o := P.freeOrientation) _ _ _).symm.trans h

end LinkedBordism

namespace SpinLinkedBordism

variable {S S' T T' U : BordismB.ExtendedSpinSurface}

/-- The bordism with its outgoing end moved by an isomorphism. -/
def postcomp (M : SpinLinkedBordism S T) (g : SpinIso T T') : SpinLinkedBordism S T' where
  toLinkedBordism := M.toLinkedBordism.postcomp g.toDiffeomorph g.isOrientationPreserving
  spin := M.spin
  restricts_in := M.restricts_in
  restricts_out := by
    refine Eq.trans ?_ g.symm.comap_spin
    rw [← M.restricts_out]
    refine Eq.trans (congrArg (M.spin.transport.comap ·) (ContinuousMap.ext fun p => ?_))
      (PathTransport.comap_comp _ M.outFreeFrame (push g.symm.preserves g.symm.contMDiff))
    exact M.toLinkedBordism.outFreeFrame_postcomp g p
  twisted := M.twisted

/-- The bordism with its incoming end moved by an isomorphism. -/
def precomp (g : SpinIso S' S) (M : SpinLinkedBordism S T) : SpinLinkedBordism S' T where
  toLinkedBordism := LinkedBordism.precomp g.toDiffeomorph g.isOrientationPreserving
    M.toLinkedBordism
  spin := M.spin
  restricts_in := by
    refine Eq.trans ?_ g.comap_spin
    rw [← M.restricts_in]
    refine Eq.trans (congrArg (M.spin.transport.comap ·) (ContinuousMap.ext fun p => ?_))
      (PathTransport.comap_comp _ M.inFreeFrame (push g.preserves g.contMDiff))
    exact M.toLinkedBordism.inFreeFrame_precomp g p
  restricts_out := M.restricts_out
  twisted := M.twisted

/-- Moving the outgoing end does not change the frames of the ends. -/
theorem freeEndFrames_postcomp (M : SpinLinkedBordism S T) (g : SpinIso T T') :
    (M.postcomp g).freeEndFrames = M.freeEndFrames := by
  refine congrArg₂ _ rfl (Subset.antisymm ?_ ?_)
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (M.toLinkedBordism.outFreeFrame_postcomp g p).symm⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨push g.preserves g.contMDiff p,
      (M.toLinkedBordism.outFreeFrame_postcomp g _).trans (congrArg _ ?_)⟩
    refine (push_push g.preserves g.symm.preserves (g.trans g.symm).preserves g.contMDiff
      g.symm.contMDiff p).trans ((isImageFrame_push _ _ p).eq
        ⟨(g.toDiffeomorph.symm_apply_apply _).symm, fun i => ?_⟩)
    rw [show (g.symm.toDiffeomorph ∘ g.toDiffeomorph :
        T.toExtendedSurface.surface.carrier → _) = id from
      funext g.toDiffeomorph.symm_apply_apply, tangentMap_id]
    rfl

/-- Moving the incoming end does not change the frames of the ends. -/
theorem freeEndFrames_precomp (g : SpinIso S' S) (M : SpinLinkedBordism S T) :
    (M.precomp g).freeEndFrames = M.freeEndFrames := by
  refine congrArg₂ _ (Subset.antisymm ?_ ?_) rfl
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (M.toLinkedBordism.inFreeFrame_precomp g p).symm⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨push g.symm.preserves g.symm.contMDiff p,
      (M.toLinkedBordism.inFreeFrame_precomp g _).trans (congrArg _ ?_)⟩
    refine (push_push g.symm.preserves g.preserves (g.symm.trans g).preserves g.symm.contMDiff
      g.contMDiff p).trans ((isImageFrame_push _ _ p).eq
        ⟨(g.toDiffeomorph.apply_symm_apply _).symm, fun i => ?_⟩)
    rw [show (g.toDiffeomorph ∘ g.symm.toDiffeomorph :
        S.toExtendedSurface.surface.carrier → _) = id from
      funext g.toDiffeomorph.apply_symm_apply, tangentMap_id]
    rfl

/-- Moving the outgoing end respects equivalence. -/
theorem IsEquivalent.postcomp {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N)
    (g : SpinIso T T') : (M.postcomp g).IsEquivalent (N.postcomp g) := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  refine ⟨hw, φ, hK, hφ, hin, fun y => ?_, hl, ?_⟩
  · exact ((g.toDiffeomorph.symm.continuous.prodMap continuous_id).tendsto' _
      (g.toDiffeomorph.symm y, 0) rfl).eventually (hout (g.toDiffeomorph.symm y))
  · rw [freeEndFrames_postcomp]
    exact hq

/-- Moving the incoming end respects equivalence. -/
theorem IsEquivalent.precomp {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N)
    (g : SpinIso S' S) : (M.precomp g).IsEquivalent (N.precomp g) := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  refine ⟨hw, φ, hK, hφ, fun x => ?_, hout, hl, ?_⟩
  · exact ((g.toDiffeomorph.continuous.prodMap continuous_id).tendsto' _
      (g.toDiffeomorph x, 0) rfl).eventually (hin (g.toDiffeomorph x))
  · rw [freeEndFrames_precomp]
    exact hq

/-- A bordism moved twice is moved by the composite. -/
theorem postcomp_postcomp (M : SpinLinkedBordism S T) (g : SpinIso T T') (h : SpinIso T' U) :
    ((M.postcomp g).postcomp h).IsEquivalent (M.postcomp (g.trans h)) :=
  ⟨rfl, Diffeomorph.refl _ _ _, fun _ hx => hx, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => Eventually.of_forall fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl,
    LinkedBordism.image_tangentMap_id M.link.support,
    _root_.Manifold.RigidSpinStructure.isPullback_id M.spin _⟩

/-- A bordism moved by the identity is equivalent to itself. -/
theorem postcomp_refl (M : SpinLinkedBordism S T) :
    (M.postcomp (.refl T)).IsEquivalent M :=
  ⟨rfl, Diffeomorph.refl _ _ _, fun _ hx => hx, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => Eventually.of_forall fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl,
    LinkedBordism.image_tangentMap_id M.link.support,
    _root_.Manifold.RigidSpinStructure.isPullback_id M.spin _⟩

/-- **An outgoing end may be moved before or after composing.** -/
theorem comp_postcomp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    (g : SpinIso U T') : (M.comp (N.postcomp g)).IsEquivalent ((M.comp N).postcomp g) := by
  let Φ : (M.comp (N.postcomp g)).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((M.comp N).postcomp g).bordism.carrier :=
    (show (M.bordism.gluing (N.postcomp g).bordism).Space ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (M.bordism.gluing N.bordism).Space from
      Diffeomorph.refl (collarModel 2) (M.bordism.gluing N.bordism).Space ∞)
  refine isEquivalent_comp M (N.postcomp g) ((M.comp N).postcomp g)
    (LinkedBordism.weight_comp_postcomp (S := S.toExtendedSurface.toOther)
      (T := T.toExtendedSurface.toOther) (U := U.toExtendedSurface.toOther)
      (U' := T'.toExtendedSurface.toOther) M.toLinkedBordism N.toLinkedBordism g.toDiffeomorph
      g.isOrientationPreserving g.preservesLagrangian)
    Φ (_root_.Manifold.Orientation.Preserves.id _)
    (fun _ => .rfl) (fun _ => Eventually.of_forall fun _ => rfl) ?_ (M.comp N).spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M.inlFree N.toLinkedBordism) (fun _ => rfl) (isSpinComp_comp M N).1
    (f₂ := M.inrFree N.toLinkedBordism) (fun _ => rfl) ?_
  · exact LinkedBordism.image_tangentMap_id _
  · rw [freeEndFrames_postcomp]
    exact (isSpinComp_comp M N).2

/-- **An incoming end may be moved before or after composing.** -/
theorem precomp_comp (g : SpinIso S' S) (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    ((M.precomp g).comp N).IsEquivalent ((M.comp N).precomp g) := by
  let Φ : ((M.precomp g).comp N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((M.comp N).precomp g).bordism.carrier :=
    (show ((M.precomp g).bordism.gluing N.bordism).Space ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (M.bordism.gluing N.bordism).Space from
      Diffeomorph.refl (collarModel 2) (M.bordism.gluing N.bordism).Space ∞)
  refine isEquivalent_comp (M.precomp g) N ((M.comp N).precomp g)
    (LinkedBordism.weight_precomp_comp (S' := S'.toExtendedSurface.toOther)
      (S := S.toExtendedSurface.toOther) (T := T.toExtendedSurface.toOther)
      (U := U.toExtendedSurface.toOther) g.toDiffeomorph g.isOrientationPreserving
      g.preservesLagrangian M.toLinkedBordism N.toLinkedBordism)
    Φ (_root_.Manifold.Orientation.Preserves.id _)
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => .rfl) ?_ (M.comp N).spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M.inlFree N.toLinkedBordism) (fun _ => rfl) ?_
    (f₂ := M.inrFree N.toLinkedBordism) (fun _ => rfl) (isSpinComp_comp M N).2
  · exact LinkedBordism.image_tangentMap_id _
  · rw [freeEndFrames_precomp]
    exact (isSpinComp_comp M N).1

/-- **An isomorphism may be moved across a seam.** -/
theorem comp_precomp (M : SpinLinkedBordism S T) (g : SpinIso T T')
    (N : SpinLinkedBordism T' U) :
    (M.comp (N.precomp g)).IsEquivalent ((M.postcomp g).comp N) := by
  have h := g.preservesLagrangian
  let G₀ := M.bordism.gluing (N.precomp g).bordism
  let G₁ := (M.postcomp g).bordism.gluing N.bordism
  have hR : Manifold.CollarGluing.IsReparam G₀ G₁ g.toDiffeomorph := by
    refine ⟨fun p => ?_, fun _ => rfl⟩
    change M.bordism.outCollar p =
      M.bordism.outCollar (g.toDiffeomorph.symm (g.toDiffeomorph p.1), p.2)
    rw [g.toDiffeomorph.symm_apply_apply]
  let Φ : (M.comp (N.precomp g)).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((M.postcomp g).comp N).bordism.carrier := hR.diffeomorph
  refine isEquivalent_comp M (N.precomp g) ((M.postcomp g).comp N) ?_ Φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (hR.isOrientationPreserving_diffeomorph
        (a₁ := M.bordism.isOrientationPreserving_gluing₁ (N.precomp g).bordism)
        (a₂ := M.bordism.isOrientationReversing_gluing₂ (N.precomp g).bordism)
        (b₁ := (M.postcomp g).bordism.isOrientationPreserving_gluing₁ N.bordism)
        (b₂ := (M.postcomp g).bordism.isOrientationReversing_gluing₂ N.bordism)))
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl) ?_
    ((M.postcomp g).comp N).spin (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := (M.postcomp g).inlFree N.toLinkedBordism) (fun _ => rfl) ?_
    (f₂ := (M.postcomp g).inrFree N.toLinkedBordism) (fun _ => rfl) ?_
  · exact LinkedBordism.weight_comp_precomp (S := S.toExtendedSurface.toOther)
      (T := T.toExtendedSurface.toOther) (T' := T'.toExtendedSurface.toOther)
      (U := U.toExtendedSurface.toOther) M.toLinkedBordism N.toLinkedBordism g.toDiffeomorph
      g.isOrientationPreserving h
  · refine (LinkedBordism.image_support_comp M.toLinkedBordism (N.precomp g).toLinkedBordism
      fun x _ => Φ.mdifferentiable (by simp) x).trans ?_
    exact (LinkedBordism.support_comp (M.postcomp g).toLinkedBordism N.toLinkedBordism).symm
  · rw [← freeEndFrames_postcomp M g]
    exact (isSpinComp_comp (M.postcomp g) N).1
  · rw [freeEndFrames_precomp]
    exact (isSpinComp_comp (M.postcomp g) N).2

/-- **Moving the outgoing ends of a disjoint union.** -/
theorem sum_postcomp {S₁ T₁ T₁' : BordismB.ExtendedSpinSurface} (M : SpinLinkedBordism S T)
    (N : SpinLinkedBordism S₁ T₁) (g : SpinIso T T') (h : SpinIso T₁ T₁') :
    ((M.postcomp g).sum (N.postcomp h)).IsEquivalent ((M.sum N).postcomp (g.sumCongr h)) := by
  refine isEquivalent_sum (M.postcomp g) (N.postcomp h) ((M.sum N).postcomp (g.sumCongr h)) rfl
    (Diffeomorph.refl _ _ _) (_root_.Manifold.Orientation.Preserves.id _)
    (fun _ => Eventually.of_forall fun _ => rfl) (fun x => Eventually.of_forall ?_) ?_ (M.sum N).spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := M.sumInlFree N.toLinkedBordism) (fun _ => rfl) ?_
    (f₂ := M.sumInrFree N.toLinkedBordism) (fun _ => rfl) ?_
  · rintro ⟨a | a, t⟩ <;> rfl
  · exact LinkedBordism.image_tangentMap_id _
  · exact (comap_sum_inl M N ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap
      (M.preserves_sumInlFree N.toLinkedBordism) (M.contMDiff_sumInlFree _) (M.sum N).spin).mono
        (subset_univ _)
  · exact (comap_sum_inr M N ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap
      (M.preserves_sumInrFree N.toLinkedBordism) (M.contMDiff_sumInrFree _) (M.sum N).spin).mono
        (subset_univ _)

end SpinLinkedBordism

end Canon

end
