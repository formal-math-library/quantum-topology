/-
Composition of spin linked bordisms is associative.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Assoc

/-!
# Associativity of composition

Both bracketings of three spin linked bordisms are equivalent: the structure on the right
bracketing may be moved, by marks fixing the end frames, so that the composite of the last two
pulls back exactly; then it pulls back to each of the three relative to all their end frames.

## Main results

* `Canon.SpinLinkedBordism.comp_assoc`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T U R : BordismB.ExtendedSpinSurface}

/-- A glued structure may be moved, relative to the frames of the ends, to one that restricts
exactly to the second factor and still relatively to the first. -/
theorem exists_exact_right {M : SpinLinkedBordism S T} {N : SpinLinkedBordism T U}
    {q₀ : _root_.Manifold.RigidSpinStructure
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation} (h₀ : IsSpinComp M N q₀) :
    ∃ q : _root_.Manifold.RigidSpinStructure
        (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation,
      q.IsPullback id q₀ (M.toLinkedBordism.comp N.toLinkedBordism).freeEndFrames ∧
      M.spin.IsPullback (M.inlFree N.toLinkedBordism) q M.freeEndFrames ∧
      N.spin.IsPullback (M.inrFree N.toLinkedBordism) q univ := by
  obtain ⟨oT, β, hS, -⟩ := M.exists_freeSeamCover N.toLinkedBordism
  have hP := M.preserves_inrFree N.toLinkedBordism
  have hC := M.contMDiff_inrFree N.toLinkedBordism
  obtain ⟨k, hk, hk', e⟩ := h₀.2.exists_gauge_eq_comap hP hC
    (_root_.Manifold.OrientedFrameBundle.isEmbedding_push hP hC
      hS.isClosedEmbedding₂.isEmbedding).injective
  have hl : ∀ a ∈ M.freeEndFrames, k (M.pushInl N.toLinkedBordism a) = 1 := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine hk' _ ?_
      rintro ⟨b, hb⟩
      have h : (M.bordism.gluing N.bordism).inr b.1.1.1 =
          (M.bordism.gluing N.bordism).inl (M.bordism.inCollar (p.1.1, 0)) :=
        (congrArg Subtype.val (congrArg proj hb)).trans
          (congrArg (M.bordism.gluing N.bordism).inl (M.proj_inFreeFrame p))
      obtain ⟨y, hy, -⟩ := (M.bordism.gluing N.bordism).inl_eq_inr_iff.1 h.symm
      exact disjoint_left.1 M.bordism.disjoint_collars ⟨_, rfl⟩ ⟨(y, 0), hy.symm⟩
    · rw [M.toLinkedBordism.pushInl_outFreeFrame N.toLinkedBordism p]
      exact hk _ (Or.inl ⟨p, rfl⟩)
  refine ⟨q₀.gauge k, _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2
      ⟨k, fun p hp => ?_, rfl⟩,
    h₀.1.gauge_right (M.preserves_inlFree _) (M.contMDiff_inlFree _) hl, ?_⟩
  · rcases mem_freeEndFrames_comp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hl a ha
    · exact hk b hb
  · rw [e]
    exact _root_.Manifold.RigidSpinStructure.isPullback_comap hP hC _

/-- **Composition is associative.** -/
theorem comp_assoc (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    (P : SpinLinkedBordism U R) : ((M.comp N).comp P).IsEquivalent (M.comp (N.comp P)) := by
  let G₁ := M.bordism.gluing N.bordism
  let G₂ := N.bordism.gluing P.bordism
  let G := (M.bordism.comp N.bordism).gluing P.bordism
  let G' := M.bordism.gluing (N.bordism.comp P.bordism)
  have hA : Manifold.CollarGluing.AssocData G₁ G₂ G G' :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, N.bordism.disjoint_collars⟩
  let Φ : ((M.comp N).comp P).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M.comp (N.comp P)).bordism.carrier := hA.diffeomorph
  have hΦ : ((M.comp N).comp P).bordism.orientationB.Preserves
      (M.comp (N.comp P)).bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (hA.isOrientationPreserving_diffeomorph
        (a₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism)
        (a₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism)
        (b₁ := N.bordism.isOrientationPreserving_gluing₁ P.bordism)
        (b₂ := N.bordism.isOrientationReversing_gluing₂ P.bordism)
        (d₁ := (M.bordism.comp N.bordism).isOrientationPreserving_gluing₁ P.bordism)
        (d₂ := (M.bordism.comp N.bordism).isOrientationReversing_gluing₂ P.bordism)
        (e₁ := M.bordism.isOrientationPreserving_gluing₁ (N.bordism.comp P.bordism))
        (e₂ := M.bordism.isOrientationReversing_gluing₂ (N.bordism.comp P.bordism)))
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  have hl : tangentMap (collarModel 2) (collarModel 2) Φ '' ((M.comp N).comp P).link.support =
      (M.comp (N.comp P)).link.support := by
    have hl₁ : ∀ x, (collarModel 2).IsInteriorPoint x →
        MDifferentiableAt (collarModel 2) (collarModel 2)
          (Φ ∘ ((M.comp N).bordism.gluing P.bordism).inl) x := fun x hx =>
      (hd _).comp x ((LinkedBordism.isLocalDiffeomorphAt_inl _ _ hx).mdifferentiableAt (by simp))
    have hr : ∀ x, (collarModel 2).IsInteriorPoint x →
        MDifferentiableAt (collarModel 2) (collarModel 2)
          (M.bordism.gluing (N.bordism.comp P.bordism)).inr x := fun x hx =>
      (LinkedBordism.isLocalDiffeomorphAt_inr M.bordism _ hx).mdifferentiableAt (by simp)
    refine (LinkedBordism.image_support_comp (M.comp N).toLinkedBordism P.toLinkedBordism
      fun x _ => hd x).trans ?_
    refine (congrArg (· ∪ _) (LinkedBordism.image_support_comp M.toLinkedBordism N.toLinkedBordism
      hl₁)).trans ?_
    refine (union_assoc _ _ _).trans
      (Eq.trans ?_ (LinkedBordism.support_comp M.toLinkedBordism (N.comp P).toLinkedBordism).symm)
    exact congrArg₂ _ rfl
      (LinkedBordism.image_support_comp N.toLinkedBordism P.toLinkedBordism hr).symm
  have hK : ∀ x ∈ ((M.comp N).comp P).linkFree, Φ x ∈ (M.comp (N.comp P)).linkFree := fun x hx =>
    mem_linkFree_of_image_support Φ hl hx
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  obtain ⟨q, hq, hM, hNP⟩ := exists_exact_right (isSpinComp_comp M (N.comp P))
  have hPΦ := _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hΦ x
  have hCΦ := _root_.Manifold.contMDiff_opensMap hc hK
  have hP₁ := hPΦ.comp ((M.comp N).preserves_inlFree P.toLinkedBordism)
    (hCΦ.mdifferentiable one_ne_zero)
    (((M.comp N).contMDiff_inlFree P.toLinkedBordism).mdifferentiable one_ne_zero)
  have hC₁ := hCΦ.comp ((M.comp N).contMDiff_inlFree P.toLinkedBordism)
  have hPr := M.preserves_inrFree (N.comp P).toLinkedBordism
  have hCr := M.contMDiff_inrFree (N.comp P).toLinkedBordism
  have hPN := hPr.comp (N.preserves_inlFree P.toLinkedBordism) (hCr.mdifferentiable one_ne_zero)
    ((N.contMDiff_inlFree P.toLinkedBordism).mdifferentiable one_ne_zero)
  have hPP := hPr.comp (N.preserves_inrFree P.toLinkedBordism) (hCr.mdifferentiable one_ne_zero)
    ((N.contMDiff_inrFree P.toLinkedBordism).mdifferentiable one_ne_zero)
  have hN' := (isSpinComp_comp N P).1.comp (N.preserves_inlFree P.toLinkedBordism) hPr hPN
    (N.contMDiff_inlFree P.toLinkedBordism) hCr hNP fun _ _ => mem_univ _
  have hP' := (isSpinComp_comp N P).2.comp (N.preserves_inrFree P.toLinkedBordism) hPr hPP
    (N.contMDiff_inrFree P.toLinkedBordism) hCr hNP fun _ _ => mem_univ _
  refine isEquivalent_comp (M.comp N) P (M.comp (N.comp P))
    (WeightedBordism.weight_comp_assoc M.toWeightedBordism N.toWeightedBordism P.toWeightedBordism)
    Φ hΦ (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl)
    hl q hq (f₁ := _root_.Manifold.opensMap Φ hK ∘ (M.comp N).inlFree P.toLinkedBordism)
    (fun _ => rfl) ?_
    (f₂ := M.inrFree (N.comp P).toLinkedBordism ∘ N.inrFree P.toLinkedBordism) (fun _ => rfl) hP'
  have h : IsSpinComp M N (_root_.Manifold.RigidSpinStructure.comap hP₁ hC₁ q) :=
    ⟨hM.comap_right (M.preserves_inlFree N.toLinkedBordism) hP₁
        (M.preserves_inlFree (N.comp P).toLinkedBordism) (M.contMDiff_inlFree _) hC₁
        (funext fun _ => Subtype.ext rfl),
      hN'.comap_right (M.preserves_inrFree N.toLinkedBordism) hP₁ hPN (M.contMDiff_inrFree _) hC₁
        (funext fun _ => Subtype.ext rfl)⟩
  exact (h.isPullback_id (isSpinComp_comp M N)).comp
    (_root_.Manifold.Orientation.Preserves.id _) hP₁ hP₁ contMDiff_id hC₁
    (_root_.Manifold.RigidSpinStructure.isPullback_comap hP₁ hC₁ q) fun _ _ => mem_univ _

end Canon.SpinLinkedBordism

end
