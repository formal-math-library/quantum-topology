/-
The associativity, symmetry and units of disjoint unions of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Reparam
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SpinIsoSum

/-!
# Naturality of associativity, symmetry and units

Re-bracketing, exchanging and dropping an empty part of a disjoint union of spin linked bordisms
are equivalences, the ends moved by the same operations on spin surfaces.

## Main results

* `Canon.SpinLinkedBordism.sum_assoc_natural`, `sum_comm_natural`, `sum_empty_natural`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (SpinIso)

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S T S' T' S'' T'' : BordismB.ExtendedSpinSurface}

/-- A structure pulls back from a disjoint union when it does to both parts. -/
theorem isPullback_sum {M : SpinLinkedBordism S T} {N : SpinLinkedBordism S' T'} {A : Type}
    [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
    [IsManifold (collarModel 2) 1 A] {o : _root_.Manifold.Orientation (collarModel 2) A}
    {f : (M.sum N).linkFree → A} (hf : (M.sum N).freeOrientation.Preserves o f)
    (hc : ContMDiff (collarModel 2) (collarModel 2) 1 f) {q : _root_.Manifold.RigidSpinStructure o}
    (h₁ : M.spin.IsPullback (f ∘ M.sumInlFree N.toLinkedBordism) q M.freeEndFrames)
    (h₂ : N.spin.IsPullback (f ∘ M.sumInrFree N.toLinkedBordism) q N.freeEndFrames) :
    (M.sum N).spin.IsPullback f q (M.sum N).freeEndFrames := by
  have hi := isPullback_id_sum (M := M) (N := N)
    (q := _root_.Manifold.RigidSpinStructure.comap hf hc q) (comap_sum_inl M N) (comap_sum_inr M N)
    (h₁.comap_right (M.preserves_sumInlFree _) hf
      (hf.comp (M.preserves_sumInlFree _) (hc.mdifferentiable one_ne_zero)
        ((M.contMDiff_sumInlFree _).mdifferentiable one_ne_zero))
      (M.contMDiff_sumInlFree _) hc rfl)
    (h₂.comap_right (M.preserves_sumInrFree _) hf
      (hf.comp (M.preserves_sumInrFree _) (hc.mdifferentiable one_ne_zero)
        ((M.contMDiff_sumInrFree _).mdifferentiable one_ne_zero))
      (M.contMDiff_sumInrFree _) hc rfl)
  exact hi.comp (_root_.Manifold.Orientation.Preserves.id _) hf hf contMDiff_id hc
    (_root_.Manifold.RigidSpinStructure.isPullback_comap hf hc q) fun p _ => mem_univ _

/-- The part `M` of a disjoint union pulls back along its inclusion. -/
theorem isPullback_sumInl (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T')
    {B : Set (_root_.Manifold.OrientedFrameBundle M.freeOrientation)} :
    M.spin.IsPullback
      (show M.linkFree → (M.sum N).linkFree from M.sumInlFree N.toLinkedBordism)
      (M.sum N).spin B :=
  (comap_sum_inl M N ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap
    (M.preserves_sumInlFree N.toLinkedBordism) (M.contMDiff_sumInlFree _) (M.sum N).spin).mono
      (subset_univ _)

/-- The part `N` of a disjoint union pulls back along its inclusion. -/
theorem isPullback_sumInr (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T')
    {B : Set (_root_.Manifold.OrientedFrameBundle N.freeOrientation)} :
    N.spin.IsPullback
      (show N.linkFree → (M.sum N).linkFree from M.sumInrFree N.toLinkedBordism)
      (M.sum N).spin B :=
  (comap_sum_inr M N ▸ _root_.Manifold.RigidSpinStructure.isPullback_comap
    (M.preserves_sumInrFree N.toLinkedBordism) (M.contMDiff_sumInrFree _) (M.sum N).spin).mono
      (subset_univ _)

/-- To move the outgoing end by `g` is to undo the move of the other side. -/
theorem postcomp_isEquivalent_of {U : BordismB.ExtendedSpinSurface} {X : SpinLinkedBordism S T}
    {Y : SpinLinkedBordism S U} (g : SpinIso T U) (h : X.IsEquivalent (Y.postcomp g.symm)) :
    (X.postcomp g).IsEquivalent Y := by
  refine (h.postcomp g).trans ((postcomp_postcomp Y g.symm g).trans ?_)
  rw [SpinIso.symm_trans]
  exact postcomp_refl Y

/-- **The exchange of two parts is natural.** -/
theorem sum_comm_natural (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T') :
    ((M.sum N).postcomp (SpinIso.sumComm T T')).IsEquivalent
      ((N.sum M).precomp (SpinIso.sumComm S S')) := by
  refine postcomp_isEquivalent_of _ ?_
  let K := ((N.sum M).precomp (SpinIso.sumComm S S')).postcomp (SpinIso.sumComm T T').symm
  let Φ : (M.sum N).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier :=
    Diffeomorph.sumComm (collarModel 2) M.bordism.carrier ∞ N.bordism.carrier
  refine isEquivalent_sum M N K (add_comm M.weight N.weight) Φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (isOrientationPreserving_sumComm M.bordism.orientation N.bordism.orientation))
    (fun x => Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl))
    (fun x => Eventually.of_forall (by rintro ⟨a | a, t⟩ <;> rfl)) ?_ K.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := N.sumInrFree M.toLinkedBordism) (fun _ => rfl) (isPullback_sumInr N M)
    (f₂ := N.sumInlFree M.toLinkedBordism) (fun _ => rfl) (isPullback_sumInl N M)
  refine (LinkedBordism.image_support_sum M.toLinkedBordism N.toLinkedBordism
    fun x _ => Φ.mdifferentiable (by simp) x).trans ?_
  exact (union_comm _ _).trans (N.toLinkedBordism.support_sumOver M.toLinkedBordism).symm

/-- **Re-bracketing is natural.** -/
theorem sum_assoc_natural (M : SpinLinkedBordism S T) (N : SpinLinkedBordism S' T')
    (P : SpinLinkedBordism S'' T'') :
    (((M.sum N).sum P).postcomp (SpinIso.sumAssoc T T' T'')).IsEquivalent
      ((M.sum (N.sum P)).precomp (SpinIso.sumAssoc S S' S'')) := by
  refine postcomp_isEquivalent_of _ ?_
  let K := ((M.sum (N.sum P)).precomp (SpinIso.sumAssoc S S' S'')).postcomp
    (SpinIso.sumAssoc T T' T'').symm
  let Φ : ((M.sum N).sum P).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier :=
    Diffeomorph.sumAssoc (collarModel 2) M.bordism.carrier ∞ N.bordism.carrier P.bordism.carrier
  have hΦ : ((M.sum N).sum P).bordism.orientationB.Preserves K.bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (isOrientationPreserving_sumAssoc M.bordism.orientation N.bordism.orientation
        P.bordism.orientation (by simp))
  have hd : MDifferentiable (collarModel 2) (collarModel 2) Φ := Φ.mdifferentiable (by simp)
  have hl : tangentMap (collarModel 2) (collarModel 2) Φ '' ((M.sum N).sum P).link.support =
      K.link.support := by
    refine (LinkedBordism.image_support_sum (M.sum N).toLinkedBordism P.toLinkedBordism
      fun x _ => hd x).trans ?_
    refine Eq.trans ?_ (M.toLinkedBordism.support_sumOver (N.sum P).toLinkedBordism).symm
    refine (congrArg₂ _ (LinkedBordism.image_support_sum M.toLinkedBordism N.toLinkedBordism
      fun x _ => ?_) rfl).trans ?_
    · exact (hd _).comp x ((isLocalDiffeomorph_inl (n := ∞)).mdifferentiable (by simp) x)
    refine (union_assoc _ _ _).trans (congrArg₂ _ rfl (Eq.symm ?_))
    exact LinkedBordism.image_support_sum N.toLinkedBordism P.toLinkedBordism
      fun x _ => (isLocalDiffeomorph_inr (n := ∞)).mdifferentiable (by simp) x
  have hK : ∀ x ∈ ((M.sum N).sum P).linkFree, Φ x ∈ K.linkFree := fun x hx =>
    mem_linkFree_of_image_support Φ hl hx
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hP := _root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hΦ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hK
  refine isEquivalent_sum (M.sum N) P K (add_assoc M.weight N.weight P.weight) Φ hΦ
    (fun x => Eventually.of_forall (by rintro ⟨(a | a) | a, t⟩ <;> rfl))
    (fun x => Eventually.of_forall (by rintro ⟨(a | a) | a, t⟩ <;> rfl)) hl K.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := _root_.Manifold.opensMap Φ hK ∘ (M.sum N).sumInlFree P.toLinkedBordism)
    (fun _ => rfl) ?_
    (f₂ := M.sumInrFree (N.sum P).toLinkedBordism ∘ N.sumInrFree P.toLinkedBordism)
    (fun _ => rfl) ?_
  · have hP₁ := hP.comp ((M.sum N).preserves_sumInlFree P.toLinkedBordism)
      (hC.mdifferentiable one_ne_zero)
      (((M.sum N).contMDiff_sumInlFree P.toLinkedBordism).mdifferentiable one_ne_zero)
    refine isPullback_sum hP₁ (hC.comp ((M.sum N).contMDiff_sumInlFree _)) ?_ ?_
    · exact isPullback_sumInl M (N.sum P)
    · exact (isPullback_sumInl N P).comp (N.preserves_sumInlFree _) (M.preserves_sumInrFree _)
        ((M.preserves_sumInrFree _).comp (N.preserves_sumInlFree _)
          ((M.contMDiff_sumInrFree (N.sum P).toLinkedBordism).mdifferentiable one_ne_zero)
          ((N.contMDiff_sumInlFree P.toLinkedBordism).mdifferentiable one_ne_zero))
        (N.contMDiff_sumInlFree _) (M.contMDiff_sumInrFree _)
        (isPullback_sumInr M (N.sum P) (B := univ)) fun p _ => mem_univ _
  · exact (isPullback_sumInr N P).comp (N.preserves_sumInrFree _) (M.preserves_sumInrFree _)
      ((M.preserves_sumInrFree _).comp (N.preserves_sumInrFree _)
        ((M.contMDiff_sumInrFree (N.sum P).toLinkedBordism).mdifferentiable one_ne_zero)
        ((N.contMDiff_sumInrFree P.toLinkedBordism).mdifferentiable one_ne_zero))
      (N.contMDiff_sumInrFree _) (M.contMDiff_sumInrFree _)
      (isPullback_sumInr M (N.sum P) (B := univ)) fun p _ => mem_univ _

/-- **An empty part without weight may be dropped.** -/
theorem sum_empty_natural (M : SpinLinkedBordism S T)
    (E : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty)
    [IsEmpty E.bordism.carrier] (hw : E.weight = 0) :
    ((M.sum E).postcomp (SpinIso.sumEmpty T)).IsEquivalent
      (M.precomp (SpinIso.sumEmpty S)) := by
  refine postcomp_isEquivalent_of _ ?_
  let K := (M.precomp (SpinIso.sumEmpty S)).postcomp (SpinIso.sumEmpty T).symm
  let Φ : (M.sum E).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.bordism.carrier :=
    Diffeomorph.sumEmpty (collarModel 2) M.bordism.carrier (M' := E.bordism.carrier) ∞
  refine isEquivalent_sum M E K (show M.weight + E.weight = M.weight by rw [hw, add_zero]) Φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (isOrientationPreserving_sumEmpty M.bordism.orientation E.bordism.orientation (by simp)))
    (fun x => Eventually.of_forall ?_) (fun x => Eventually.of_forall ?_) ?_ K.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := (id : M.linkFree → M.linkFree)) (fun _ => rfl)
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₂ := fun x => isEmptyElim x.1) (fun x => isEmptyElim x.1) ?_
  · rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a
  · rintro ⟨a | a, t⟩
    · rfl
    · exact isEmptyElim a
  · refine (LinkedBordism.image_support_sum M.toLinkedBordism E.toLinkedBordism
      fun x _ => Φ.mdifferentiable (by simp) x).trans ?_
    rw [show E.link.support = ∅ from eq_empty_of_forall_notMem fun v _ => isEmptyElim v.proj,
      image_empty, union_empty]
    exact LinkedBordism.image_tangentMap_id _
  · have : IsEmpty E.linkFree := Subtype.isEmpty_of_false fun x => isEmptyElim x
    refine (_root_.Manifold.RigidSpinStructure.isPullback_iff
      (_root_.Manifold.Orientation.preserves_of_isEmpty _ _ _) fun x => isEmptyElim x).2
      ⟨fun _ => 1, fun _ _ => rfl, PathTransport.ext' fun {a b} γ => isEmptyElim (proj a)⟩

end Canon.SpinLinkedBordism

end
