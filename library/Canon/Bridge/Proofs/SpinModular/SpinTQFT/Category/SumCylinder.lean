/-
The disjoint union of two identity cylinders is an identity cylinder.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ProductCylinder
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Other.Proofs.Lemmas.Manifold.SumCollar

/-!
# Identity cylinders of disjoint unions

A map of surfaces carries vertical frames to vertical frames, so a product structure on the
cylinder of a disjoint union restricts to product structures on the cylinders of the parts.

## Main results

* `Manifold.OrientedFrameBundle.push_pushMap_prodMap`.
* `Canon.SpinLinkedBordism.idCylinder_sum`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P P' : Type} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  [TopologicalSpace P'] [ChartedSpace G P'] [IsManifold J 1 P']
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W W' : Type} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  [TopologicalSpace W'] [ChartedSpace K W'] [IsManifold L 1 W']
  {oR : Orientation I R} {oP : Orientation J P} {oP' : Orientation J P'}
  {o : Orientation L W} {o' : Orientation L W'}
  {c : R × P → W} {c' : R × P' → W'} {g : P → P'} {f : W → W'}

/-- A map that is `g` on the slices carries product frames to product frames. -/
theorem push_pushMap_prodMap (hg : oP.Preserves oP' g) (hgd : ContMDiff J J 1 g)
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (hc' : (oR.prod oP').Preserves o' c') (hcd' : ContMDiff (I.prod J) L 1 c')
    (hf : o.Preserves o' f) (hfd : ContMDiff L L 1 f) (h : finrank ℝ (E × F) = finrank ℝ D)
    (e : ∀ z, f (c z) = c' (z.1, g z.2)) (u : OrientedFrameBundle oR)
    (p : OrientedFrameBundle oP) :
    push hf hfd (pushMap hc hcd h (prodMap oR oP (u, p))) =
      pushMap hc' hcd' h (prodMap oR oP' (u, push hg hgd p)) := by
  refine Subtype.ext (Prod.ext (e (u.1.1, p.1.1)) (funext fun k => ?_))
  show tangentMap L L f (tangentMap (I.prod J) L c ((prodMap oR oP (u, p)).1.2 _)) =
    tangentMap (I.prod J) L c' ((prodMap oR oP' (u, push hg hgd p)).1.2 _)
  have hd : MDifferentiable (I.prod J) (I.prod J) (Prod.map (id : R → R) g) :=
    mdifferentiable_id.prodMap (hgd.mdifferentiable one_ne_zero)
  rw [← tangentMap_comp_at _ (hfd.mdifferentiable one_ne_zero _)
      (hcd.mdifferentiable one_ne_zero _),
    show f ∘ c = c' ∘ Prod.map id g from funext e,
    tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _) (hd _)]
  refine congrArg (tangentMap (I.prod J) L c') ?_
  obtain ⟨b, -, hu⟩ := u.2
  obtain ⟨a, -, hv⟩ := p.2
  show tangentMap (I.prod J) (I.prod J) (Prod.map id g) ((equivTangentBundleProd I R J P).symm
      (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _))) =
    (equivTangentBundleProd I R J P').symm
      (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _))
  simp only [Fin.cast_eq_self]
  have hd' : ∀ (r : R) (x : P) (v : E) (w : F), tangentMap (I.prod J) (I.prod J)
      (Prod.map (id : R → R) g) ⟨(r, x), (v, w)⟩ = ⟨(r, g x), (v, mfderiv J J g x w)⟩ :=
    fun r x v w => by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (I.prod J) (I.prod J) (Prod.map id g) (r, x) (v, w) = _
      refine (DFunLike.congr_fun (mfderiv_prodMap (p := (r, x))
        (mdifferentiableAt_id : MDifferentiableAt I I id r)
        (hgd.mdifferentiable one_ne_zero x)) (v, w)).trans ?_
      simp only [mfderiv_id]
      rfl
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective
    (Fin.cast h.symm k)
  rw [← hl, Equiv.symm_apply_apply]
  cases l with
  | inl i =>
    simp only [Sum.elim_inl, hu]
    refine (hd' _ _ _ _).trans ?_
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl (map_zero _)))
  | inr i =>
    simp only [Sum.elim_inr, hv]
    refine (hd' _ _ _ _).trans ?_
    show _ = (equivTangentBundleProd I R J P').symm (_, tangentMap J J g (p.1.2 i))
    rw [hv]
    rfl

end Manifold.OrientedFrameBundle

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame)

variable {S S' : BordismB.ExtendedSpinSurface}

/-- A map of surfaces carries vertical frames to vertical frames, off the empty link. -/
theorem push_verticalFreeFrame
    {g : S.toExtendedSurface.surface.carrier → S'.toExtendedSurface.surface.carrier}
    (hg : S.toExtendedSurface.surface.orientation.Preserves
      S'.toExtendedSurface.surface.orientation g)
    (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    {F : (unitCylinder S.toExtendedSurface).linkFree → (unitCylinder S'.toExtendedSurface).linkFree}
    (hF : (unitCylinder S.toExtendedSurface).freeOrientation.Preserves
      (unitCylinder S'.toExtendedSurface).freeOrientation F)
    (hFd : ContMDiff (collarModel 2) (collarModel 2) 1 F)
    (e : ∀ x, (F x).1 = Prod.map g id x.1)
    (z : Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle
      S.toExtendedSurface.surface.orientation) :
    push hF hFd (verticalFreeFrame S.toExtendedSurface z) =
      verticalFreeFrame S'.toExtendedSurface (z.1, push hg hgd z.2) := by
  refine (isEmbedding_push_val _ (unitCylinder S'.toExtendedSurface).linkFree).injective ?_
  refine Eq.trans ?_ (push_toPart (BordismB.verticalFrame S'.toExtendedSurface.surface) _ _).symm
  let P := S.toExtendedSurface.surface
  let P' := S'.toExtendedSurface.surface
  have hf : (_root_.Manifold.Orientation.ofOther P.toOther.cylinderOrientation).Preserves
      (_root_.Manifold.Orientation.ofOther P'.toOther.cylinderOrientation) (Prod.map g id) := by
    rw [BordismB.ofOther_cylinderOrientation, BordismB.ofOther_cylinderOrientation]
    exact hg.prodMap (_root_.Manifold.Orientation.Preserves.id _)
      (hgd.mdifferentiable one_ne_zero) mdifferentiable_id
  have hfd : ContMDiff (collarModel 2) (collarModel 2) 1
      (Prod.map g (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) := hgd.prodMap contMDiff_id
  refine Eq.trans ?_ (push_pushMap_prodMap hg hgd (BordismB.preserves_swap_cylinder P)
    ((contMDiff_snd.prodMk contMDiff_fst).of_le le_rfl) (BordismB.preserves_swap_cylinder P')
    ((contMDiff_snd.prodMk contMDiff_fst).of_le le_rfl) hf hfd Bordism.finrank_collar_eq
    (fun _ => rfl) (_root_.Manifold.unitFrame z.1) z.2)
  refine (push_push hF ((unitCylinder S'.toExtendedSurface).bordism.orientationB.restrictOpens_preserves
    _) ((_root_.Manifold.Orientation.restrictOpens_preserves _ _).comp hF
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
      (hFd.mdifferentiable one_ne_zero)) hFd contMDiff_subtype_val _).trans (Eq.trans ?_
    ((push_push ((unitCylinder S.toExtendedSurface).bordism.orientationB.restrictOpens_preserves _) hf
    (hf.comp ((unitCylinder S.toExtendedSurface).bordism.orientationB.restrictOpens_preserves _)
      (hfd.mdifferentiable one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero))
    contMDiff_subtype_val hfd (verticalFreeFrame S.toExtendedSurface z)).symm.trans
      (congrArg (push hf hfd) (push_toPart (BordismB.verticalFrame P)
        (fun _ => LinkedBordism.mem_linkFree_unitCylinder S.toExtendedSurface _) z))))
  let h : (unitCylinder S.toExtendedSurface).bordism.carrier →
    (unitCylinder S'.toExtendedSurface).bordism.carrier := Prod.map g id
  have he : (Subtype.val ∘ F : _ → (unitCylinder S'.toExtendedSurface).bordism.carrier) =
      h ∘ Subtype.val := funext e
  refine Subtype.ext (Prod.ext (e _) (funext fun k => ?_))
  show tangentMap (collarModel 2) (collarModel 2)
      (Subtype.val ∘ F : _ → (unitCylinder S'.toExtendedSurface).bordism.carrier) _ =
    tangentMap (collarModel 2) (collarModel 2) (h ∘ Subtype.val) _
  exact he ▸ rfl

/-- A product structure on the cylinder of a surface pulls back to one. -/
theorem IsProductCylinder.comap_of_eq
    {g : S.toExtendedSurface.surface.carrier → S'.toExtendedSurface.surface.carrier}
    (hg : S.toExtendedSurface.surface.orientation.Preserves
      S'.toExtendedSurface.surface.orientation g)
    (hgd : ContMDiff (𝓡 2) (𝓡 2) 1 g)
    (hσ : S'.spin.transport.comap (push hg hgd) = S.spin.transport)
    {F : (unitCylinder S.toExtendedSurface).linkFree → (unitCylinder S'.toExtendedSurface).linkFree}
    (hF : (unitCylinder S.toExtendedSurface).freeOrientation.Preserves
      (unitCylinder S'.toExtendedSurface).freeOrientation F)
    (hFd : ContMDiff (collarModel 2) (collarModel 2) 1 F)
    (e : ∀ x, (F x).1 = Prod.map g id x.1)
    {q : _root_.Manifold.RigidSpinStructure (unitCylinder S'.toExtendedSurface).freeOrientation}
    (hq : IsProductCylinder q) :
    IsProductCylinder (_root_.Manifold.RigidSpinStructure.comap hF hFd q) := by
  show (q.transport.comap (push hF hFd)).comap (verticalFreeFrame S.toExtendedSurface) = _
  rw [← PathTransport.comap_comp,
    show (push hF hFd).comp (verticalFreeFrame S.toExtendedSurface) =
      (verticalFreeFrame S'.toExtendedSurface).comp ((ContinuousMap.id _).prodMap (push hg hgd))
    from ContinuousMap.ext fun z => push_verticalFreeFrame hg hgd hF hFd e z,
    PathTransport.comap_comp, hq, ← hσ, ← PathTransport.comap_comp, ← PathTransport.comap_comp]
  rfl

/-- **The disjoint union of two identities is the identity of the disjoint union.** -/
theorem idCylinder_sum (S T : BordismB.ExtendedSpinSurface) :
    ((idCylinder S).sum (idCylinder T)).IsEquivalent (idCylinder (S.disjointUnion T)) := by
  let A := S.toExtendedSurface.surface.carrier
  let B := T.toExtendedSurface.surface.carrier
  have hloc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (Manifold.sumProdMap (id : A × Icc (0 : ℝ) 1 → _) (id : B × Icc (0 : ℝ) 1 → _)) :=
    Manifold.isLocalDiffeomorph_sumProdMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
  have hbij : Bijective (Manifold.sumProdMap (id : A × Icc (0 : ℝ) 1 → _)
      (id : B × Icc (0 : ℝ) 1 → _)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a | a, t⟩ ⟨b | b, u⟩ h <;>
        simp_all [Manifold.sumProdMap]
    · rintro (⟨a, t⟩ | ⟨a, t⟩)
      exacts [⟨(Sum.inl a, t), rfl⟩, ⟨(Sum.inr a, t), rfl⟩]
  let Φ : ((idCylinder S).sum (idCylinder T)).bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (idCylinder (S.disjointUnion T)).bordism.carrier := (hloc.diffeomorphOfBijective hbij).symm
  have hinl : ∀ x : A × Icc (0 : ℝ) 1, Φ (Sum.inl x) = (Sum.inl x.1, x.2) := fun x =>
    (hloc.diffeomorphOfBijective hbij).symm_apply_eq.2 rfl
  have hinr : ∀ x : B × Icc (0 : ℝ) 1, Φ (Sum.inr x) = (Sum.inr x.1, x.2) := fun x =>
    (hloc.diffeomorphOfBijective hbij).symm_apply_eq.2 rfl
  let K := idCylinder (S.disjointUnion T)
  have hΦ : ((idCylinder S).sum (idCylinder T)).bordism.orientationB.Preserves
      K.bordism.orientationB Φ := by
    refine (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2 ?_
    show IsOrientationPreserving ((unitCylinder S.toExtendedSurface).bordism.sum
      (unitCylinder T.toExtendedSurface).bordism).orientation
      ((S.toExtendedSurface.surface.orientation.sum T.toExtendedSurface.surface.orientation
        ).toOther.prod _) _
    rw [BordismB.ClosedOrientedManifold.toOther_sum_orientation]
    exact (isOrientationPreserving_sumProdMap (isOrientationPreserving_id _)
      (isOrientationPreserving_id _) (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph :
        IsOrientationPreserving _ _ (hloc.diffeomorphOfBijective hbij)).symm_diffeomorph
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hKU : ∀ x ∈ ((idCylinder S).sum (idCylinder T)).linkFree, Φ x ∈ K.linkFree := fun x _ =>
    LinkedBordism.mem_linkFree_unitCylinder (S.disjointUnion T).toExtendedSurface _
  have hP := _root_.Manifold.Orientation.Preserves.opensMap hc hKU fun x _ => hΦ x
  have hC := _root_.Manifold.contMDiff_opensMap hc hKU
  let M := idCylinder S
  let N := idCylinder T
  refine isEquivalent_sum M N K (show (0 : ℤ) + 0 = 0 from rfl) Φ hΦ
    (fun x => Eventually.of_forall ?_) (fun x => Eventually.of_forall ?_) ?_ K.spin
    (_root_.Manifold.RigidSpinStructure.isPullback_id _ _)
    (f₁ := _root_.Manifold.opensMap Φ hKU ∘ M.sumInlFree N.toLinkedBordism) (fun _ => rfl) ?_
    (f₂ := _root_.Manifold.opensMap Φ hKU ∘ M.sumInrFree N.toLinkedBordism) (fun _ => rfl) ?_
  · rintro ⟨a | a, t⟩
    · exact hinl _
    · exact hinr _
  · rintro ⟨a | a, t⟩
    · exact hinl _
    · exact hinr _
  · refine (LinkedBordism.image_support_sum M.toLinkedBordism N.toLinkedBordism
      fun x _ => Φ.mdifferentiable (by simp) x).trans ?_
    rw [show M.link.support = ∅ from LinkedBordism.support_cylinder _ _,
      show N.link.support = ∅ from LinkedBordism.support_cylinder _ _, image_empty, image_empty,
      empty_union]
    exact (LinkedBordism.support_cylinder _ _).symm
  · have hP₁ := hP.comp (M.preserves_sumInlFree N.toLinkedBordism)
      (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_sumInlFree N.toLinkedBordism).mdifferentiable one_ne_zero)
    have hC₁ := hC.comp (M.contMDiff_sumInlFree N.toLinkedBordism)
    have h := (isProductCylinder_idCylinder (S.disjointUnion T)).comap_of_eq
      (_root_.Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        T.toExtendedSurface.surface.orientation) ContMDiff.inl
      (BordismB.ExtendedSpinSurface.comap_inl_disjointUnion S T) hP₁ hC₁ (fun x => hinl x.1)
    exact (h.isPullback_id (isProductCylinder_idCylinder S)).comp
      (_root_.Manifold.Orientation.Preserves.id _) hP₁ hP₁ contMDiff_id hC₁
      (_root_.Manifold.RigidSpinStructure.isPullback_comap hP₁ hC₁ K.spin) fun p _ => mem_univ _
  · have hP₁ := hP.comp (M.preserves_sumInrFree N.toLinkedBordism)
      (hC.mdifferentiable one_ne_zero)
      ((M.contMDiff_sumInrFree N.toLinkedBordism).mdifferentiable one_ne_zero)
    have hC₁ := hC.comp (M.contMDiff_sumInrFree N.toLinkedBordism)
    have h := (isProductCylinder_idCylinder (S.disjointUnion T)).comap_of_eq
      (_root_.Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        T.toExtendedSurface.surface.orientation) ContMDiff.inr
      (BordismB.ExtendedSpinSurface.comap_inr_disjointUnion S T) hP₁ hC₁ (fun x => hinr x.1)
    exact (h.isPullback_id (isProductCylinder_idCylinder T)).comp
      (_root_.Manifold.Orientation.Preserves.id _) hP₁ hP₁ contMDiff_id hC₁
      (_root_.Manifold.RigidSpinStructure.isPullback_comap hP₁ hC₁ K.spin) fun p _ => mem_univ _

end Canon.SpinLinkedBordism

end
