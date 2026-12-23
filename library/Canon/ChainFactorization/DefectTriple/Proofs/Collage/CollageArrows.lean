/-
Universal arrows to the restriction from marked disks to the split unions of tagged pieces.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.MemberSplit
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PartExtension
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TagAdjunction
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.UntaggingPlain
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Universal arrows to restriction to split unions

Restriction of symmetric monoidal functors on disks with a marked subspace to the split unions
of tagged pieces has a universal arrow at every functor: extend it by colimits to all tagged
unions and restrict the extension to the untagged ones.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_splitPart`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- **Universal arrows to the split unions.**  A symmetric monoidal functor on the split unions
of tagged pieces has a universal arrow to restriction from disks with a marked subspace, at the
untagged values of a functor extended from it by colimits; it is invertible at the families of
plain unions. -/
theorem exists_isUniversalArrow_splitPart (hq : InfinityCat.IsSymmetricMonoidal q)
    {Q : SSet.{1} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{1}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hQs : ∀ y : (taggedNerve d n) _⦋0⦌, (taggedProj d n).app _ y = NFin.pt 1 →
      Q (idPart (taggedProj d n) IsSplitFamily y : SSet.{1}))
    (hcyl : ∀ (x : (taggedNerve d n) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (taggedProj d n).app _ x → NFin.δ 0 f = NFin.pt 1 →
        ∃ e : (taggedNerve d n) _⦋1⦌, (taggedNerve d n).δ 1 e = x ∧
          (taggedProj d n).app _ e = f ∧ IsCoCartesianEdge (taggedProj d n) e ∧
          HasCofinalCylinder (taggedProj d n) IsSplitFamily e)
    {R : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι ≫ taggedProj d n) q :
        SSet.{1})}
    (hR : R ≫ (FunTensor _ q).ι = (FunTensor (markedDiskOp.proj d n) q).ι ≫
      (MonoidalClosed.pre
        (((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι ≫ forgetTags d n)).app V)
    (a : (FunTensor (((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι ≫ taggedProj d n) q :
      SSet.{1}) _⦋0⦌) :
    ∃ (x : (FunTensor (taggedProj d n) q : SSet.{1}) _⦋0⦌)
      (y : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) _⦋0⦌) (e : Edge a (R.app _ y)),
      IsExtendedFrom (taggedProj d n) IsSplitFamily q ((homVertexEquiv _ V).symm x.1) ∧
      (homVertexEquiv _ V).symm y.1 = withoutTags d n ≫ (homVertexEquiv _ V).symm x.1 ∧
      (∀ (res : (FunTensor (taggedProj d n) q : SSet.{1}) ⟶
          (FunTensor (((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι ≫ taggedProj d n) q :
            SSet.{1}))
          (r : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
            (FunTensor (taggedProj d n) q : SSet.{1})),
        res ≫ (FunTensor _ q).ι = (FunTensor (taggedProj d n) q).ι ≫
            (MonoidalClosed.pre ((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι).app V →
        r ≫ (FunTensor _ q).ι = (FunTensor (markedDiskOp.proj d n) q).ι ≫
            (MonoidalClosed.pre (forgetTags d n)).app V →
          ∃ (i : Edge a (res.app _ x)) (e₂ : Edge x (r.app _ y))
            (e' : Edge a (res.app _ (r.app _ y))), IsInvertibleEdge i ∧
            (∀ X : TaggedFam d n, (valueEdge e₂ (OperadicNerve.vertex X)).edge =
              ((homVertexEquiv _ V).symm x.1).app _ (OperadicNerve.edge (familyToUntagged X))) ∧
            e'.edge = e.edge ∧ Nonempty (Edge.CompStruct i (e₂.map res) e')) ∧
      (∀ v : ((taggedNerve d n).fullSubcomplex_o IsSplitFamily : SSet.{1}) _⦋0⦌,
        (∀ j c, ((OperadicNerve.family v.1).2 j).toMarked.marked c = false) →
          V.IsInvertibleEdge (valueEdge e v).edge) ∧
      IsUniversalArrow R e := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  obtain ⟨_, _, G, res, hres, -, hG⟩ := exists_adjunction_part hq
    (isSymmetricMonoidal_taggedProj d n).isCoCartesianFibration
    exists_isCoCartesianEdge_isSplitFamily hQ hQc
    (fun x _ => splitsInto_members _ TaggedCubes.continuous_comp TaggedCubes.IsSplit Q hQs x) hcyl
  let r : (FunTensor (markedDiskOp.proj d n) q : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) q : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_forgetTags d n) q)
  have hr : r ≫ (FunTensor (taggedProj d n) q).ι = (FunTensor (markedDiskOp.proj d n) q).ι ≫
      (MonoidalClosed.pre (forgetTags d n)).app V := Subcomplex.lift_ι _ _
  obtain rfl : R = r ≫ res := by
    rw [← cancel_mono (FunTensor _ q).ι, hR, Category.assoc, hres, ← Category.assoc r, hr,
      Category.assoc, MonoidalClosed.pre_map, NatTrans.comp_app]
  obtain ⟨hx, i, hi, hu⟩ := hG a
  obtain ⟨y, e₂, hy, he₂, hu₂⟩ := exists_isUniversalArrow_forgetTags hr (G.app _ a)
  obtain ⟨e, ⟨s⟩⟩ := InfinityCat.exists_compStruct i (e₂.map res)
  refine ⟨G.app _ a, y, e, hx, hy, fun res' r' hres' hr' => ?_, fun v hv => ?_,
    hu.comp_of_compStruct hu₂ s⟩
  · obtain rfl : res' = res := by rw [← cancel_mono (FunTensor _ q).ι, hres', hres]
    obtain rfl : r' = r := by rw [← cancel_mono (FunTensor _ q).ι, hr', hr]
    exact ⟨i, e₂, e, hi, he₂, rfl, ⟨s⟩⟩
  -- at a family of plain split unions the second arrow is the inclusion without tags
  let π := ((taggedNerve d n).fullSubcomplex_o IsSplitFamily).ι ≫ taggedProj d n
  let E : (FunTensor π q : SSet.{1}) ⟶ V := lift (SSet.const v) (𝟙 _) ≫ evalFun π q
  have hE : ∀ {a b : (FunTensor π q : SSet.{1}) _⦋0⦌} (l : Edge a b),
      (valueEdge l v).edge = E.app _ l.edge := fun l =>
    congrArg (fun z => (evalFun π q).app _ (z, l.edge)) (const_app_one v l.edge).symm
  have hev : res ≫ E = lift (SSet.const v.1) (𝟙 _) ≫ evalFun (taggedProj d n) q := by
    have h : uncurry (res ≫ (FunTensor π q).ι) = _ :=
      (congrArg uncurry hres).trans (InfinityCat.SectionKan.uncurry_pre _ _)
    rw [uncurry_natural_left] at h
    have h' := congrArg (lift (SSet.const v) (𝟙 _) ≫ ·) h
    simp only [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, Category.id_comp,
      const_comp] at h'
    simp only [E, evalFun, comp_lift_assoc, comp_const]
    exact h'
  have h₂ : V.IsInvertibleEdge (valueEdge (e₂.map res) v).edge := by
    rw [hE]
    change V.IsInvertibleEdge ((res ≫ E).app _ e₂.edge)
    rw [hev]
    refine (congrArg V.IsInvertibleEdge ?_).mpr
      (hx.isInvertibleEdge_app_familyToUntagged (hq := hq)
        ((vertex_mem_fullSubcomplex_iff _).1 (G.app _ a).2.2) (OperadicNerve.family v.1) hv)
    refine Eq.trans ?_ (he₂ _)
    rw [OperadicNerve.vertex_family]
    exact congrArg (fun z => (evalFun (taggedProj d n) q).app _ (z, e₂.edge))
      (const_app_one v.1 e₂.edge)
  refine (congrArg V.IsInvertibleEdge (hE e)).mpr ?_
  replace h₂ := (congrArg V.IsInvertibleEdge (hE _)).mp h₂
  refine (isInvertibleEdge_iff_edge (e.map E)).1 ((isInvertibleEdge_iff_isIso_class _).2 ?_)
  have h₁ : IsIso (Truncated.HomotopyCategory.homMk (i.map E).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 (hi.map E)
  have h₂' : IsIso (Truncated.HomotopyCategory.homMk ((e₂.map res).map E).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 ((isInvertibleEdge_iff_edge _).2 h₂)
  rw [← Truncated.HomotopyCategory.homMk_comp_homMk (s.map E).toTruncated]
  exact IsIso.comp_isIso

end FieldTheoryResults.DefectTriple

end
