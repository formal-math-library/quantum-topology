/-
Left Kan extensions from disks and their values.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.SmallDisks.Contractible
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Main
import Canon.Bridge.Proofs.StratifiedFactorization.MemberSplit
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal

/-!
# Left Kan extensions from disks

A functor on a part of a symmetric monoidal `∞`-category, such as the disks among the `B`-manifolds,
extends to a symmetric monoidal left Kan extension when the shapes below every object split.  The
values of a left Kan extension from disks are the colimits over disks of every equivalent algebra.

Disjoint unions of disks are disks, so `Disk(B)` is a symmetric monoidal part of `Mfld(B)`; the
disks over a family split over its members into small weakly contractible shapes.  So an algebra
on disks extends to a symmetric monoidal left Kan extension, provided that every map to one index
has, at every family, a coCartesian lift with a cofinal cylinder of disks.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `InfinityCat.DiskKanExtension.exists_symMon_leftKanExtension_part`
* `BManifold.exists_isDiskColimit_of_equivalent`
* `BManifold.exists_leftKanExtension_of_goodShapes`
* `BManifold.exists_symmetricMonoidal_leftKanExtension_of_cylinders`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat
open InfinityCat.Rectification (idPart IsSmallContractibleShape)
open InfinityCat.DiskKanExtension (HasCofinalCylinder)

noncomputable section

namespace InfinityCat

/-- A shape isomorphic to a small weakly contractible one is one. -/
theorem Rectification.IsSmallContractibleShape.of_iso {K L : SSet.{1}} (e : K ≅ L)
    (h : IsSmallContractibleShape.{0} K) : IsSmallContractibleShape.{0} L := by
  obtain ⟨⟨K', i, hs, hi⟩, hc⟩ := h
  refine ⟨⟨K', i ≫ e.hom, hs, ?_⟩, ?_⟩
  · exact MorphismProperty.comp_mem SSet.rightAnodyne i e.hom hi
      (SSet.rightAnodyne.of_isIso e.hom)
  · rw [show toPt_o L = e.inv ≫ toPt_o K from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso e.inv)).comp hc

/-- The extension theorem for disks, stated for the part itself. -/
theorem DiskKanExtension.exists_symMon_leftKanExtension_part {X V : SSet.{1}}
    {π : X ⟶ NFin.{1}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]
    {D : X.Subcomplex} (hD : X.fullSubcomplex_o P = D) (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{1} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{1} → Prop} (hQ : (Rectification.symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{1}}, Q K → ∀ a : K ⟶ (Rectification.symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{1} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {g₀ : (D : SSet.{1}) ⟶ V} (hg₀ : g₀ ≫ q = D.ι ≫ π)
    (hA : ∀ e : (D : SSet.{1}) _⦋1⦌, IsCoCartesianEdge π e.1 → IsCoCartesianEdge q (g₀.app _ e)) :
    ∃ F : X ⟶ V, IsSymMonFunctor π q F ∧ (∀ x₀, IsLeftKanExtendedAt q π D F x₀) ∧
      AreNaturallyEquivalentOver q (D.ι ≫ F) g₀ := by
  subst hD
  exact DiskKanExtension.exists_symMon_leftKanExtension hπ hP hQ hQc hsplit hcyl hg₀ hA

end InfinityCat

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]

/-- The functor of a left Kan extension has the colimit cocones of every algebra equivalent to its
restriction to disks, with the same values. -/
theorem exists_isDiskColimit_of_equivalent {F : mfldTensor B P ⟶ V}
    {A : (Disk B P : SSet.{1}) ⟶ V} (hF : IsLeftKanExtendedFromDisks B q F)
    (hA : AreNaturallyEquivalentOver q ((Disk B P).ι ≫ F) A)
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = F.app _ M.1 ∧ IsDiskColimit M q A x := by
  have hFq := hF.comp_proj
  obtain ⟨h, x, hh, hx, hcol⟩ := hF.2 M
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := hA.exists_invertibleTransformation
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  let c : (diskSlice M : SSet.{1}) ⟶ (Disk B P : SSet.{1}) := (Disk B P).fromPreimage _
  have hc : c ≫ (Disk B P).ι = (diskSlice M).ι ≫ altSliceOver.forget _ ≫
      (underlying (mfldTensor.proj B P)).ι := rfl
  have hcq : c ≫ ((Disk B P).ι ≫ F) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hFq, ← Category.assoc, hc, Category.assoc, Category.assoc, fibre_ι_comp,
      SSet.comp_const, SSet.comp_const]
  let L₀ : (diskSlice M : SSet.{1}) ⊗ Δ[1] ⟶ V := c ▷ Δ[1] ≫ H
  have hL₀ : L₀ ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hHq, whiskerRight_fst_assoc, hcq, SSet.comp_const]
  let L : (diskSlice M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}) :=
    Subcomplex.lift L₀ (range_le_fibre q _ _ hL₀)
  have hL : L ≫ (underlying q).ι = c ▷ Δ[1] ≫ H := Subcomplex.lift_ι _ _
  have e₀ : ι₀ ≫ L = ι₀ ≫ h := by
    refine (cancel_mono (underlying q).ι).1 ?_
    rw [Category.assoc, Category.assoc, hL, hh, ι₀_comp_assoc, h₀, ι₀_comp_assoc,
      reassoc_of% altSliceOver.ι₀_cocone, ← Category.assoc, hc]
    simp only [Category.assoc]
  have hLi : IsInvertibleTransformation L := fun k => by
    have hq' : q.app _ (Edge.mk' (yonedaEquiv (lift (SSet.const (c.app _ k)) (𝟙 Δ[1]) ≫ H))).edge =
        NFin.σ 0 (NFin.pt 1) := by
      refine (app_component_eq hHq _).trans (congrArg (NFin.σ 0) ?_)
      refine (NatTrans.comp_app_apply c (((Disk B P).ι ≫ F) ≫ q) _ k).symm.trans ?_
      rw [hcq]
      exact SSet.const_app_vertex _ _
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := q) (f := Edge.mk' _)
      (isInvertibleEdge_of_edge_eq rfl (hH (c.app _ k))) hq'
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext ?_) hei
    refine he.trans ?_
    refine (congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ L) (underlying q).ι)
    rw [Category.assoc, hL, lift_whiskerRight_assoc, SSet.const_comp]
  obtain ⟨h', hh', hcol'⟩ := hcol.exists_of_areNaturallyEquivalent_of_apex
    (p' := ι₁ ≫ L) ⟨L, e₀, rfl, hLi⟩
  refine ⟨x, hx, h', ?_, hcol'⟩
  rw [reassoc_of% hh', hL, ι₁_comp_assoc, h₁]
  rfl

variable (B P) (q)

/-- An algebra on disks extends to a symmetric monoidal left Kan extension with the disk colimits
as values, when the disks over every `B`-manifold are of a class of shapes that is good for `V` and
every map to one index has lifts with cofinal cylinders of disks. -/
theorem exists_leftKanExtension_of_goodShapes
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [IsManifoldProperty P] [Quasicategory snglrNerve]
    (hcyl : ∀ (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (mfldTensor.proj B P).app _ x → NFin.δ 0 f = NFin.pt 1 →
        ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧
          (mfldTensor.proj B P).app _ e = f ∧ IsCoCartesianEdge (mfldTensor.proj B P) e ∧
          HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e)
    {Q : SSet.{1} → Prop} (hQ : (Rectification.symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{1}}, Q K → ∀ a : K ⟶ (Rectification.symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hQiso : ∀ {K L : SSet.{1}} (_ : K ≅ L), Q K → Q L)
    (hslice : ∀ M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌,
      Q (memberDiskSlice M : SSet.{1}))
    (A : (AlgDisk B q P).obj _⦋0⦌) :
    (∀ M, ∃ x, IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
      ∃ F : mfldTensor B P ⟶ V,
        IsSymMonFunctor (mfldTensor.proj B P) q F ∧
        IsLeftKanExtendedFromDisks B q F ∧
        (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
          x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        RestrictsTo q F A := by
  have : InnerFibration (forgetOn B P) := (forgetOn_isRightFibration B P).innerFibration
  have hi := isSymMonFunctor_diskι B P
  have hAs : IsSymMonFunctor (Disk.proj B P) q (AlgDisk.toHom q A) :=
    (vertex_mem_fullSubcomplex_iff _).1 A.2.2
  have hsplit : ∀ y : (mfldTensor B P) _⦋0⦌, (mfldTensor.proj B P).app _ y = NFin.pt 1 →
      Q (idPart (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) y : SSet.{1}) :=
    fun y hy => by
    let M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ :=
      ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
    refine hQiso (fibreSlicePartIso (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) M hy) ?_
    rw [fullSubcomplex_mem_diskFamilies]
    exact hslice M
  obtain ⟨F, hF, hKan, heq⟩ :=
    DiskKanExtension.exists_symMon_leftKanExtension_part (π := mfldTensor.proj B P)
      (fullSubcomplex_mem_diskFamilies B P) (isCoCartesianFibration_mfldTensor B P)
      (exists_coCartesian_lift_diskFamilies B P) hQ hQc
      (fun x _ => splitsInto_diskFamilies _ hsplit x) hcyl (g₀ := AlgDisk.toHom q A) hAs.1
      fun e he => hAs.2 e
        (isCoCartesianEdge_fullSubcomplex_ι_comp (mfldTensor.proj B P) (diskFamilies B P) e he)
  have hLKE : IsLeftKanExtendedFromDisks B q F := ⟨hF.1, fun M => by
    obtain ⟨h, x, hh, hx, hcol⟩ := hKan M
    exact ⟨h, x, hh.trans (Category.assoc _ _ _), hx, hcol⟩⟩
  have hval := exists_isDiskColimit_of_equivalent hLKE heq
  refine ⟨fun M => (hval M).imp fun _ h => h.2, F, hF, hLKE, hval,
    ⟨homVertexEquiv _ V F, homVertexEquiv_mem_funTensor hF⟩, ?_⟩
  have hιF : IsSymMonFunctor (Disk.proj B P) q ((Disk B P).ι ≫ F) :=
    ⟨by rw [Category.assoc, hF.1]; rfl, fun e he => hF.2 _ (hi.2 e he)⟩
  have hv : (homVertexEquiv (Disk B P : SSet.{1}) V).symm
      (((MonoidalClosed.pre (Disk B P).ι).app V).app _ (homVertexEquiv _ V F)) =
        (Disk B P).ι ≫ F :=
    (homVertexEquiv_symm_pre_app _ _).trans (by rw [Equiv.symm_apply_apply])
  refine ⟨⟨homVertexEquiv _ V ((Disk B P).ι ≫ F), homVertexEquiv_mem_funTensor hιF⟩,
    Equiv.symm_apply_apply _ _, ((Equiv.symm_apply_eq _).1 hv).symm, ?_⟩
  exact exists_invertible_edge_funTensor (by
    rw [Equiv.symm_apply_apply]
    exact heq)

/-- **Stratified factorization homology is a symmetric monoidal left Kan extension**, when the
spaces of embeddings of families are Kan complexes, singular manifolds form an `∞`-category and
every map to one index has lifts with cofinal cylinders of disks. -/
theorem exists_symmetricMonoidal_leftKanExtension_of_cylinders
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [IsManifoldProperty P] [Quasicategory snglrNerve]
    (hcyl : ∀ (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (mfldTensor.proj B P).app _ x → NFin.δ 0 f = NFin.pt 1 →
        ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧
          (mfldTensor.proj B P).app _ e = f ∧ IsCoCartesianEdge (mfldTensor.proj B P) e ∧
          HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e)
    (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B P) ∧
      IsSymmetricMonoidal (Disk.inclusion B P).left.hom ∧
      IsSymMonFunctor (Disk.inclusion B P).left.hom (mfldTensor.proj B P)
        (Disk.inclusion B P).hom.left ∧
      ∀ A : (AlgDisk B q P).obj _⦋0⦌,
        (∀ M, ∃ x, IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        ∃ F : mfldTensor B P ⟶ V,
          IsSymMonFunctor (mfldTensor.proj B P) q F ∧
          IsLeftKanExtendedFromDisks B q F ∧
          (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
            x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
          RestrictsTo q F A := by
  refine ⟨isSymmetricMonoidal_mfldTensor B P, isSymmetricMonoidal_diskProj B P,
    isSymMonFunctor_diskι B P, ?_⟩
  have : Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) := by
    have : Quasicategory snglrTensorNerve :=
      inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
    have : InnerFibration snglrTensorNerve.proj :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
    exact quasicategory_fibre _ _
  exact exists_leftKanExtension_of_goodShapes B P q hcyl
    (Rectification.isGoodShapes_isSmallContractibleShape hq hV.2.2.2)
    (Rectification.exists_isColimitCylinder_underlying hq hV.2.2.1.1)
    (fun e h => IsSmallContractibleShape.of_iso e h)
    (isSmallContractibleShape_memberDiskSlice (forgetOn_isRightFibration B P))

end BManifold
