/-
Left Kan extensions from the disks at a surface as colimit cocones of sections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionInvariance
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Left Kan extensions at a surface and sections

A map on the families of surfaces with values in the simplices with slice sections is a left Kan
extension from the disks at a surface exactly when its section has a colimit cocone on the disks
over that surface: these contain those over the identity of `⟨1⟩` as a right anodyne part, which
is the slice of disks in the underlying infinity-category, and evaluation at the identity is a
trivial fibration.

## Main results

* `FactorizationHomology.Bridge.isLeftKanExtendedAt_iff_hasSectionColimit`
* `FactorizationHomology.Bridge.isLeftKanExtendedFromDisk2_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace InfinityCat.altSliceOver

/-- Collapsing cylinders commute with maps of simplicial sets. -/
theorem mapTo_slimCocone {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    SSet.overVertex.mapTo f x ▷ Δ[1] ≫ slimCocone (f.app _ x) = slimCocone x ≫ f :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨σ, t⟩ => by
    show B.map _ (B.map _ (f.app _ σ.1)) = f.app _ (A.map _ (A.map _ σ.1))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    rfl

end InfinityCat.altSliceOver

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map of the surfaces into the simplices with slice sections is a left Kan extension from the
disks at a surface exactly when its section has a colimit cocone there. -/
theorem isLeftKanExtendedAt_iff_hasSectionColimit [hq : IsSymmetricMonoidal q]
    (b : (Mfld2Op.{u} s).1 ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      (Mfld2Op.{u} s).2) (M : Surface.{u} s) :
    IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) (b ≫ elementsToTotal q)
        (Mfld2Op.vertex M) ↔
      HasSectionColimit (Mfld2Op.IsDisksVertex s) b hb (Mfld2Op.pt M) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have hpi : InnerFibration (Mfld2Op.{u} s).2 := (Mfld2Op.isCoCartesianFibration.{u} s).1
  have := Mfld2Op.quasicategory.{u} s
  have : Quasicategory (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
    quasicategory_fibre (Mfld2Op.{u} s).2 _
  have : Quasicategory (Mfld2Op.disksPart.{u} s : SSet.{u + 1}) := by
    rw [Mfld2Op.disksPart, ← Mfld2Op.fullSubcomplex_isDisksVertex, SSet.preimage_fullSubcomplex]
    exact SSet.quasicategory_fullSubcomplex _
  let π := (Mfld2Op.{u} s).2
  let P := Mfld2Op.IsDisksVertex.{u} s
  let x := Mfld2Op.pt M
  let a : FinPtd.{u + 1} := FinPtd.ofSegal.{u + 1}.obj (vertexObj (π ≫ toSegalNerve) x)
  have : Quasicategory ((straighten q).obj a) := quasicategory_straightenObj hc _
  have : Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj
      (vertexObj (π ≫ toSegalNerve) x)) := quasicategory_straightenObj hc _
  have hq' : (b ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  let U := underlyingMap (b ≫ elementsToTotal q) hq'
  let x₀ := Mfld2Op.vertex M
  let D := Mfld2Op.disksPart.{u} s
  -- evaluation into the underlying infinity-category
  have hev : ∀ v : NFin.{u + 1} _⦋0⦌, nerveEquiv.symm a = v →
      ∃ e : (straighten q).obj a ⟶ (fibre q v : SSet.{u + 1}),
        e ≫ (fibre q v).ι = evalId q a ∧ (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e := by
    rintro _ rfl
    exact ⟨evalFibre q a, evalFibre_ι q a, rlp_evalFibre hc a⟩
  obtain ⟨e, heι, her⟩ := hev (NFin.pt 1)
    ((ComposableArrows.ext₀ rfl : _ = π.app _ x).trans (Mfld2Op.proj_pt M))
  let k₀ : (idPart π P x : SSet.{u + 1}) ⊗ Δ[1] ⟶ (straighten q).obj a :=
    (idPart π P x).ι ▷ Δ[1] ≫ sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _)
  let z := vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hb) x (𝟙 _)
  have hk₁ : SSet.ι₁ ≫ sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _) =
      SSet.const z := ι₁_comp_sliceCocone _ x (𝟙 _)
  have h₁ : SSet.ι₁ ≫ k₀ = SSet.const z := by
    rw [ι₁_comp_assoc, hk₁, SSet.comp_const]
  have hz : e.app _ z = U.app _ x₀ := Subtype.ext
    ((congrArg (fun k : (straighten q).obj a ⟶ V => k.app _ z) heι).trans
      (vertexValue_evalFibre b hb x))
  -- the identity part is the slice of disks
  let i : (Mfld2Op.memberSlice M : SSet.{u + 1}) ⟶ (idPart π P x : SSet.{u + 1}) :=
    eqToHom (by rw [Mfld2Op.memberSlice, Mfld2Op.disksPart, Mfld2Op.fullSubcomplex_isDisksVertex]) ≫
      (fibreSlicePartIso π P x₀ (Mfld2Op.proj_pt M)).hom
  have hi : (i ≫ (idPart π P x).ι) ≫ (Canon.RelativeExtension.slice P x).ι =
      (Mfld2Op.memberSlice M).ι ≫ SSet.overVertex.mapTo (underlying π).ι x₀ := by
    have key : ∀ {W : (overVertex x₀).Subcomplex}
        (h : W = (((Mfld2Op.{u} s).1.fullSubcomplex_o P).preimage (underlying π).ι).preimage
          (overVertex.forget x₀)),
        eqToHom (congrArg SSet.Subcomplex.toSSet h) ≫
          Subcomplex.ι _ ≫ SSet.overVertex.mapTo (underlying π).ι x₀ =
          W.ι ≫ SSet.overVertex.mapTo (underlying π).ι x₀ := by
      rintro _ rfl
      rfl
    refine Eq.trans ?_ (key (by
      rw [Mfld2Op.memberSlice, Mfld2Op.disksPart, Mfld2Op.fullSubcomplex_isDisksVertex]))
    rfl
  have hcoc : i ▷ Δ[1] ≫ k₀ ≫ e = (Mfld2Op.memberSlice M).ι ▷ Δ[1] ≫
      altSliceOver.slimCocone x₀ ≫ U := by
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [U, Category.assoc, underlyingMap_ι, heι]
    refine (congrArg (i ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
      (sliceCocone_evalFibre b hb x))).trans ?_
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    refine (congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ b ≫ elementsToTotal q)
      hi).trans ((comp_whiskerRight_assoc _ _ _ _).trans ?_)
    refine congrArg ((Mfld2Op.memberSlice M).ι ▷ Δ[1] ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b ≫ elementsToTotal q)
      (altSliceOver.mapTo_slimCocone (underlying π).ι x₀)).trans (Category.assoc _ _ _))
  let k : (D.preimage (altSliceOver.forget (yonedaEquiv.symm x₀)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1}) :=
    subcomplexOverCocone π (Disk2Op.{u} s false) x₀ ≫ U
  -- the cocone is determined
  have step : IsLeftKanExtendedAt q π (Disk2Op.{u} s false) (b ≫ elementsToTotal q) x₀ ↔
      IsColimitCylinder k (U.app _ x₀) := by
    have hk : k ≫ (underlying q).ι = subcomplexOverCocone π (Disk2Op.{u} s false) x₀ ≫
        (underlying π).ι ≫ b ≫ elementsToTotal q :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (underlyingMap_ι _ _))
    refine Iff.trans ?_ (isColimitCocone_iff_isColimitCylinder (h := k))
    refine ⟨?_, fun h => ⟨_, _, hk, rfl, h⟩⟩
    rintro ⟨h, y, hh, hy, hcol⟩
    obtain rfl : h = k := (cancel_mono (underlying q).ι).1 (hh.trans hk.symm)
    obtain rfl : y = U.app _ x₀ := Subtype.ext hy
    exact hcol
  have hk₁' : SSet.ι₁ ≫ k = SSet.const (U.app _ x₀) := by
    show SSet.ι₁ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
  have hk₀ : SSet.ι₀ ≫ k = D.fromPreimage (altSliceOver.forget _) ≫ D.ι ≫ U := by
    show SSet.ι₀ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone,
      reassoc_of% Subcomplex.fromPreimage_ι]
  have hs : altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫ k =
      (Mfld2Op.memberSlice M).ι ▷ Δ[1] ≫ altSliceOver.slimCocone x₀ ≫ U := by
    show altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫
      ((D.preimage (altSliceOver.forget _)).ι ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ← comp_whiskerRight_assoc, altSliceOver.ofSlimOn, altSliceOver.mapOn_ι,
      comp_whiskerRight_assoc, reassoc_of% altSliceOver.ofSlim_cocone]
  refine step.trans
    ((altSliceOver.isColimitCylinder_preimage_iff x₀ D hk₁' (D.ι ≫ U) hk₀).symm.trans ?_)
  rw [hs, ← hcoc, ← hz]
  have : Mono (idPart π P x).ι := inferInstance
  have : IsIso i := IsIso.comp_isIso' (inferInstanceAs (IsIso (eqToHom _)))
    (Iso.isIso_hom (fibreSlicePartIso π P x₀ (Mfld2Op.proj_pt M)))
  refine (isColimitCylinder_precomp_isIso_iff i).trans ?_
  refine (isColimitCylinder_comp_iff_of_rlp her (Homotopy.ofCylinder k₀ rfl h₁)).trans ?_
  exact IsColimitCylinder.precomp_iff_rightAnodyne hk₁ _
    (Mfld2Op.rightAnodyne_fibre_disksSlice s x)

/-- A map whose image in the relative nerve is equivalent to that of a section with colimit
cocones at the families which are no families of disks is a left Kan extension from the disks. -/
theorem isLeftKanExtendedFromDisk2_of_extension [hq : IsSymmetricMonoidal q]
    (Φ : PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ => True)
    (hΦc : ∀ x : (Mfld2Op.{u} s).1 _⦋0⦌, ¬ Mfld2Op.IsDisksVertex s x →
      ∀ (c : SegalGamma) (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := Mfld2Op.IsDisksVertex s) Φ x h)
          (vertexValue _ Φ x h))
    {g : (Mfld2Op.{u} s).1 ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ)) :
    IsLeftKanExtendedFromDisk2.{u, u} s false q (g ≫ elementsToTotal q) := by
  intro M _
  have hF : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      (Mfld2Op.{u} s).2 := by
    obtain ⟨-, K, -, h₁, hK, -⟩ := id hg
    refine Eq.trans ?_ (mapOfSection_base Φ)
    exact Eq.symm ((congrArg (· ≫ _) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hK).trans (ι₁_fst_assoc _ _))))
  refine (isLeftKanExtendedAt_iff_hasSectionColimit g hb M).2 ?_
  refine (isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver hF hb
    (mapOfSection_base Φ) hg (Mfld2Op.pt M) (𝟙 _)).2 ?_
  by_cases hM : Mfld2Op.IsDisksVertex s (Mfld2Op.pt M)
  · have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj
        (vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) (Mfld2Op.pt M))) := hF _
    exact isColimitCylinder_sliceCocone_of_prop _ hM (𝟙 _)
  have hval : ∀ {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over
        ((Mfld2Op.{u} s).2 ≫ toSegalNerve) c : SSet.{u + 1}).obj m),
      (sectionOfMap (mapOfSection Φ) (mapOfSection_base Φ)).val c y trivial =
        Φ.val c y trivial := fun y => sectionOfMap_mapOfSection_val Φ y
  refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr
    (hΦc (Mfld2Op.pt M) hM _ (𝟙 _))
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => hval _
  · exact hval _

end FactorizationHomology.Bridge
