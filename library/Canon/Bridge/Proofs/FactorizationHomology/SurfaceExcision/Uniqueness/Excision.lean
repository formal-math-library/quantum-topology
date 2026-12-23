/-
Functors with the three properties of excision agree on the finitary surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Coefficients
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Main
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Disks

/-!
# Uniqueness by the properties of excision

Once a disk algebra has a symmetric monoidal extension with colimit cocones at the families of
surfaces which are no families of disks, a symmetric monoidal functor with the three properties
of excision is equivalent to factorization homology on the finitary surfaces: it receives a
transformation from it that is invertible on the disks.

## Main results

* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_finitary_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- With a symmetric monoidal extension of the algebra with colimit cocones, a symmetric monoidal
functor with the three properties is equivalent to factorization homology on the finitary
surfaces. -/
theorem areNaturallyEquivalentOver_finitary_of_extension [hq : IsSymmetricMonoidal q]
    {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V}
    {l : ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s) : SSet.{u + 1}) ⟶
      elements q}
    (hl : l ≫ elementsBase q =
      ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).ι ≫ (Mfld2Op.{u} s).2)
    (Φ : PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ => True)
    (hΦ : ∀ (c : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over ((Mfld2Op.{u} s).2 ≫ toSegalNerve) c :
        SSet.{u + 1}).obj m)
      (h : under y ∈
        ((Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)).obj m),
        Φ.val c y trivial = (liftPartialSection (Mfld2Op.{u} s).2 l hl).val c y h)
    (hΦc : ∀ x : (Mfld2Op.{u} s).1 _⦋0⦌, ¬ Mfld2Op.IsDisksVertex s x →
      ∀ (c : SegalGamma) (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := Mfld2Op.IsDisksVertex s) Φ x h)
          (vertexValue _ Φ x h))
    {g : (Mfld2Op.{u} s).1 ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    (hgT : IsSymMonFunctor (Mfld2Op.{u} s).2 q (g ≫ elementsToTotal q))
    (hgA : AreNaturallyEquivalentOver q
      ((Disk2Op.{u} s false).ι ≫ g ≫ elementsToTotal q) A)
    {F : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F)
    {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hGp : HasExcisionProperties s q A G) :
    AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
      ((Mfld2Op.finitary.{u} s).ι ≫ F) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  let W := (Mfld2Op.{u} s).1.fullSubcomplex_o (Mfld2Op.IsDisksVertex s)
  have hgl : AreNaturallyEquivalentOver q (W.ι ≫ g ≫ elementsToTotal q)
      (l ≫ elementsToTotal q) := by
    rw [← Category.assoc]
    refine areNaturallyEquivalentOver_of_lifts hq ?_
    have e : W.ι ≫ mapOfSection Φ = l ≫ elementsToRelativeNerve q := by
      rw [mapOfSection, ← Category.assoc, PartialSection.ι_toMap Φ (liftToRelative l)
        (fun σ ↦ base_liftToRelative (Mfld2Op.{u} s).2 hl σ) hΦ]
      simp [liftToRelative]
    have h := hg.precomp_of_quasicategory W.ι
    rwa [e, ← Category.assoc] at h
  have hlA : AreNaturallyEquivalentOver q (l ≫ elementsToTotal q)
      (Mfld2Op.disksVertexMap s A) :=
    (AreNaturallyEquivalentOver.symm_of_nerve hgl).trans_of_nerve
      (Mfld2Op.areNaturallyEquivalentOver_disksVertex hgA)
  obtain ⟨h, h₀, h₁, hb, hdisk⟩ := exists_transformation_of_coefficients hl hlA Φ hΦ hΦc hg hgT
    (fun b hb M => (isLeftKanExtendedAt_iff_hasSectionColimit b hb M).1) hF hG.1 hGp.1.1
  refine areNaturallyEquivalentOver_finitary_of_disks hF.1 hF.2.1 hG
    (fun U hU => (hGp.1.2 U hU).2) (fun M f hf Y _ g hg => (hGp.2.2 M f hf Y g hg).2)
    (fun M f hf k x hk hx => ?_) h₀ h₁ hb hdisk
  exact isColimitCocone_containsEnds hF.1.1 M
    (hasDiscDescent_of_isLeftKanExtendedFromDisk2 hF.1.1 hF.2.1 M) f hf.1 hk hx

end FactorizationHomology.Bridge
