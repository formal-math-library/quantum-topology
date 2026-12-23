/-
Left Kan extensions from disks as colimit cocones of sections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SliceColimit
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.HomologyTheories.Proofs.Model.DiskVertex
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Left Kan extensions and colimit cocones of sections

Let a map `b` into the simplices with slice sections lie over finite pointed sets.  At a vertex
over the pointed set `⟨1⟩` the map that it gives is a left Kan extension from the full part on the
vertices with a property exactly when the section of `b` has a colimit cocone on the slice of
those vertices, as soon as the simplices over the identity are right anodyne in that slice.  For
the finitary manifolds and the disks among them this turns the left Kan extensions from disks
into the colimit cocones of sections at the one-member families.

## Main results

* `HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone`
* `HomologyTheories.isLeftKanExtendedAt_iff_hasSectionColimit`
* `HomologyTheories.leftKanExtendedFromDisks_iff`
* `HomologyTheories.leftKanExtendedFromDisks_iff_hasSectionColimit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)
open Canon.RelativeExtension

noncomputable section

namespace HomologyTheories

section Vertex

variable {X V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {π : X ⟶ NFin.{u + 1}}

/-- A map over finite pointed sets is a left Kan extension at a vertex over `⟨1⟩` exactly when
the cocone that it makes on the slim slice of the part is a colimit cylinder. -/
theorem isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone [Quasicategory (underlying q : SSet.{u + 1})]
    [Quasicategory (underlying π : SSet.{u + 1})] (D : X.Subcomplex)
    [Quasicategory (D.preimage (underlying π).ι : SSet.{u + 1})] (F : X ⟶ V) (hF : F ≫ q = π)
    (x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌) :
    IsLeftKanExtendedAt q π D F x₀ ↔ IsColimitCylinder
      (((D.preimage (underlying π).ι).preimage (SSet.overVertex.forget x₀)).ι ▷ Δ[1] ≫
        altSliceOver.slimCocone x₀ ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ x₀) := by
  let U := underlyingMap F hF
  let D₁ := D.preimage (underlying π).ι
  let k : (D₁.preimage (altSliceOver.forget (yonedaEquiv.symm x₀)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1}) :=
    subcomplexOverCocone π D x₀ ≫ U
  have hk : k ≫ (underlying q).ι = subcomplexOverCocone π D x₀ ≫ (underlying π).ι ≫ F :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (underlyingMap_ι _ _))
  have step : IsLeftKanExtendedAt q π D F x₀ ↔ IsColimitCylinder k (U.app _ x₀) := by
    refine Iff.trans ?_ (isColimitCocone_iff_isColimitCylinder (h := k))
    refine ⟨?_, fun h => ⟨_, _, hk, rfl, h⟩⟩
    rintro ⟨h, y, hh, hy, hcol⟩
    obtain rfl : h = k := (cancel_mono (underlying q).ι).1 (hh.trans hk.symm)
    obtain rfl : y = U.app _ x₀ := Subtype.ext hy
    exact hcol
  have hk₁ : SSet.ι₁ ≫ k = SSet.const (U.app _ x₀) := by
    show SSet.ι₁ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
  have hk₂ : SSet.ι₀ ≫ k = D₁.fromPreimage (altSliceOver.forget _) ≫ D₁.ι ≫ U := by
    show SSet.ι₀ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone,
      reassoc_of% Subcomplex.fromPreimage_ι]
  have hs : altSliceOver.ofSlimOn x₀ D₁ ▷ Δ[1] ≫ k =
      (D₁.preimage (SSet.overVertex.forget x₀)).ι ▷ Δ[1] ≫ altSliceOver.slimCocone x₀ ≫ U := by
    show altSliceOver.ofSlimOn x₀ D₁ ▷ Δ[1] ≫
      ((D₁.preimage (altSliceOver.forget _)).ι ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ← comp_whiskerRight_assoc, altSliceOver.ofSlimOn, altSliceOver.mapOn_ι,
      comp_whiskerRight_assoc, reassoc_of% altSliceOver.ofSlim_cocone]
  refine step.trans
    ((altSliceOver.isColimitCylinder_preimage_iff x₀ D₁ hk₁ (D₁.ι ≫ U) hk₂).symm.trans ?_)
  rw [hs]

/-- A map into the simplices with slice sections is, at a vertex over `⟨1⟩`, a left Kan extension
from the vertices with a property exactly when its section has a colimit cocone there, as soon as
the simplices over the identity are right anodyne in the slice of those vertices. -/
theorem isLeftKanExtendedAt_iff_hasSectionColimit [hq : IsSymmetricMonoidal q] [Quasicategory X]
    {P : X _⦋0⦌ → Prop} (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌)
    (hP : SSet.rightAnodyne
      (fibre (slicePart π x₀.1 P) (SSet.overVertex.idVertex (π.app _ x₀.1))).ι) :
    IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (b ≫ elementsToTotal q) x₀ ↔
      HasSectionColimit P b hb x₀.1 := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have : InnerFibration π := innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) π
  have : Quasicategory (underlying π : SSet.{u + 1}) := quasicategory_fibre π _
  let D := (X.fullSubcomplex_o P).preimage (underlying π).ι
  have : Quasicategory (D : SSet.{u + 1}) := by
    simp only [D]
    rw [SSet.preimage_fullSubcomplex]
    exact SSet.quasicategory_fullSubcomplex _
  let x := x₀.1
  let a : FinPtd.{u + 1} := FinPtd.ofSegal.{u + 1}.obj (vertexObj (π ≫ toSegalNerve) x)
  have : Quasicategory ((straighten q).obj a) := quasicategory_straightenObj hc _
  have : Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj
      (vertexObj (π ≫ toSegalNerve) x)) := quasicategory_straightenObj hc _
  have hx : π.app _ x = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 x₀.2
  have hq' : (b ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  let U := underlyingMap (b ≫ elementsToTotal q) hq'
  -- evaluation into the underlying infinity-category
  have hev : ∀ v : NFin.{u + 1} _⦋0⦌, nerveEquiv.symm a = v →
      ∃ e : (straighten q).obj a ⟶ (fibre q v : SSet.{u + 1}),
        e ≫ (fibre q v).ι = evalId q a ∧ (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e := by
    rintro _ rfl
    exact ⟨evalFibre q a, evalFibre_ι q a, rlp_evalFibre hc a⟩
  obtain ⟨e, heι, her⟩ := hev (NFin.pt 1)
    (Eq.trans (b := π.app _ x) (ComposableArrows.ext₀ rfl) hx)
  let S := sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _)
  let z := vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hb) x (𝟙 _)
  have hS : SSet.ι₁ ≫ S = SSet.const z := ι₁_comp_sliceCocone _ x (𝟙 _)
  let k₀ : (idPart π P x : SSet.{u + 1}) ⊗ Δ[1] ⟶ (straighten q).obj a :=
    (idPart π P x).ι ▷ Δ[1] ≫ S
  have hk₀ : SSet.ι₁ ≫ k₀ = SSet.const z := by rw [ι₁_comp_assoc, hS, SSet.comp_const]
  have hz : e.app _ z = U.app _ x₀ := Subtype.ext
    ((congrArg (fun k : (straighten q).obj a ⟶ V => k.app _ z) heι).trans
      (vertexValue_evalFibre b hb x))
  -- the identity part is the slice in the underlying infinity-category
  let W := D.preimage (SSet.overVertex.forget x₀)
  let i : (W : SSet.{u + 1}) ⟶ (idPart π P x : SSet.{u + 1}) :=
    (fibreSlicePartIso π P x₀ hx).hom
  have hi : (i ≫ (idPart π P x).ι) ≫ (slice P x).ι =
      W.ι ≫ SSet.overVertex.mapTo (underlying π).ι x₀ := rfl
  have hcoc : i ▷ Δ[1] ≫ k₀ ≫ e = W.ι ▷ Δ[1] ≫ altSliceOver.slimCocone x₀ ≫ U := by
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [U, Category.assoc, underlyingMap_ι, heι]
    refine (congrArg (i ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
      (sliceCocone_evalFibre b hb x))).trans ?_
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    refine (congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ b ≫ elementsToTotal q)
      hi).trans ((comp_whiskerRight_assoc _ _ _ _).trans ?_)
    refine congrArg (W.ι ▷ Δ[1] ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b ≫ elementsToTotal q)
      (altSliceOver.mapTo_slimCocone (underlying π).ι x₀)).trans (Category.assoc _ _ _))
  refine (isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone _ _ hq' x₀).trans ?_
  rw [← hcoc, ← hz]
  have : IsIso i := Iso.isIso_hom (fibreSlicePartIso π P x₀ hx)
  refine (isColimitCylinder_precomp_isIso_iff i).trans ?_
  refine (isColimitCylinder_comp_iff_of_rlp her (Homotopy.ofCylinder k₀ rfl hk₀)).trans ?_
  exact IsColimitCylinder.precomp_iff_rightAnodyne hS _ hP

end Vertex

section Manifolds

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- A functor on finitary manifolds is a left Kan extension from disks exactly when it lies over
finite pointed sets and is one at every manifold. -/
theorem leftKanExtendedFromDisks_iff {F : MfldOp.{u} n ⟶ V} :
    LeftKanExtendedFromDisks n q F ↔ F ≫ q = MfldOp.proj n ∧ ∀ M : Mfld.{u} n,
      IsLeftKanExtendedAt q (MfldOp.proj n) (DiskOp n) F
        (IsFactorizationHomology.mfldVertex n M) :=
  Iff.rfl

/-- A map into the simplices with slice sections gives a left Kan extension from disks exactly
when its section has a colimit cocone at every manifold. -/
theorem leftKanExtendedFromDisks_iff_hasSectionColimit (b : MfldOp.{u} n ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n) :
    LeftKanExtendedFromDisks n q (b ≫ elementsToTotal q) ↔
      ∀ M : Mfld.{u} n, HasSectionColimit (IsDiskVertex n) b hb (MfldOp.pt M) := by
  have hbase : (b ≫ elementsToTotal q) ≫ q = MfldOp.proj n :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  rw [leftKanExtendedFromDisks_iff, and_iff_right hbase, ← fullSubcomplex_isDiskVertex]
  exact forall_congr' fun M => isLeftKanExtendedAt_iff_hasSectionColimit b hb
    (IsFactorizationHomology.mfldVertex n M) (rightAnodyne_fibre_diskSlice n _)

end Manifolds

end HomologyTheories
