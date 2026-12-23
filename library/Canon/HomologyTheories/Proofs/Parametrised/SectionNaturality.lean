/-
Restriction of sections and their slice cocones along maps over finite pointed sets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Extension.Transformation

/-!
# Restriction of sections along a map

A map `j : X' ⟶ X` sends the simplices over an object of `X'` to those of `X`, and the slices over
a vertex to the slices over its image.  So a section over `X` restricts to one over `X'`, and the
slice cocone of the restricted section is the restriction of that of the section.  Where the map
of slices is right anodyne the two cocones are colimit cocones together.

## Main definitions

* `HomologyTheories.overPush`, `HomologyTheories.sliceRestrict`
* `HomologyTheories.restrictSection`

## Main results

* `HomologyTheories.restrictSection_sectionOfMap_val`
* `HomologyTheories.hasSectionColimit_comp_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit)

namespace HomologyTheories

noncomputable section

section General

variable {I : Type} [SmallCategory I] {X X' : SSet.{u}}
  (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)) {F : I ⥤ SSet.{u}} (j : X' ⟶ X)

/-- A map of simplicial sets over a nerve on the simplices over an object. -/
def overPush (c : I) : (over (j ≫ p) c : SSet.{u}) ⟶ over p c where
  app m := ↾fun x ↦ ⟨(j.app m (under x), x.1.2), x.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact NatTrans.naturality_apply j g (under x)

variable {p}

/-- The restriction of a section along a map of simplicial sets. -/
def restrictSection (Φ : PartialSection p F fun {_} _ ↦ True) :
    PartialSection (j ≫ p) F fun {_} _ ↦ True where
  val c m x _ := Φ.val c ((overPush p j c).app m x) trivial
  val_map g x _ _ :=
    (Φ.val_congr (NatTrans.naturality_apply (overPush p j _) g x) _ trivial).trans
      (Φ.val_map g _ trivial trivial)
  val_push a m x _ :=
    (Φ.val_congr rfl _ trivial).trans (Φ.val_push a ((overPush p j _).app m x) trivial)

variable {P : X _⦋0⦌ → Prop} {P' : X' _⦋0⦌ → Prop} (hP : ∀ v, P' v → P (j.app _ v))

/-- The slice over a vertex on the vertices with a property maps to the slice over its image. -/
def sliceRestrict (x : X' _⦋0⦌) :
    (slice P' x : SSet.{u}) ⟶ (slice P (j.app _ x) : SSet.{u}) :=
  Subfunctor.lift (Subcomplex.ι _ ≫ SSet.overVertex.mapTo j x) (by
    rintro m - ⟨σ, rfl⟩ i
    refine (congrArg P ?_).mp (hP _ (σ.2 i))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.overVertex.mapTo_forget j x) (op ⦋0⦌)) _).symm.trans ?_
    exact congrArg ((SSet.overVertex.forget (j.app _ x)).app _)
      (NatTrans.naturality_apply (SSet.overVertex.mapTo j x) _ σ.1))

/-- The map of slices given by a monomorphism is a monomorphism. -/
theorem mono_sliceRestrict [Mono j] (x : X' _⦋0⦌) : Mono (sliceRestrict j hP x) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun m ↦ (mono_iff_injective _).2 fun σ τ h ↦ Subtype.ext (Subtype.ext ?_)
  exact (mono_iff_injective (j.app (op ⦋m.unop.len + 1⦌))).1
    ((NatTrans.mono_iff_mono_app j).1 inferInstance _) (congrArg (fun z ↦ z.1.1) h)

/-- The slice cocone of a restricted section is the restriction of the slice cocone. -/
theorem sliceCocone_restrictSection (Φ : PartialSection p F fun {_} _ ↦ True) (x : X' _⦋0⦌)
    {c : I} (h : vertexObj (j ≫ p) x ⟶ c) :
    sliceCocone (j ≫ p) (P := P') (restrictSection j Φ) x h =
      sliceRestrict j hP x ▷ Δ[1] ≫ sliceCocone p (P := P) Φ (j.app _ x) h :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Φ.val_congr (NatTrans.naturality_apply (overPush p j c) _
      (extendOver (j ≫ p) h σ.1)) trivial trivial

/-- The value of a restricted section at a vertex is the value at the image. -/
theorem vertexValue_restrictSection (Φ : PartialSection p F fun {_} _ ↦ True) (x : X' _⦋0⦌)
    {c : I} (h : vertexObj (j ≫ p) x ⟶ c) :
    vertexValue (j ≫ p) (restrictSection j Φ) x h = vertexValue p Φ (j.app _ x) h :=
  rfl

/-- Where the map of slices is right anodyne, a restricted section has a colimit cocone exactly
when the section has one at the image. -/
theorem isColimitCylinder_sliceCocone_restrictSection_iff
    (Φ : PartialSection p F fun {_} _ ↦ True) (x : X' _⦋0⦌) {c : I}
    (h : vertexObj (j ≫ p) x ⟶ c) [SSet.Quasicategory (F.obj c)]
    [Mono (sliceRestrict j hP x)] (hr : rightAnodyne (sliceRestrict j hP x)) :
    SSet.IsColimitCylinder (sliceCocone (j ≫ p) (P := P') (restrictSection j Φ) x h)
        (vertexValue (j ≫ p) (restrictSection j Φ) x h) ↔
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φ (j.app _ x) h)
        (vertexValue p Φ (j.app _ x) h) := by
  rw [sliceCocone_restrictSection j hP, vertexValue_restrictSection]
  exact IsColimitCylinder.precomp_iff_rightAnodyne (ι₁_comp_sliceCocone Φ _ h) _ hr

end General

section OverFinPtd

variable {X X' : SSet.{u}} {π : X ⟶ NFin.{u}} {G : FinPtd.{u} ⥤ SSet.{u}} (j : X' ⟶ X)

/-- The restriction of the section of a map to the relative nerve is the section of the composite
map. -/
theorem restrictSection_sectionOfMap_val (f : X ⟶ Canon.relativeNerve G)
    (hf : f ≫ relativeNerveBase G = π)
    (hjf : (j ≫ f) ≫ relativeNerveBase G = j ≫ π) {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over ((j ≫ π) ≫ toSegalNerve) c : SSet.{u}).obj m) :
    (sectionOfMap (j ≫ f) hjf).val c y trivial =
      (restrictSection j (sectionOfMap f hf)).val c y trivial :=
  rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {P' : X' _⦋0⦌ → Prop}
  (hP : ∀ v, P' v → P (j.app _ v))

/-- Along a map over finite pointed sets with a right anodyne map of slices at a vertex, the
composite has a colimit cocone of sections at the vertex exactly when the map has one at the
image. -/
theorem hasSectionColimit_comp_iff (hq : IsSymmetricMonoidal q) (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    {π' : X' ⟶ NFin.{u}}
    (hjb : ((j ≫ b) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π')
    (x : X' _⦋0⦌) [Mono (sliceRestrict j hP x)] (hr : rightAnodyne (sliceRestrict j hP x)) :
    HasSectionColimit P' (j ≫ b) hjb x ↔ HasSectionColimit P b hb (j.app _ x) := by
  obtain rfl : π' = j ≫ π := hjb.symm.trans (congrArg (j ≫ ·) hb)
  have : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj c) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine Iff.trans (iff_of_eq (congrArg₂ SSet.IsColimitCylinder
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_) ?_))
    (isColimitCylinder_sliceCocone_restrictSection_iff (p := π ≫ toSegalNerve)
      (F := FinPtd.ofSegal.{u} ⋙ straighten q) j hP (sectionOfMap _ hb) x (𝟙 _) hr)
  · exact restrictSection_sectionOfMap_val j _ hb
      ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hb)) _
  · exact restrictSection_sectionOfMap_val j _ hb
      ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hb)) _

end OverFinPtd

end

end HomologyTheories
