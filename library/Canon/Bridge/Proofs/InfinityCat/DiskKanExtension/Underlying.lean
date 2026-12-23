/-
Left Kan extensions in the underlying infinity-category from colimit cocones of sections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SliceColimit
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Monoidal

/-!
# Left Kan extensions at objects over `⟨1⟩`

Over an object over `⟨1⟩` of a coCartesian fibration the slice on the vertices with a property
contains, as a right anodyne part, the slice in the underlying infinity-category.  So a map whose
section has a colimit cocone there is, at this object, a left Kan extension from these vertices.

See more: Lurie, *Higher topos theory*, Definition 4.3.2.2.

## Main results

* `InfinityCat.DiskKanExtension.isLeftKanExtendedAt_of_hasSectionColimit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A map with a colimit cocone of its section at an object over `⟨1⟩` is a left Kan extension
there from the vertices with the property. -/
theorem isLeftKanExtendedAt_of_hasSectionColimit [hq : IsSymmetricMonoidal q] {X : SSet.{u}}
    {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (x₀ : (underlying π : SSet.{u}) _⦋0⦌)
    (hcol : SSet.IsColimitCylinder
      (sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x₀.1 (𝟙 _))
      (vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hb) x₀.1 (𝟙 _))) :
    IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (b ≫ elementsToTotal q) x₀ := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have := hπ.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration π
  have : Quasicategory (underlying π : SSet.{u}) := quasicategory_fibre π _
  let D := (X.fullSubcomplex_o P).preimage (underlying π).ι
  have : Quasicategory (D : SSet.{u}) := by
    rw [show D = _ from SSet.preimage_fullSubcomplex _ _]
    exact SSet.quasicategory_fullSubcomplex _
  let x := x₀.1
  have hx₀ : π.app _ x = NFin.pt 1 := (vertex_mem_fibre_iff π _ _).1 x₀.2
  let a : FinPtd.{u} := FinPtd.ofSegal.{u}.obj (vertexObj (π ≫ toSegalNerve) x)
  have : Quasicategory ((straighten q).obj a) := quasicategory_straightenObj hc _
  have : Quasicategory ((FinPtd.ofSegal.{u} ⋙ straighten q).obj
      (vertexObj (π ≫ toSegalNerve) x)) := quasicategory_straightenObj hc _
  have hq' : (b ≫ elementsToTotal q) ≫ q = π :=
    (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).trans
        ((Category.assoc _ _ _).symm.trans hb))
  let U := underlyingMap (b ≫ elementsToTotal q) hq'
  -- evaluation into the underlying infinity-category
  have hev : ∀ v : NFin.{u} _⦋0⦌, nerveEquiv.symm a = v →
      ∃ e : (straighten q).obj a ⟶ (fibre q v : SSet.{u}),
        e ≫ (fibre q v).ι = evalId q a ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
    rintro _ rfl
    exact ⟨evalFibre q a, evalFibre_ι q a, rlp_evalFibre hc a⟩
  obtain ⟨e, heι, her⟩ := hev (NFin.pt 1)
    ((ComposableArrows.ext₀ rfl : nerveEquiv.symm a = π.app _ x).trans hx₀)
  let k₀ : (idPart π P x : SSet.{u}) ⊗ Δ[1] ⟶ (straighten q).obj a :=
    (idPart π P x).ι ▷ Δ[1] ≫ sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _)
  let z := vertexValue (π ≫ toSegalNerve) (sectionOfMap _ hb) x (𝟙 _)
  have hk₁ : SSet.ι₁ ≫ sliceCocone (π ≫ toSegalNerve) (P := P) (sectionOfMap _ hb) x (𝟙 _) =
      SSet.const z := ι₁_comp_sliceCocone _ x (𝟙 _)
  have h₁ : SSet.ι₁ ≫ k₀ = SSet.const z := by
    rw [ι₁_comp_assoc, hk₁, SSet.comp_const]
  have hz : e.app _ z = U.app _ x₀ := Subtype.ext
    ((congrArg (fun k : (straighten q).obj a ⟶ V => k.app _ z) heι).trans
      (vertexValue_evalFibre b hb x))
  -- the identity part is the slice in the underlying infinity-category
  let S := D.preimage (overVertex.forget x₀)
  let i : (S : SSet.{u}) ⟶ (idPart π P x : SSet.{u}) := (fibreSlicePartIso π P x₀ hx₀).hom
  have hi : (i ≫ (idPart π P x).ι) ≫ (Canon.RelativeExtension.slice P x).ι =
      S.ι ≫ SSet.overVertex.mapTo (underlying π).ι x₀ := rfl
  have hcoc : i ▷ Δ[1] ≫ k₀ ≫ e = S.ι ▷ Δ[1] ≫
      altSliceOver.slimCocone x₀ ≫ U := by
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [U, Category.assoc, underlyingMap_ι, heι]
    refine (congrArg (i ▷ Δ[1] ≫ ·) ((Category.assoc _ _ _).symm.trans
      (sliceCocone_evalFibre b hb x))).trans ?_
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    refine (congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ b ≫ elementsToTotal q)
      hi).trans ((comp_whiskerRight_assoc _ _ _ _).trans ?_)
    refine congrArg (S.ι ▷ Δ[1] ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b ≫ elementsToTotal q)
      (altSliceOver.mapTo_slimCocone (underlying π).ι x₀)).trans (Category.assoc _ _ _))
  let k : (D.preimage (altSliceOver.forget (yonedaEquiv.symm x₀)) : SSet.{u}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u}) :=
    subcomplexOverCocone π (X.fullSubcomplex_o P) x₀ ≫ U
  -- the cocone is determined
  have hk : k ≫ (underlying q).ι = subcomplexOverCocone π (X.fullSubcomplex_o P) x₀ ≫
      (underlying π).ι ≫ b ≫ elementsToTotal q :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (underlyingMap_ι _ _))
  refine ⟨k, U.app _ x₀, hk, rfl, isColimitCocone_iff_isColimitCylinder.2 ?_⟩
  have hk₁' : SSet.ι₁ ≫ k = SSet.const (U.app _ x₀) := by
    show SSet.ι₁ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
  have hk₀ : SSet.ι₀ ≫ k = D.fromPreimage (altSliceOver.forget _) ≫ D.ι ≫ U := by
    show SSet.ι₀ ≫ (Subcomplex.ι _ ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone,
      reassoc_of% Subcomplex.fromPreimage_ι]
  have hs : altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫ k =
      S.ι ▷ Δ[1] ≫ altSliceOver.slimCocone x₀ ≫ U := by
    show altSliceOver.ofSlimOn x₀ D ▷ Δ[1] ≫
      ((D.preimage (altSliceOver.forget _)).ι ▷ Δ[1] ≫ altSliceOver.cocone x₀) ≫ U = _
    rw [Category.assoc, ← comp_whiskerRight_assoc, altSliceOver.ofSlimOn, altSliceOver.mapOn_ι,
      comp_whiskerRight_assoc, reassoc_of% altSliceOver.ofSlim_cocone]
  refine (altSliceOver.isColimitCylinder_preimage_iff x₀ D hk₁' (D.ι ≫ U) hk₀).1 ?_
  rw [hs, ← hcoc, ← hz]
  have : Mono (idPart π P x).ι := inferInstance
  have : IsIso i := Iso.isIso_hom (fibreSlicePartIso π P x₀ hx₀)
  refine (isColimitCylinder_precomp_isIso_iff i).2 ?_
  refine (isColimitCylinder_comp_iff_of_rlp her (Homotopy.ofCylinder k₀ rfl h₁)).2 ?_
  exact (IsColimitCylinder.precomp_iff_rightAnodyne hk₁ _
    (rightAnodyne_fibre_slicePart hπ (fun v ↦ isCoCartesianEdge_σ_zero hπ.1 v) hP)).2 hcol

/-- A map whose image in the relative nerve is equivalent to that of a section with colimit
cocones is, at every object over `⟨1⟩`, a left Kan extension from the vertices with the
property. -/
theorem isLeftKanExtendedAt_of_extension [hq : IsSymmetricMonoidal q] {X : SSet.{u}}
    {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Φ : PartialSection (π ≫ toSegalNerve)
      (FinPtd.ofSegal.{u} ⋙ straighten q) fun {_} _ => True}
    (hcol : ∀ (x : X _⦋0⦌) (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := P) Φ x h) (vertexValue _ Φ x h))
    {g : X ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    (x₀ : (underlying π : SSet.{u}) _⦋0⦌) :
    IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) (g ≫ elementsToTotal q) x₀ := by
  have hF : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have hb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π := by
    obtain ⟨-, K, -, h₁, hK, -⟩ := id hg
    refine Eq.trans ?_ (mapOfSection_base Φ)
    exact Eq.symm ((congrArg (· ≫ _) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hK).trans (ι₁_fst_assoc _ _))))
  refine isLeftKanExtendedAt_of_hasSectionColimit hπ hP g hb x₀ ?_
  refine (isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver hF hb
    (mapOfSection_base Φ) hg x₀.1 (𝟙 _)).2 ?_
  have hval : ∀ {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over (π ≫ toSegalNerve) c : SSet.{u}).obj m),
      (sectionOfMap (mapOfSection Φ) (mapOfSection_base Φ)).val c y trivial =
        Φ.val c y trivial := fun y => sectionOfMap_mapOfSection_val Φ y
  refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr (hcol x₀.1 _ (𝟙 _))
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => hval _
  · exact hval _

end InfinityCat.DiskKanExtension
