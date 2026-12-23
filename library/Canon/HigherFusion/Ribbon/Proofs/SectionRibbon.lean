import Canon.HigherFusion.Ribbon.Proofs.CalculusCells
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.NerveSections
import Canon.Lemmas.HigherFusion.Ribbon.TwistedSections

/-!
# Twisted sections as values on pictures

The nerves of the sections that turn by a twist form a diagram on pictures inside the coherent
right Kan extension of the grid delooping along the operators of cells, so they compare with it
on boxes, by the value at the identity picture.  When the calculus holds at a cell the sections
on the framed pictures into it have its grids as values.

## Main definitions

* `HigherFusion.sectionDiagram θ`: the nerves of twisted sections on pictures.
* `HigherFusion.sectionComparison θ`: their comparison with the grid delooping on boxes.

## Main results

* `HigherFusion.isEquivalence_eval_of_hasCalculusAt`: framed sections have the grids as values.
* `HigherFusion.isWeakEquivalence_sectionComparison`: if the values of twisted sections are
  equivalences, the comparison is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)

/-- Functors into twisted sections are those into sections. -/
theorem TwistedSection.functor_ext {C : Type} [Category C] {X : PictureCell}
    {F G : C ⥤ TwistedSection θ X}
    (h : F ⋙ TwistedSection.forget θ X = G ⋙ TwistedSection.forget θ X) : F = G :=
  CategoryTheory.Functor.ext (fun a => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h a))
    fun a b f => (TwistedSection.forget θ X).map_injective (by
      simpa [eqToHom_map] using Functor.congr_hom h f)

/-- Restriction of twisted sections along the identity does nothing. -/
theorem TwistedSection.restrict_id (X : PictureCell) :
    TwistedSection.restrict θ (𝟙 X) = 𝟭 _ := by
  refine TwistedSection.functor_ext θ ?_
  change TwistedSection.forget θ X ⋙ PseudoSection.precomp (pictureMap (𝟙 X)) = _
  rw [show pictureMap (𝟙 X) = 𝟙 (pictureSet X) from
    (congrArg (Functor.whiskerLeft _) (corepresented.map_id (op X))).trans
      (Functor.whiskerLeft_id' _), PseudoSection.precomp_id]
  rfl

/-- Restriction of twisted sections along a composite is the composite of the restrictions. -/
theorem TwistedSection.restrict_comp {X Y Z : PictureCell} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TwistedSection.restrict θ (f ≫ g) =
      TwistedSection.restrict θ g ⋙ TwistedSection.restrict θ f := by
  refine TwistedSection.functor_ext θ ?_
  change TwistedSection.forget θ Z ⋙ PseudoSection.precomp (pictureMap (f ≫ g)) =
    TwistedSection.forget θ Z ⋙ PseudoSection.precomp (pictureMap g) ⋙
      PseudoSection.precomp (pictureMap f)
  rw [← PseudoSection.precomp_comp, show pictureMap (f ≫ g) = pictureMap f ≫ pictureMap g from
    (congrArg (Functor.whiskerLeft _) (corepresented.map_comp g.op f.op)).trans
      (Functor.whiskerLeft_comp _ _ _)]

/-- The nerves of the twisted sections, as values on pictures. -/
def sectionDiagram : PictureCellᵒᵖ ⥤ SSet.{0} where
  obj X := nerve (TwistedSection θ X.unop)
  map f := nerveMap (TwistedSection.restrict θ f.unop)
  map_id X := (congrArg nerveMap (TwistedSection.restrict_id θ X.unop)).trans nerveMap_id
  map_comp f g :=
    (congrArg nerveMap (TwistedSection.restrict_comp θ g.unop f.unop)).trans (nerveMap_comp _ _)

/-- A pseudosection as coherent transformations. -/
abbrev sectionsToTransformations (E : Type) [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] (P : BoxCellᵒᵖ ⥤ Type) :
    nerve (PseudoSection P (cellGroupoids E)) ⟶
      coherentNat (P ⋙ discrete) (cellGroupoids E ⋙ nerveFunctor) :=
  (@asIso _ _ _ _ (PseudoSection.toSections P (cellGroupoids E))
    PseudoSection.isIso_toSections).inv

/-- It is inverse to the reading of transformations. -/
theorem sectionsToTransformations_toSections (P : BoxCellᵒᵖ ⥤ Type) :
    sectionsToTransformations E P ≫ PseudoSection.toSections P (cellGroupoids E) = 𝟙 _ :=
  (@asIso _ _ _ _ (PseudoSection.toSections P (cellGroupoids E))
    PseudoSection.isIso_toSections).inv_hom_id

/-- Twisted sections among all coherent transformations out of pictures into the grids. -/
def sectionInclusion :
    sectionDiagram θ ⟶
      coherentRan BoxCell.toPicture.op (BoxCell.toIndex.op ⋙ gridDelooping E) where
  app X :=
    nerveMap (TwistedSection.forget θ X.unop) ≫ sectionsToTransformations E (pictureSet X.unop)
  naturality X Y f := by
    have := PseudoSection.isIso_toSections (P := pictureSet Y.unop) (A := cellGroupoids E)
    have h : coherentNat.precomp (Functor.whiskerRight (pictureMap f.unop) discrete)
        (cellGroupoids E ⋙ nerveFunctor) ≫
          PseudoSection.toSections (pictureSet Y.unop) (cellGroupoids E) =
        PseudoSection.toSections (pictureSet X.unop) (cellGroupoids E) ≫
          nerveMap (PseudoSection.precomp (pictureMap f.unop)) :=
      PseudoSection.precomp_toSections (pictureMap f.unop)
    change nerveMap (TwistedSection.restrict θ f.unop) ≫
        nerveMap (TwistedSection.forget θ Y.unop) ≫
          sectionsToTransformations E (pictureSet Y.unop) =
      (nerveMap (TwistedSection.forget θ X.unop) ≫
        sectionsToTransformations E (pictureSet X.unop)) ≫
          coherentNat.precomp (Functor.whiskerRight (pictureMap f.unop) discrete)
            (cellGroupoids E ⋙ nerveFunctor)
    refine (cancel_mono (PseudoSection.toSections (pictureSet Y.unop) (cellGroupoids E))).1 ?_
    simp only [Category.assoc, sectionsToTransformations_toSections, Category.comp_id, h]
    rw [reassoc_of% (sectionsToTransformations_toSections (E := E) (pictureSet X.unop)),
      ← nerveMap_comp, ← nerveMap_comp]
    rfl

/-- The comparison of twisted sections with the grid delooping on boxes. -/
def sectionComparison :
    (coherentNat (BoxCell.toPicture.op ⋙ sectionDiagram θ)
      (BoxCell.toIndex.op ⋙ gridDelooping E)) _⦋0⦌ :=
  (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op (sectionInclusion θ)) _).app _
    (RightExtension.comparison BoxCell.toPicture.op (BoxCell.toIndex.op ⋙ gridDelooping E))

/-- Restriction to the arrows out of a cell keeps the value at the identity. -/
theorem evalAt_cellMap {D D' : Type} [SmallCategory D] [SmallCategory D'] (Φ : D ⥤ D') (e : D)
    (H : D ⥤ SSet.{0}) :
    coherentNat.precomp (RightExtension.cellMap Φ e) H ≫
        coherentNat.evalAt (F := corepresented.{0} e ⋙ discrete) (G := H) e (ULift.up (𝟙 e)) =
      coherentNat.evalAt (F := Φ ⋙ corepresented.{0} (Φ.obj e) ⋙ discrete) (G := H) e
        (ULift.up (𝟙 (Φ.obj e))) :=
  (coherentNat.precomp_evalAt _ _ _).trans (congrArg (coherentNat.evalAt e)
    (ULift.ext _ _ (Φ.map_id e)))

/-- Its component is the value at the identity picture. -/
theorem component_sectionComparison (J : BoxCellᵒᵖ) :
    coherentNat.component (sectionComparison θ) J =
      nerveMap (TwistedSection.value θ (J := J.unop) (𝟙 (BoxCell.toPicture.obj J.unop))) := by
  have hc : coherentNat.component (sectionComparison θ) J =
      (sectionInclusion θ).app (BoxCell.toPicture.op.obj J) ≫ coherentNat.component
        (RightExtension.comparison BoxCell.toPicture.op (cellGroupoids E ⋙ nerveFunctor)) J :=
    SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have he := PseudoSection.toSections_eval (P := pictureSet (BoxCell.toPicture.obj J.unop))
    (A := cellGroupoids E) (d := J) (ULift.up (𝟙 (BoxCell.toPicture.op.obj J)))
  rw [hc, RightExtension.component_comparison]
  refine (congrArg ((sectionInclusion θ).app (BoxCell.toPicture.op.obj J) ≫ ·)
    ((evalAt_cellMap BoxCell.toPicture.op J (cellGroupoids E ⋙ nerveFunctor)).trans he.symm)).trans
      ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (sectionsToTransformations_toSections _)).trans
      (Category.id_comp _)))).trans ?_)
  exact (nerveMap_comp _ _).symm

/-- **The comparison is a weak equivalence** where the value at the identity picture is an
equivalence. -/
theorem isWeakEquivalence_sectionComparison
    (h : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence)
    (J : BoxCellᵒᵖ) :
    HigherCat.IsWeakEquivalence (coherentNat.component (sectionComparison θ) J) := by
  rw [component_sectionComparison]
  have := h J.unop
  exact isWeakEquivalence_nerveMap_of_isEquivalence _

/-- **Where the calculus holds, sections on framed pictures have the grids as values.** -/
theorem isEquivalence_eval_of_hasCalculusAt {J : BoxCell}
    (h : HasCalculusAt (gridDelooping E) J) :
    (PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj J)) (K := cellGroupoids E)
      (d := op J) (ULift.up (𝟙 _))).IsEquivalence := by
  let := Groupoid.ofIsGroupoid (C := PseudoSection (framedSet (BoxCell.toFramed.obj J))
    (cellGroupoids E))
  let := Groupoid.ofIsGroupoid (C := (cellGroupoids E).obj (op J))
  have := PseudoSection.isIso_toSections (P := framedSet (BoxCell.toFramed.obj J))
    (A := cellGroupoids E)
  refine (isWeakEquivalence_nerveMap_iff_of_groupoid _).1 ?_
  refine (HigherCat.isWeakEquivalence_of_isIso (PseudoSection.toSections
    (framedSet (BoxCell.toFramed.obj J)) (cellGroupoids E))).of_comp_left ?_
  refine (congrArg HigherCat.IsWeakEquivalence (PseudoSection.toSections_eval
    (A := cellGroupoids E) (P := framedSet (BoxCell.toFramed.obj J)) _)).mpr ?_
  exact (congrArg HigherCat.IsWeakEquivalence (evalAt_cellMap BoxCell.toFramed.op (op J)
    (cellGroupoids E ⋙ nerveFunctor))).mp
      (h.comp ((corepresented.universalElement.{0} (op J)).isWeakEquivalence_evalAt _))

end HigherFusion

end
