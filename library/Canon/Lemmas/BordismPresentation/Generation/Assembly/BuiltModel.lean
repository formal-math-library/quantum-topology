/-
All classes between values of sentences of the built model are values of paragraphs, given the
topological inputs on standard surfaces.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Elementary
import Canon.Lemmas.BordismPresentation.Generation.Handle.FromMorse
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Generation.Surface.StandardCover

/-!
# The assembly for the built model

For the model of an input of the circle the cover by standard surfaces, the connectedness of the
standard components and the closure under time reversal hold, so the values of paragraphs exhaust
the classes between values of sentences as soon as handles are unique and the three standard
handles and the diffeomorphisms of standard surfaces are values of paragraphs: a piece with one
critical point is a handle of index zero or one or the reverse of one.

## Main results

* `BordismPresentation.Generation.isParagraphValue_builtModel`: the assembly.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

/-- The assembly for the model of an input of the circle. -/
theorem isParagraphValue_builtModel {I : BuildInput} (hI : I.IsCircleInput)
    (hA : I.data.IsAnomalyFree)
    (hzeroUnique : ∀ ⦃L M M' : ClosedOrientedManifold 2⦄ (W : BordismB L M) (W' : BordismB L M'),
      Handle.IsZeroHandle W → Handle.IsZeroHandle W' →
      ∃ q : M ⟶ M', diffeoClasses 2 q ∧ (Hom.mk W' : L ⟶ M') = (Hom.mk W : L ⟶ M) ≫ q)
    (honeUnique : ∀ ⦃L M M' : ClosedOrientedManifold 2⦄ (W : BordismB L M) (W' : BordismB L M')
      (d d' : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier),
      Handle.IsOneHandle W d → Handle.IsOneHandle W' d' →
      (∀ i, d' i 0 ∈ connectedComponent (d i 0)) →
      ∃ (p : L ⟶ L) (q : M ⟶ M'), diffeoClasses 2 p ∧ diffeoClasses 2 q ∧
        (Hom.mk W' : L ⟶ M') = p ≫ (Hom.mk W : L ⟶ M) ≫ q)
    (hdiffeo : ∀ (hs hs' : List ℕ)
      (p : CollarDiffeo
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom (closedStandard hs))
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedStandard hs'))),
      IsRealised (modelOfData.{1, 1, 1, 0} I.data hA).obj (modelOfData.{1, 1, 1, 0} I.data hA).hom
        (modelOfData.{1, 1, 1, 0} I.data hA).hom₂ (closedStandard hs) (closedStandard hs') p)
    (hzero : ∀ hs, ∃ W : BordismB (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) hs)
        (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) (0 :: hs)),
      Handle.IsZeroHandle W ∧
        IsStandardValue (modelOfData.{1, 1, 1, 0} I.data hA) hs (0 :: hs) (Hom.mk W))
    (hjoin : ∀ a b hs, ∃ (W : BordismB
        (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) (a :: b :: hs))
        (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) ((a + b) :: hs)))
        (d : Bool → EuclideanSpace ℝ (Fin 2) →
          (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) (a :: b :: hs)).carrier),
      Handle.IsOneHandle W d ∧
      (∃ v, d false 0 = surfaceEquiv _ (glueL
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedComponentSentence a))
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedStandard (b :: hs))) v)) ∧
      (∃ v, d true 0 = surfaceEquiv _ (glueR
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedComponentSentence a))
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedStandard (b :: hs)))
        (glueL (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
            (modelOfData.{1, 1, 1, 0} I.data hA).hom
            (closedComponentSentence b))
          (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
            (modelOfData.{1, 1, 1, 0} I.data hA).hom
            (closedStandard hs)) v))) ∧
      IsStandardValue (modelOfData.{1, 1, 1, 0} I.data hA) _ _ (Hom.mk W))
    (hgenus : ∀ a hs, ∃ (W : BordismB
        (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) (a :: hs))
        (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) ((a + 1) :: hs)))
        (d : Bool → EuclideanSpace ℝ (Fin 2) →
          (standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) (a :: hs)).carrier),
      Handle.IsOneHandle W d ∧
      (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedComponentSentence a))
        (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom
          (closedStandard hs)) v)) ∧
      IsStandardValue (modelOfData.{1, 1, 1, 0} I.data hA) _ _ (Hom.mk W))
    {a b : FreeMonoidalCategory PUnit.{1}} (f g : BinarySentence RibbonGen₁.{0} a b)
    (c : (BordismBicat 1).evalSentence (modelOfData.{1, 1, 1, 0} I.data hA).obj
      (modelOfData.{1, 1, 1, 0} I.data hA).hom f ⟶
      (BordismBicat 1).evalSentence (modelOfData.{1, 1, 1, 0} I.data hA).obj
        (modelOfData.{1, 1, 1, 0} I.data hA).hom g) :
    IsParagraphValue (BordismBicat 1) (modelOfData.{1, 1, 1, 0} I.data hA).obj
      (modelOfData.{1, 1, 1, 0} I.data hA).hom
      (modelOfData.{1, 1, 1, 0} I.data hA).hom₂ f g c :=
  isParagraphValue_of_surfaces
    (exists_iso_standardSurface (modelOfData.{1, 1, 1, 0} I.data hA) rfl
      (heq_of_eq (classOf_mul hI))
      (heq_of_eq (classOf_comul hI)) (heq_of_eq (classOf_unit hI))
      (heq_of_eq (classOf_counit hI)))
    (fun hc => isParagraphValue_classTimeReverse hI hc) handleClasses_or_reverse hdiffeo
    (fun hx => isParagraphValue_toClass_of_handleClasses (φ := modelOfData.{1, 1, 1, 0} I.data hA)
      (connectedSpace_closedComponentSentence hI) hdiffeo hzeroUnique honeUnique hzero hjoin
      hgenus hx) f g c

end BordismPresentation.Generation
