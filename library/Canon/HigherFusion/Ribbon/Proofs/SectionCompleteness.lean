import Canon.HigherFusion.Ribbon.Proofs.SectionRibbon
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridAdjoints

/-!
# The extension to rotated pictures of a twist

When the values of the sections that turn by `θ` at the identity pictures are equivalences, those
sections extend the grid delooping of a rigid braided category to rotated pictures.

## Main definitions

* `HigherFusion.sectionRibbon θ`: the extension by the twisted sections.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)

/-- The nerves of twisted sections are Kan complexes. -/
theorem kanComplex_sectionDiagram (X : PictureCellᵒᵖ) :
    SSet.KanComplex ((sectionDiagram θ).obj X) :=
  let := Groupoid.ofIsGroupoid (C := TwistedSection θ X.unop)
  kanComplex_nerve_of_groupoid _

/-- The grid delooping with the sections that turn by `θ` as operations along pictures. -/
def sectionRibbon [RigidCategory E] (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence) :
    RotatedPictureExtension where
  Y := gridDelooping E
  isPresentation := ⟨(isKMonoidal_gridDelooping E).1.1,
    (isKMonoidal_gridDelooping E).2 1 rfl, exists_isKMonoidal_gridDelooping E⟩
  G := sectionDiagram θ
  kanComplex := kanComplex_sectionDiagram θ
  comparison := sectionComparison θ
  isWeakEquivalence_comparison := isWeakEquivalence_sectionComparison θ hv

end HigherFusion

end
