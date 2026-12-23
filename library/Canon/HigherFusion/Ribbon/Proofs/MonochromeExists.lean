import Canon.HigherFusion.Ribbon.Proofs.FreeRibbonCategory
import Canon.HigherFusion.Ribbon.Proofs.MonochromeSections
import Canon.HigherFusion.Ribbon.Proofs.MonochromeVertices
import Canon.HigherFusion.Ribbon.Proofs.LiftProbe

/-!
# Monochrome twisted sections exist

Oriented framed tangles give a ribbon category whose truncation is free on the framed point, so
reading its values along ribbon functors gives twisted sections with any object as value.

## Main results

* `HigherFusion.exists_monochrome`: at every cell with one level in the last direction every
  object is shown in all gaps by a twisted section.
* `HigherFusion.hasTwistedValues_of_isRibbon`: so every grid on a cell of one gap is a value.
* `HigherFusion.exists_monochrome_point`: every object is the value of a twisted section at the
  cell of one point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
  {θ : 𝟭 E ≅ 𝟭 E}

/-- **Every object of a ribbon category is the value of a twisted section at the cell of one
point.** -/
theorem exists_monochrome_point (hθ : TensorCat.IsRibbon θ) (z : E) :
    ∃ φ : TwistedSection θ (PictureCell.mk (squareCell 0)), Nonempty ((squareValue E).obj
      ((TwistedSection.value θ (J := squareBox 0) (𝟙 (PictureCell.mk (squareCell 0)))).obj φ) ≅
        z) := by
  obtain ⟨C, e, -, -, _, _, _, η, ⟨thC⟩, hP, -⟩ := exists_free_ribbonCategory_tangles.{0, 0}
  exact RotatedPictureExtension.exists_twistedSection_point thC (a := e.point) hP hθ z

/-- **At a cell with one level in the last direction every object of a ribbon category is shown
in all gaps by a twisted section.** -/
theorem exists_monochrome (hθ : TensorCat.IsRibbon θ) {J : BoxCell} (hl : J.cell.len 2 = 0)
    (z : E) :
    ∃ φ : TwistedSection θ (BoxCell.toPicture.obj J),
      ∀ (r : Fin (BoxCell.toIndex.obj J 0).len) (s : Fin (BoxCell.toIndex.obj J 1).len)
        (t : Fin ((BoxCell.toIndex.obj J 2).len + 1)),
        Nonempty ((gridDiagram.gap (k := op (BoxCell.toIndex.obj J)) r s t).obj
          ((TwistedSection.value θ (J := J) (𝟙 _)).obj φ) ≅ z) := by
  obtain ⟨C, e, -, -, _, _, _, η, ⟨thC⟩, hP, -⟩ := exists_free_ribbonCategory_tangles.{0, 0}
  obtain ⟨a, ha⟩ := C.exists_value_squares J 0 fun _ _ => C.objectClass e.point
  have hl' : (BoxCell.toIndex.obj J 2).len + 1 = 1 := congrArg (· + 1) hl
  obtain ⟨φ, hφ⟩ := RotatedPictureExtension.exists_twistedSection_squares thC hP a 0 ha hθ z
  refine ⟨φ, fun r s t => ?_⟩
  obtain rfl : t = 0 := Fin.ext (by have := t.isLt; simp only [Fin.val_zero]; omega)
  exact hφ r s

/-- On a cell of one gap and one height every grid is the value of a twisted section. -/
theorem hasTwistedValues_of_isRibbon (hθ : TensorCat.IsRibbon θ) {J : BoxCell}
    (hJ : J.cell.len = ![1, 1, 0]) : HasTwistedValues θ J :=
  hasTwistedValues_of_squares hJ fun z => exists_monochrome hθ (congrFun hJ 2) z

end HigherFusion

end
