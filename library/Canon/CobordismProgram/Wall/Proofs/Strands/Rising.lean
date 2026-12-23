import Canon.CobordismProgram.Wall.Proofs.Line.RisingPoints
import Canon.CobordismProgram.Wall.Proofs.Strands.Relabel

/-!
# Increasing curves labelled by classes are points

At every index the constant curves are a weak equivalence from the regraded bordisms of dimension
zero to the families increasing in time labelled by classes: this is `Line.toRisingPlain` read
along the levels of classes, so the slice at the middle is an inverse.

## Main definitions

* `CobordismProgram.Strands.toRising`: points as constant curves labelled by classes.
* `CobordismProgram.Strands.ofRising d`: the middle slices, at an index.

## Main results

* `CobordismProgram.Strands.ofRising_comp_toRising_app`: they are inverse up to homotopy.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon Canon.Bordism MonoidalCategory
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (bordDiagram)

noncomputable section

namespace CobordismProgram.Strands

/-- **Points as constant curves labelled by classes.** -/
def toRising : classIndex ⋙ bordDiagram ⟶ classLevels ⋙ risingSub.toDiagram :=
  Functor.whiskerLeft classLevels Line.toRisingPlain

/-- The middle slices, at an index. -/
def ofRising (d : Index 1) :
    (classLevels ⋙ risingSub.toDiagram).obj d ⟶ (classIndex ⋙ bordDiagram).obj d :=
  Line.middleHom (classLevels.obj d)

/-- Slices followed by constant curves are homotopic to the identity. -/
theorem ofRising_comp_toRising_app (d : Index 1) :
    HomotopyClass.mk (ofRising d ≫ toRising.app d) = HomotopyClass.mk (𝟙 _) := by
  refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := ofRising d ≫ toRising.app d)
    { h := Line.shrinkHom (classLevels.obj d)
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_shrinkCurves_zero (a := L.unop) (Line.isIncreasing_val x) _ _ fun s ↦
        edgeParam_ι₀ x s)
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_shrinkCurves_one (a := L.unop) (Line.isIncreasing_val x) _ _ fun s ↦
        edgeParam_ι₁ x s)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end CobordismProgram.Strands
