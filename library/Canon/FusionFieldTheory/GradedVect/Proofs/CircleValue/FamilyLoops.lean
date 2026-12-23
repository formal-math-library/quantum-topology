/-
The collapsed family along loops of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.LoopValues
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleRealisers

/-!
# The family along loops

Restricted along a map of parameters a collapsed family keeps the head at the unit and the outer
faces at the theory read by constants.

## Main results

* `FusionFieldTheory.CircleValue.collapsed_head_tail_pre`: **head and faces of a restriction.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight pointIndex)
open FusionFieldTheory.Extension (constPower_comp_pre)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {S K : SSet.{0}}
  {φS : forgetLast ⋙ collapsedCurves ⟶ model C ⋙ ihom S}
  {WS : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)}

/-- **Head and faces of a restriction.** -/
theorem collapsed_head_tail_pre
    (hφS : Functor.whiskerLeft forgetLast collapse ≫ φS = strictHom u ≫ constPower (model C) S)
    (hh : WS ≫ headRestrict (model C ⋙ ihom S) =
      pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) S)
    (ht : WS ≫ tailRestrict (model C ⋙ ihom S) =
      Functor.whiskerRight joinRight collapsedCurves ≫ φS) (r : K ⟶ S) :
    let W₀ := WS ≫ Functor.whiskerLeft (onLevels shiftLevels)
      (Functor.whiskerLeft (model C) (pre r))
    (Functor.whiskerLeft joinIndex collapse ≫ W₀) ≫ headRestrict (model C ⋙ ihom K) =
        pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) K ∧
      (Functor.whiskerLeft joinIndex collapse ≫ W₀) ≫ tailRestrict (model C ⋙ ihom K) =
        Functor.whiskerRight joinRight curves ≫ strictHom u ≫ constPower (model C) K := by
  intro W₀
  constructor
  · simp only [W₀, Category.assoc]
    rw [← headRestrict_comp_whiskerLeft, reassoc_of% hh,
      show constPower (onLevels colLevels ⋙ model C) S ≫
        Functor.whiskerLeft (onLevels colLevels) (Functor.whiskerLeft (model C) (pre r)) =
          constPower (onLevels colLevels ⋙ model C) K from
        constPower_comp_pre (onLevels colLevels ⋙ model C) r]
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (NatTrans.ext (funext fun _ ↦
      Limits.IsTerminal.hom_ext CartesianMonoidalCategory.isTerminalTensorUnit _ _))
  · simp only [W₀, Category.assoc]
    rw [← tailRestrict_comp_whiskerLeft, reassoc_of% ht]
    have e : Functor.whiskerLeft joinIndex collapse ≫
        Functor.whiskerRight joinRight collapsedCurves =
          Functor.whiskerRight joinRight curves ≫ Functor.whiskerLeft forgetLast collapse :=
      NatTrans.ext (funext fun _ ↦ (collapse.naturality _).symm)
    rw [reassoc_of% e, reassoc_of% hφS, constPower_comp_pre]

end FusionFieldTheory.CircleValue
