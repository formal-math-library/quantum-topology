/-
1-morphisms of a power of the model between constants at the labels of a part are families.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionMoved
import Canon.FusionFieldTheory.Proofs.Powers.FamilyPreimage

/-!
# Families behind 1-morphisms between constants

The constant family of the image of a label in the model is the image of the label of the constant
family. So every 1-morphism of the power of the model between two such constants is isomorphic to
the edge of a family of 1-morphisms.

## Main results

* `FusionFieldTheory.Extension.exists_familyEdge`: **the family of a 1-morphism between constants.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (D.obj oneLabel).Obj} {S : SSet.{0}}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}

/-- **The family of a 1-morphism between constants.** Between the constants at the labels of two
objects every 1-morphism of the power of the model is isomorphic to the edge of a family. -/
theorem exists_familyEdge (hD : IsSymmetricMonoidalComplete D)
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (R : (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM x) ⟶
      (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM y)) :
    ∃ (w : S ⟶ ((D.obj oneLabel).homSpace x y).core)
      (X : (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
          oneLabel).obj (partPoint hC hM x) ⟶
        (targetMap hM hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
          oneLabel).obj (partPoint hC hM y)),
      X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
          (labelEdge ((powerTarget S).obj D)
            (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) x y) (Canon.ihomVertex w) :
              ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S x)
                (constObj S y)).Obj)) ∧
        Nonempty (R ≅ X) := by
  let hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸
      isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_powerTarget S hD) ⦋0⦌
  obtain ⟨c, hc, hc'⟩ := exists_constantPoint (hC := hC) (hS := hS) (hM := hM) (hMS := hMS)
    (x := x) (a₁ := ⟨labelMark x⟩) (a₀ := partPoint hC hM x) rfl rfl
  obtain ⟨d, hd, hd'⟩ := exists_constantPoint (hC := hC) (hS := hS) (hM := hM) (hMS := hMS)
    (x := y) (a₁ := ⟨labelMark y⟩) (a₀ := partPoint hC hM y) rfl rfl
  exact exists_family_iso hD hc hd hc' hd' R

end FusionFieldTheory.Extension
