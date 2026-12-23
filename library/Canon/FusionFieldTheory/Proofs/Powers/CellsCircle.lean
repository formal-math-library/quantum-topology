/-
Spaces of 3-morphisms over labels and the circle power.
-/
import Canon.FusionFieldTheory.Proofs.Powers.Circle
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget
import Canon.Lemmas.TensorCat.TC.HomDiscrete

/-!
# Spaces of 3-morphisms over labels

In a presented target every space of 3-morphisms between 2-morphisms over labels is homotopy
discrete, since every such 2-morphism is equivalent to one over a bimodule functor.

## Main definitions and results

* `FusionFieldTheory.Powers.circleSpace`, `FusionFieldTheory.Powers.circleEval`: the power over
  the circle and its evaluation at the base point.
* `FusionFieldTheory.Powers.isHomotopyDiscrete_twoHom`: the discreteness.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower)
open CobordismLow.DimensionTwo.DualPart
open TensorCat

noncomputable section

namespace FusionFieldTheory.Powers

variable {k : Type} [Field k] [PerfectField k] {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (L : TCPresentation k D) {A B : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k A B}

/-- All spaces of 3-morphisms between 2-morphisms over labels are homotopy discrete. -/
theorem isHomotopyDiscrete_twoHom (c d : (twoHom (D.obj (1 : ℕ)) (L.one M) (L.one N)).Obj) :
    IsHomotopyDiscrete ((twoHom (D.obj (1 : ℕ)) (L.one M) (L.one N)).homSpace c d).core := by
  obtain ⟨F, hF⟩ := L.two_essSurj c
  obtain ⟨G, hG⟩ := L.two_essSurj d
  exact LabelComparison.isHomotopyDiscrete_homSpace
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (L.monoidal.2 _) _ _) _ _)
    hF hG (L.three_discrete F G)

/-- The power over the circle of the presented 3-fold space. -/
abbrev circleSpace (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : NUpleSimplicialSpace.{0} 3 :=
  ((powerTarget circle).obj D).obj oneLabel

/-- Evaluation at the base point of the circle. -/
abbrev circleEval (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    circleSpace D ⟶ D.obj oneLabel :=
  evalPower (D.obj oneLabel) circleBase

end FusionFieldTheory.Powers
