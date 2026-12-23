/-
Categories of graded modules as a linear representation of Khovanov and Lauda's 2-category.
-/
import Canon.Bicategory.LinearRepresentation
import Canon.Bridge.Proofs.KacMoody.GradedRepresentation
import Canon.KacMoody.Grading
import Canon.KacMoody.ShiftedLinear

/-!
# Graded modules as a linear representation of Khovanov and Lauda's 2-category

The pseudofunctor `KacMoody.ActionBridge.gradedFunctor` is linear on 2-morphisms, its categories
and functors being linear over the ground ring: it is a linear representation.

## Main definitions

* `KacMoody.ActionBridge.gradedRepresentation`: the representation.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon.TwoKacMoody (Action)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {B : Type v'}
  [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I} {α : I → X} {h : I → X →+ ℤ}
  {D : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {S : (model A h).GradedLift (act α) (Gen.reg (invReg h)) (Gen.deg D h (invDeg D h))}

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Weights go to their categories of graded modules and shifted words to their linear functors:
a linear representation of `U`. -/
def gradedRepresentation (hkill : Kills S Q c) (hnat : IsNaturalOn S)
    (hα : ∀ i j, h i (α j) = D.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![D.pairing i i, D.pairing j j]
      (Q i j) (-(2 * D.pairing i j))) :
    letI := U.grading k α h Q c D hα hQ₀ hQ
    Bicategory.LinearRepresentation.{_, _, _, v', v' + 1} k (Shifted (KacMoody.U k α h Q c)) :=
  letI := U.grading k α h Q c D hα hQ₀ hQ
  { toPseudofunctor := gradedFunctor hkill hnat hα hQ₀ hQ
    preadditive := fun b => inferInstanceAs (Preadditive (S.Modules b.as.as))
    linear := fun b => inferInstanceAs (Linear k (S.Modules b.as.as))
    map_additive := fun f => inferInstanceAs (S.wordFunctor f.1.1 f.1.2 f.2).Additive
    map_linear := fun f => inferInstanceAs ((S.wordFunctor f.1.1 f.1.2 f.2).Linear k)
    map₂_add := fun x y => gradedMap₂_add hkill hnat x.1 y.1 x.2 y.2
    map₂_smul := fun r x => gradedMap₂_smul hkill hnat r x.1 (r • x).1 x.2 (r • x).2 rfl }

end KacMoody.ActionBridge

end
