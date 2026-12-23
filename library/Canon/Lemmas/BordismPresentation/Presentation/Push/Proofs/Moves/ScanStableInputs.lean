/-
Steps of ribbon data are stable under scanning once transpositions and new colours are natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinBraid
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.JoinInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepScanned
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Scanning for ribbon data

With the hexagons of the braiding and of its reverse at the head, joins of colours of ribbon data
carry exchanges, so the steps are stable under scanning as soon as transpositions and new colours
are natural.

## Main results

* `Push.isNatural_join_reverse_of_transpose`: joins by the reverse braiding are natural.
* `Push.isBraidNatural_join_of_transpose`, `Push.isScanStable_step_of_transpose`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- For ribbon data with the hexagon at the head, joins by the reverse braiding are natural once
transpositions are. -/
theorem isNatural_join_reverse_of_transpose (hD : D.IsRibbon)
    (hx : Forest.HeadHexagon D.assoc D.braid (Forest.slots D.obj 0))
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit) (q : ℕ) :
    (Forest.ColourMap.join D.assoc
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) q).IsNatural D.assoc D.leftUnit := by
  refine Forest.isNatural_join
    (headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) 0)
    (headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) 0)
    (headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) 1) ht hx ?_ q
  rw [reverseBraid_eq, Forest.pantsBraid_reverse D.braid _]
  exact (Forest.reverseAlong_reverseAlong _ (isZigzag_swapHeadInvolution _ _ _) _).symm

variable (hD : D.IsRibbon) (hx : Forest.HeadHexagon D.assoc D.braid (Forest.slots D.obj 0))
  (hx' : Forest.HeadHexagon D.assoc
    (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
      D.mul ≅ braiding D.obj D.obj ≫ D.mul) (Forest.slots D.obj 0))
  (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit)
include hD hx hx' ht

/-- For ribbon data with both hexagons at the head, joins of colours carry exchanges. -/
theorem isBraidNatural_join_of_transpose (q : ℕ) :
    (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
      D.leftUnit := by
  have hγ : ∀ c, Forest.pantsBraid D.mul
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) c =
      Forest.reverseAlong (swapHeadInvolution D.obj D.obj c)
        (Forest.pantsBraid D.mul D.braid c) := fun c => by
    rw [reverseBraid_eq]; exact Forest.pantsBraid_reverse D.braid c
  exact Forest.isBraidNatural_join (isNatural_join_of_transpose D hD hx' ht q)
    (isNatural_join_reverse_of_transpose D hD hx ht q) (hγ _)

/-- The steps of ribbon data are stable under scanning once transpositions and new colours are
natural. -/
theorem isScanStable_step_of_transpose
    (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit) :
    IsScanStable (Step.{w, v, u₁, u} D) :=
  isScanStable_step_of_generators ht (isBraidNatural_join_of_transpose D hD hx hx' ht) ha
    (balanceLaw_of_isRibbon hD)

end BordismPresentation.Push
