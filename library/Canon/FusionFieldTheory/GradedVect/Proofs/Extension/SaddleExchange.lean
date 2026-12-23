/-
Two different arrows across the two saddles of the births at boundaries with natural heads.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.HeadPins
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignSaddles
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorBridge

/-!
# The saddles of the births

The saddles of the births are those of the signs at the frame of the plane. At a boundary strict
over all labels whose heads are pins of one natural value, the marks of the pins are units kept by
the maps of labels. So two different arrows pass across the two saddles together there, when
closing by either elbow keeps them.

## Main results

* `FusionFieldTheory.Extension.haveSameTwoCells_saddleSides`: **the saddle step of the births.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex)

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : ∀ m : ℕ, MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    Z.obj (Local.Index.mk m (cellIndex 0 0))}
  (hW : ∀ m, IsStrictBoundary φ W m (h₀ m)) (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)
  {U : ∀ m : SegalGamma, LabelBicat hZ m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hZ g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells Z m)) 0}
  (hu : ∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue (h₀ m) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hue huN in
/-- **The saddle step of the births.** At a boundary strict over all labels, with pins at the head
natural in the labels, two different arrows are the same at the two saddles of the births when
closing by either elbow keeps them. -/
theorem haveSameTwoCells_saddleSides
    (hfirst : ClosesFirst (hA := hA) h linearIndependent_saddleFrame (hW 2) (hu 2) hF hs ht
      (UnderUnits.unitTensor hU))
    (hsecond : ClosesSecond (hA := hA) h linearIndependent_saddleFrame (hW 2) (hu 2) hF hs ht
      (UnderUnits.unitTensor hU)) :
    HaveSameTwoCells (hA := hA) h (hW 1) (hu 1) hF hs ht
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 0))
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 1)) (U oneLabel) :=
  haveSameTwoCells_saddles h linearIndependent_saddleFrame (hW 2) (hu 2) hF hs ht
    (UnderUnits.unitTensor hU) (hW 1) (hu 1) (huN _) (huN _) (huN _) (hue 2) (hue 1)
    (congrArg MarkedBicat.mark (hU (SegalGamma.unitHom (1 : ℕ)))) hfirst hsecond

end FusionFieldTheory.Extension
