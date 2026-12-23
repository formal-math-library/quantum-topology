import Canon.CobordismGeneral.Values.Proofs.Base.PairCap

/-!
# Theories as pairs with the corner of the standard pair as cap

The form of theories as pairs carried through the induction: the cap is the corner of the first
configuration at the coordinate framing, without labels.  In dimension two this is the cap of that
dimension.

## Main definitions

* `CobordismGeneral.Assembly.frameCorner j`: the cap without labels.
* `CobordismGeneral.Assembly.IsCornerPairsForm hC`: theories into `C` are pairs with this cap.

## Main results

* `CobordismGeneral.Assembly.isCornerPairsForm_zero`: dimension two.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.Slices (regularSub)
open CobordismLow.Opens (fieldBord)
open Canon.Bordism (fieldStructure frameType)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le pairFamilies)
open CobordismGeneral.Values (cubeAll)

noncomputable section

namespace CobordismGeneral.Assembly

/-- The cap of every dimension, without labels: the corner of the first configuration at the
coordinate framing. -/
def frameCorner (j : ℕ) :
    (Local.part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  Local.Sub.homOfLE (Local.part_mono (Generation.cubeCorner_le_region j)) ≫
    Local.insertParam _ (Values.coordinateFraming (Nat.le_add_left 1 (j + 1))) ≫
      pairFamilies j 0 (Nat.le_add_left 1 (j + 1)) ≫ CobordismGeneral.forgetLabels (j + 2)

/-- Theories with values in `C` are pairs of a theory without critical points of the last time and
a universal cap on the corner. -/
def IsCornerPairsForm (j : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hC : IsSymmetricMonoidalComplete C) : Prop :=
  ∀ (v : (Local.part (cubeCornerBoundary j)).toDiagram ⟶
      (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram)
    (w : v ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
      Local.Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ frameCorner j),
    Values.IsPairsForm (Z := Local.model C) w
      (Values.presentedCaps (B := (Local.part (cubeCorner j)).toDiagram) hC
        (cubeAll Local.pairCorner j))

/-- **In dimension two theories are pairs with this cap.** -/
theorem isCornerPairsForm_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) : IsCornerPairsForm 0 C hC :=
  fun _ w ↦ Values.isPairsForm_pairCorner_zero hC hD w

end CobordismGeneral.Assembly
