import Canon.CobordismGeneral.Generation.Proofs.Cap.Cap
import Canon.CobordismGeneral.Values.Proofs.Base.PairCap

/-!
# Theories as pairs with the corner of the standard pair as cap

The form of theories as pairs carried through the induction: the cap is the corner of the first
configuration at the coordinate framing, without labels.  In dimension two this is the cap of that
dimension.

## Main definitions

* `CobordismGeneral.Values.frameCorner j`, `frameCornerBoundary j`: the cap without labels and
  its boundary, among the bordisms without critical points.
* `CobordismGeneral.Values.IsCornerPairsForm hC`: theories into `C` are pairs with this cap.

## Main results

* `CobordismGeneral.Values.isCornerPairsForm_zero`: dimension two.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.Slices (regularSub)
open CobordismLow.Opens (fieldBord)
open Canon.Bordism (fieldStructure frameType)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le pairFamilies
  filtration_zero_eq)

noncomputable section

namespace CobordismGeneral.Values

/-- The cap of every dimension, without labels: the corner of the first configuration at the
coordinate framing. -/
def frameCorner (j : ℕ) :
    (Local.part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  Local.Sub.homOfLE (Local.part_mono (Generation.cubeCorner_le_region j)) ≫
    Local.insertParam _ (coordinateFraming (Nat.le_add_left 1 (j + 1))) ≫
      pairFamilies j 0 (Nat.le_add_left 1 (j + 1)) ≫ CobordismGeneral.forgetLabels (j + 2)

/-- The cap without labels is the cap of the filtration with its labels forgotten. -/
theorem frameCorner_eq (j : ℕ) :
    frameCorner j = Generation.cubeCap j ≫ (Generation.filtration (j + 1) 1).ι ≫
      CobordismGeneral.forgetLabels (j + 2) := by
  rw [frameCorner, reassoc_of% (Generation.cubeCap_ι j)]

/-- The boundary of the cap without labels, among the bordisms without critical points of the last
time. -/
def frameCornerBoundary (j : ℕ) : (Local.part (cubeCornerBoundary j)).toDiagram ⟶
    (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ frameCorner j) _
    fun z ↦ by
      rw [frameCorner_eq]
      exact (filtration_zero_eq.le _ (Generation.cubeCap_mem_filtration_zero j z) :)

/-- It is the restriction of the cap without labels. -/
theorem frameCornerBoundary_ι (j : ℕ) :
    frameCornerBoundary j ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
      Local.Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ frameCorner j :=
  rfl

/-- Theories with values in `C` are pairs of a theory without critical points of the last time and
a universal cap on the corner. -/
def IsCornerPairsForm (j : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hC : IsSymmetricMonoidalComplete C) : Prop :=
  IsPairsForm (Z := Local.model C) (frameCornerBoundary_ι j)
    (presentedCaps (B := (Local.part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j))

/-- **In dimension two theories are pairs with this cap.** -/
theorem isCornerPairsForm_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) : IsCornerPairsForm 0 C hC :=
  isPairsForm_pairCorner_zero hC hD _

end CobordismGeneral.Values
