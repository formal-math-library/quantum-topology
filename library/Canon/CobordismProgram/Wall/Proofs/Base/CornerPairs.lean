import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Values.Proofs.Base.PairCap
import Canon.CobordismProgram.Wall.Proofs.Base.Worlds
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairs

/-!
# Theories of bordisms with a wall as pairs with the corner on the wall as cap

The form of theories with a wall as pairs carried through the induction: a theory of the framed
bordisms with regular walls and a cap on the corner of the first configuration on the wall, at the
first coordinate vector.

## Main definitions

* `CobordismProgram.Walls.wallFrameCorner j`: the cap without labels.
* `CobordismProgram.Walls.IsWallPairsForm`: theories with a wall are pairs with this cap.

## Main results

* `CobordismProgram.Walls.baseSub_le_wallSide`: regular walls are walls.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat CobordismLow Canon.Bordism
open CobordismLow.Local (part part_mono insertParam Sub.homOfLE)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le
  cubeCorner_le_region)
open CobordismGeneral.Values (IsPairsForm coordinateTuple coordinateTuple_mem presentedCaps
  cubeAll)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Relative (WallFramingSpace)
open CobordismProgram.Collar (wallSimplices wallPairFamilies)
open CobordismProgram.Wall (wallSide)

noncomputable section

namespace CobordismProgram.Walls

/-- Framed bordisms with regular walls are bordisms with a wall. -/
theorem baseSub_le_wallSide (n : ℕ) : baseSub n ≤ sideSub (wallSide n) := fun {d L} z hz ↦ by
  have h := (sideSub_placeSide isOpen_basePlace crossesWall_basePlace).ge _ hz
  exact ⟨fun p h0 ↦ (h.1 p h0).1, h.2⟩

/-- The framing by the first coordinate vector, in the hyperplane of the wall. -/
def wallCoordinateFraming (j : ℕ) : (wallSimplices j 0) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (⟨coordinateTuple (n := j + 2) (k := 1) (by omega),
    coordinateTuple_mem _, fun i ↦ by
      simp [coordinateTuple, Fin.ext_iff]⟩ :
    WallFramingSpace 1 (j + 1))

/-- **The cap on the wall of every dimension, without labels**: the corner of the first
configuration on the wall at the first coordinate vector. -/
def wallFrameCorner (j : ℕ) :
    (part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  Sub.homOfLE (part_mono (cubeCorner_le_region j)) ≫
    insertParam _ (wallCoordinateFraming j) ≫
      wallPairFamilies j (k := 0) (Nat.le_add_left 1 j) ≫
        CobordismGeneral.forgetLabels (j + 2)

/-- Theories with a wall and values in `C` are pairs of a theory of the bordisms with regular
walls and a universal cap on the corner. -/
def IsWallPairsForm (j : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hC : IsSymmetricMonoidalComplete C) : Prop :=
  ∀ (v : (part (cubeCornerBoundary j)).toDiagram ⟶ (baseSub (j + 1)).toDiagram)
    (c : (part (cubeCorner j)).toDiagram ⟶ (sideSub (wallSide (j + 1))).toDiagram)
    (_ : c ≫ (sideSub (wallSide (j + 1))).ι = wallFrameCorner j)
    (w : v ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c),
    IsPairsForm (Z := Local.model C) w
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j))

end CobordismProgram.Walls
