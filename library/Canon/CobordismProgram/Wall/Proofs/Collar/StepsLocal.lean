import Canon.CobordismProgram.Wall.Proofs.Collar.Slopes
import Canon.CobordismProgram.Wall.Proofs.Collar.StepParts
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseSlot

/-!
# The steps along the wall among collared bordisms

Among collared bordisms one allowed part of a step along the wall includes locally in what the step
reaches, as both the allowed parts and the slope cost nothing along collars.  So the step of Morse
points is attached by every family at the cell whose Morse points on the wall have the parameters
as rows up to a weak equivalence, its slots being read by weak equivalences.

## Main results

* `CobordismProgram.Collar.isLocal_wallMorseStep_le_wallMiddle`,
  `isLocal_wallBirthStep_le_wallOld`.
* `CobordismProgram.Collar.exists_attached_wallMiddle`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub boundary part corep IsLocal)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral (CriticalData labelType IsFrameChart criticalData)
open CobordismGeneral.Generation (Coord cubeIndex cellFamily)
open CobordismProgram.Relative (WallFramingSpace wallMiddle wallOld wallMorseStep
  wallMorseStep_le_wallMiddle wallBirthStep wallBirthStep_le_wallOld wallOld_le_wallMiddle)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

/-- **Among collared bordisms the step of Morse points includes locally in its middle.** -/
theorem isLocal_wallMorseStep_le_wallMiddle (n k : ℕ) :
    IsLocal (Sub.homOfLE (wallMorseStep_le_wallMiddle (n := n) (k := k) (C := collarSub n))) :=
  Relative.isLocal_wallMorseStep_le_wallMiddle (isLocal_wallMorseStep_le n k)
    (isLocal_wallMorseData n k)

/-- **Among collared bordisms the step of births includes locally in the class after it.** -/
theorem isLocal_wallBirthStep_le_wallOld {j : ℕ} (p : Fin (j + 2)) :
    IsLocal (Sub.homOfLE (wallBirthStep_le_wallOld p (C := collarSub (j + 1)))) :=
  Relative.isLocal_wallBirthStep_le_wallOld (isHereditary_collarSub 0)
    (keepsCentresOnWall_collarSub (j + 1)) (isLocal_wallBirthSub_inter_le p)
    (isLocal_wallBirthData p)

variable {n k : ℕ} {S : SSet.{0}}
  (φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ fieldBord (labelType (n + 1)))
  (R : DimensionOne.SimplexReading S (WallFramingSpace k n))

/-- **The middle of the step along the wall is attached by the cell among collared bordisms.** -/
theorem exists_attached_wallMiddle (hk : k ≤ n + 1)
    (hread : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l) (s : Canon.TopologicalSimplex l.unop.len),
      ∃ (p : (cellFamily φ u).family.total) (c : Coord (n + 1) → Bordism.Ambient (n + 1)),
        p.1.2 = s ∧ p.1.1.1 0 = 0 ∧
          IsFrameChart (fibre (cellFamily φ u).family.total p.1.2) p.1.1
            (value (cellFamily φ u) p).1 c ∧
          fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
          (criticalData c (value (cellFamily φ u) p).2).IsMorse k ∧
          (criticalData c (value (cellFamily φ u) p).2).framingRows k = (R.read u s).1)
    (hφ : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l),
        (wallMorseStep n k (collarSub n)).Mem ((φ.app d).app l z))
    (hR : Canon.IsWeakEquivalence (Sites.readingMap R))
    (Φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶
      (wallMiddle n k (collarSub n)).toDiagram)
    (hΦ : Φ ≫ (wallMiddle n k (collarSub n)).ι = φ) :
    ∃ (P : Local.Diagram (n + 1))
      (w₀ : (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⋙ tensorRight S ⟶
        (wallOld n k (collarSub n)).toDiagram)
      (a : (wallOld n k (collarSub n)).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ P)
      (e : P ⟶ (wallMiddle n k (collarSub n)).toDiagram),
      IsPushout w₀
          (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S)) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE wallOld_le_wallMiddle ∧ c ≫ e = Φ :=
  Relative.exists_attached_wallMiddle hk (keepsCentresOnWall_collarSub n)
    (hasWallSplit_collarSub n) φ R hread hφ hR
    (fun _ t ↦ Transfer.isWeakEquivalence_wallSlotReading hk t)
    (isLocal_wallMorseStep_le_wallMiddle n k) Φ hΦ

end CobordismProgram.Collar
