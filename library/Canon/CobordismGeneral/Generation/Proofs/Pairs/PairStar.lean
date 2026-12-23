import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightChart
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairCylinder

/-!
# The moving long boxes are stars

The last vector of the framings of the models is orthogonal to the others, so off the boundary the
moving long boxes are families of straight births in the star part of their step.  The long box
itself is off the boundary, so it moves in one allowed part of the step.

## Main results

* `CobordismGeneral.Generation.bendFamilies_mem_starPart`, `bendFamilies_mem_birthStepSub`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep Sub boundary)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

variable {j k : ℕ} (hk : k + 1 ≤ j + 2)

/-- The last vector of a framing of the models is orthogonal to the others. -/
theorem pairFraming_orthogonal (B : FramingSpace (k + 1) (j + 2) × unitInterval) (a : Fin k) :
    (cylinderFraming (pairFraming j k) B).1 a.castSucc ⬝ᵥ
      (cylinderFraming (pairFraming j k) B).1 (Fin.last k) = 0 := by
  change (orthLast B.1).1 a.castSucc ⬝ᵥ (orthLast B.1).1 (Fin.last k) = 0
  rw [orthLast_castSucc]
  exact orthLast_dotProduct B.1 a

/-- **Off the boundary the moving long boxes are stars.** -/
theorem bendFamilies_mem_starPart (d : Local.Index (j + 2)) {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))) ⋙ tensorRight Δ[1]).obj d).obj l)
    (hz : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    ((bendFamilies j k hk).app d).app l z ∈ (starPart (⟨k, hk⟩ : Fin (j + 2))
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d).obj l := by
  show (((bendFamilies j k hk).app d).app l z :
    StructuredFamily (fieldStructure (labelType (j + 2))) _ _ l.unop) ∈ _
  rw [bendFamilies_eq_family hk z hz]
  exact StraightData.family_mem_starPart (p := (⟨k, hk⟩ : Fin (j + 2)))
    (longStraight (pairFraming j k) k.succ_pos hk z.1.1 hz) (bendParam z)
    fun _ b ↦ pairFraming_orthogonal _ b

/-- **The moving long box is one allowed part of the step.** -/
theorem bendFamilies_mem_birthStepSub
    (hΦ : Tower.IsPartProperty (birthFormPart (n := j + 1) (⟨k, hk⟩ : Fin (j + 2))
      fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k))
    {l : SimplexCategoryᵒᵖ}
    (u : (framingSimplices (k + 1) (j + 2)).obj l) (t : (Δ[1] : SSet.{0}).obj l) :
    (birthStepSub k hΦ birthFormPart_mono).Mem (((bendFamilies j k hk).app _).app l
      ((𝟙 (Local.Index.mk 1 (cubeIndex (j + 2))), u), t)) :=
  (starPart_sup_middle (p := (⟨k, hk⟩ : Fin (j + 2)))
    (d := Local.Index.mk 1 (cubeIndex (j + 2))) (fun _ h ↦ h.1) hΦ).le l
    (Or.inl (bendFamilies_mem_starPart hk _ _
      ((notMem_boundary_iff _).2 ⟨fun _ ↦ Fin.succ_ne_zero _, fun _ ↦ ⟨rfl, rfl⟩⟩)))

end CobordismGeneral.Generation
