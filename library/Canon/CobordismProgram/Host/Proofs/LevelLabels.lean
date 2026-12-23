import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedReflection
import Canon.CobordismGeneral.Values.Proofs.StepPath.Corner
import Canon.CobordismProgram.Host.Proofs.LevelFraming

/-!
# Level labels of saddles

The labels of saddles and of their corners are combinations of the vectors of the framing, so in a
level framing they are level.

## Main results

* `CobordismProgram.IsLevelFraming.isLevelLabel_saddleLabel`,
  `CobordismProgram.IsLevelFraming.isLevelLabel_cornerLabel`: the labels are level.
-/

open CobordismGeneral CobordismGeneral.Values CobordismGeneral.Generation

noncomputable section

namespace CobordismProgram

/-- The label of a saddle in a level framing is level. -/
theorem IsLevelFraming.isLevelLabel_saddleLabel {j c : ℕ} {P : Type} [TopologicalSpace P]
    {B : C(P, FramingSpace (c + 2) (j + 3))} (hB : IsLevelFraming B) (w : C(P, Coord 2)) :
    IsLevelLabel (Generation.saddleLabel B w) := fun u p ↦
  ⟨rfl, fun i ↦ by
    simp only [Generation.saddleLabel, ContinuousMap.coe_mk]
    split_ifs <;> simp [planeVector, hB p]⟩

/-- Negating the last vector keeps level framings. -/
theorem isLevelFraming_flipLast {j c : ℕ} {P : Type} [TopologicalSpace P]
    {B : C(P, FramingSpace (c + 2) (j + 3))} (hB : IsLevelFraming B) :
    IsLevelFraming (Generation.flipLast B) := fun p i ↦ by
  simp [Generation.flipLast_apply, hB p]

/-- The label of a corner in a level framing is level. -/
theorem IsLevelFraming.isLevelLabel_cornerLabel {j c : ℕ} {P : Type} [TopologicalSpace P]
    {B : C(P, FramingSpace (c + 2) (j + 3))} (hB : IsLevelFraming B) {w : C(P, Coord 2)}
    (hc : c ≤ j + 1) (μ : C(P, ℝ)) : IsLevelLabel (cornerLabel w B hc μ) := fun u p ↦
  ⟨rfl, fun i ↦ by
    have h := (hB.isLevelLabel_saddleLabel w u p).2 i
    simp only [cornerLabel, ContinuousMap.coe_mk, Function.update_apply]
    split_ifs <;> simp [h, hB p]⟩

end CobordismProgram
