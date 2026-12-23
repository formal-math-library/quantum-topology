import Canon.CobordismGeneral.Values.Proofs.Reverse.Fields
import Canon.CobordismGeneral.Values.Proofs.Reverse.Subdiagrams
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Forget
import Canon.CobordismProgram.Noncompact
import Canon.CobordismProgram.Noncompact.Proofs.Classes

/-!
# The noncompact part read with the last time reversed

The reflection of the last time, with the last vector of the reflected frame negated back, makes
the standard point a positively framed one again.

## Main definitions

* `CobordismProgram.Noncompact.frameFlip`: the reflection with the last vector negated back.

## Main results

* `CobordismProgram.Noncompact.isIso_frameFlip`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord CobordismLow
open CobordismGeneral.Values (reverseFamily
  revIndex
  flipVector isAdmissible_flipVector timeReversal timeReversalIso map_reflectTimes_frameType)
open CobordismLow.Opens (fieldBord fieldBordMap)

noncomputable section

namespace CobordismProgram.Noncompact

/-- Negating the last vector of frames. -/
def flipLastVector : fieldBord (frameType 2 2) ⟶ fieldBord (frameType 2 2) :=
  fieldBordMap (flipVector 1) (isAdmissible_flipVector 1)

/-- Negating twice gives back the frames. -/
theorem flipLastVector_flipLastVector : flipLastVector ≫ flipLastVector = 𝟙 _ := by
  ext d L σ
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ funext fun j ↦ ?_
  show CobordismGeneral.Values.timeSign (1 : Fin 2) j •
      (CobordismGeneral.Values.timeSign (1 : Fin 2) j • (Opens.value
        (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) ⟨p, hp'⟩ j)) =
    Opens.value (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) ⟨p, hp'⟩ j
  rw [smul_smul, CobordismGeneral.Values.timeSign_mul_self, one_smul]

/-- Negating the last vector is invertible. -/
theorem isIso_flipLastVector : IsIso flipLastVector :=
  ⟨⟨flipLastVector, flipLastVector_flipLastVector, flipLastVector_flipLastVector⟩⟩

/-- **The reflection of the last time, with the last vector of the frames negated back.** -/
def frameFlip : fieldBord (frameType 2 2) ⟶ revIndex (1 : Fin 2) ⋙ fieldBord (frameType 2 2) :=
  timeReversal 1 ≫ Functor.whiskerLeft (revIndex 1) flipLastVector

/-- The reflection is invertible. -/
theorem isIso_frameFlip : IsIso frameFlip := by
  have := isIso_flipLastVector
  have : IsIso (timeReversal (1 : Fin 2) (D := frameType 2 2)) :=
    (timeReversalIso 1 (map_reflectTimes_frameType 1 2)).isIso_hom
  exact IsIso.comp_isIso

end CobordismProgram.Noncompact

end
