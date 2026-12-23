/-
Open gluing maps are determined by the composites of surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.StrandsLeft

/-!
# Open gluing maps from composites

A structure `BorderedNodalSurface.OpenGluing` lists several laws.  All of them follow from the
first: two surfaces are glued by nodes, and then unstable discs are contracted.

## Main results

* `ofStable`: gluing maps that send two surfaces to their composite.
-/

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface

variable {Λ : Type*}

/-- **The laws of open gluing maps follow from the first**: maps that send two surfaces to their
composite are open gluing maps. -/
def ofStable (glue : ∀ {α β γ : OpenClosedBoundary Λ}, Moduli α β → Moduli β γ → Moduli α γ)
    (h : ∀ {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
      (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ), IsStableGluing S T U →
        glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U) : OpenGluing Λ where
  glue := glue
  glue_stable := h
  glue_mk S T U hU := h S T U (isStableGluing_of_isGluing hU)
  glue_identity_right x T hT := by
    induction x using Quot.ind with
    | mk S => exact h S T S (isStableGluing_of_isIdentity_right hT)
  glue_identity_left T y hT := by
    induction y using Quot.ind with
    | mk S => exact h T S S (isStableGluing_of_isIdentity_left hT)
  glue_selfGluing_right S T U _ _ _ hT hU := h S T U (isStableGluing_of_isSelfGluing_right hT hU)
  glue_selfGluing_left D T U _ _ _ hD hU := h D T U (isStableGluing_of_isSelfGluing_left hD hU)
  glue_forgetting_right S T U _ _ hT hU := h S T U (isStableGluing_of_isForgetting_right hT hU)
  glue_forgetting_left D T U _ _ hD hU := h D T U (isStableGluing_of_isForgetting_left hD hU)

end ComplementaryLemmas.GluingStage
