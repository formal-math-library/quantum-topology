/-
A gluing of bordisms turned upside down.
-/
import Canon.Lemmas.Bordism.GluingSwap
import Canon.Lemmas.Bordism.UpsideDown

/-!
# Gluings upside down

When `X` is glued from `W₁` and `W₂`, the bordism `X` upside down is glued from `W₂` and `W₁`
upside down, by the same two maps.

## Main results

* `BordismB.IsGluing.upsideDown`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Gluings turn upside down, the two pieces changing places. -/
theorem upsideDown (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.upsideDown W₁.upsideDown X.upsideDown j₂ j₁ :=
  IsGluing.mk h.continuous_right h.continuous_left h.injective_right h.injective_left
    (by rw [union_comm]; exact h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw) (fun w hw => h.preservesAt_right w hw)
    (fun w hw => h.isLocalDiffeomorphAt_left w hw) (fun w hw => h.preservesAt_left w hw)
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

end BordismB.IsGluing

end
