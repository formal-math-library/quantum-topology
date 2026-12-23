/-
Standard closed sentences scan to bouquets.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked

/-!
# Standard closed sentences scan to bouquets

The scan of a row of handles puts a pair of the colour of its circle in front for each handle, and
that of a component adds a colour.  So a standard closed sentence scans from the state without
colours to the bouquet of its list.

## Main results

* `Push.scanPath_handles`, `Push.scanPath_closedComponent`, `Push.scanPath_closedStandard`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.RigidityLaw)

/-- A row of handles puts as many pairs of the colour of its circle in front. -/
theorem scanPath_handles (q : ℕ) : ∀ (g : ℕ) (ps : List (Fin (q + 1) × Fin (q + 1))),
    scanPath ((ribbonReading D h).layers (toLayered (handles.{u} g)) [])
        (⟨q + 1, (0, PUnit.unit), ps⟩ : State.{u} [PUnit.unit]) =
      ⟨q + 1, (0, PUnit.unit), loops q g ++ ps⟩
  | 0, _ => rfl
  | g + 1, ps => by
    refine (scanPath_append _ _ _).trans ?_
    rw [scanPath_handles q g ps]
    rfl

/-- A component adds a colour with its pairs. -/
theorem scanPath_closedComponent (g : ℕ) (t : State.{u} []) :
    scanPath ((ribbonReading D h).layers (toLayered (closedComponentSentence.{u} g)) []) t =
      ⟨t.count + 1, PUnit.unit,
        loops t.count g ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ := by
  refine (scanPath_append _ _ _).trans ?_
  have e : scanPath ((ribbonReading D h).layers
      (toLayered ((RibbonGen₁.e : BinarySentence RibbonGen₁.{u} RibbonGen₁.A .unit).comp
        (handles g))) []) t =
      ⟨t.count + 1, (0, PUnit.unit),
        loops t.count g ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ := by
    refine (scanPath_append _ _ _).trans ?_
    exact scanPath_handles D h t.count g _
  exact (congrArg (scanPath _) e).trans rfl

/-- A standard closed sentence scans to the bouquet of its list. -/
theorem scanPath_closedStandard : ∀ hs : List ℕ,
    scanPath ((ribbonReading D h).layers (toLayered (closedStandard.{u} hs)) [])
        (⟨0, PUnit.unit, []⟩ : State.{u} []) = bouquet hs
  | [] => rfl
  | g :: hs => by
    refine (scanPath_append _ _ _).trans ?_
    rw [scanPath_closedStandard hs]
    exact scanPath_closedComponent D h g _

end BordismPresentation.Push
