/-
Smoothing several crossings of a diagram, one after the other.
-/
import Canon.Lemmas.Diagram.PartialStates

/-!
# Resolving some crossings

A partial state prescribes a smoothing at some crossings of a diagram.  Smoothing these one at a
time gives diagrams on the other crossings, with the circles and the behaviour that the states
extending the partial one have in the diagram.

## Main definitions

* `Diagram.PD.IsResolution E s R`: smoothing the crossings that `s` prescribes leads from `E` to
  `R`.

## Main results

* `Diagram.PD.exists_isResolution`: there is such a diagram.
* `Diagram.PD.IsResolution.exists_kept`: its crossings and the circles of its states.
-/

namespace Diagram

namespace PD

/-- Smoothing one after the other the crossings at which `s` prescribes a smoothing, as it
prescribes, leads from `E` to `R`. -/
inductive IsResolution : ∀ E : PD, (E.Crossing → Option Bool) → PD → Prop
  /-- Nothing is left to smooth. -/
  | done (E : PD) : IsResolution E (fun _ => none) E
  /-- One crossing is smoothed, then the rest. -/
  | step {E : PD} {s : E.Crossing → Option Bool} (c : E.Crossing) (b : Bool) {R : PD}
      (hc : s c = some b) (h : IsResolution (E.resolve c b) (fun x => s (skip c x)) R) :
      IsResolution E s R

/-- **Every partial state has a resolution.** -/
theorem exists_isResolution (E : PD) (s : E.Crossing → Option Bool) :
    ∃ R, IsResolution E s R := by
  induction hn : E.numCrossings generalizing E with
  | zero =>
    refine ⟨E, ?_⟩
    rw [show s = fun _ => none from funext fun c => (Fin.cast hn c).elim0]
    exact .done E
  | succ n ih =>
    by_cases h : ∃ c b, s c = some b
    · obtain ⟨c, b, hc⟩ := h
      obtain ⟨R, hR⟩ := ih (E.resolve c b) (fun x => s (skip c x))
        (show E.numCrossings - 1 = n by omega)
      exact ⟨R, .step c b hc hR⟩
    · refine ⟨E, ?_⟩
      rw [show s = fun _ => none from funext fun c => Option.eq_none_iff_forall_ne_some.2
        fun b hb => h ⟨c, b, hb⟩]
      exact .done E

/-- **The crossings and the circles of a resolution**: its crossings are those without a
prescribed smoothing, and a state that extends the prescription has in the resolution as many
circles and behaves at these crossings as it does in the diagram. -/
theorem IsResolution.exists_kept {E R : PD} {s : E.Crossing → Option Bool}
    (h : IsResolution E s R) :
    ∃ e : R.Crossing → E.Crossing, Function.Injective e ∧ Set.range e = {c | s c = none} ∧
      ∀ t : E.State, (∀ c b, s c = some b → t c = b) →
        Fintype.card (R.Circle (t ∘ e)) = Fintype.card (E.Circle t) ∧
          ∀ j, R.IsSelfMeet (t ∘ e) j ↔ E.IsSelfMeet t (e j) := by
  induction h with
  | done E =>
    exact ⟨id, Function.injective_id, by simp, fun t _ => ⟨rfl, fun j => Iff.rfl⟩⟩
  | @step E s c b R hc h ih =>
    obtain ⟨e, he, hr, hcirc⟩ := ih
    refine ⟨fun j => skip c (e j), (skip_injective c).comp he, ?_, fun t ht => ?_⟩
    · ext d
      constructor
      · rintro ⟨j, rfl⟩
        exact (hr ▸ Set.mem_range_self j : e j ∈ {x | s (skip c x) = none})
      · intro hd
        have hne : d ≠ c := fun e' => by
          have hd' : s d = none := hd
          rw [e', hc] at hd'
          cases hd'
        obtain ⟨j, hj⟩ : unskip c d hne ∈ Set.range e := by
          rw [hr]
          show s (skip c (unskip c d hne)) = none
          rw [skip_unskip]
          exact hd
        exact ⟨j, by simp only [hj, skip_unskip]⟩
    · obtain ⟨h1, h2⟩ := hcirc (fun x => t (skip c x)) fun x b' hx => ht _ _ hx
      obtain rfl : t c = b := ht c b hc
      exact ⟨h1.trans (card_circle_resolve E t c),
        fun j => (h2 j).trans (isSelfMeet_resolve_iff E t c (e j))⟩

end PD

end Diagram
