import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Slope
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration

/-!
# The slope conditions of the steps cost nothing

A class of critical data which does not read the slope includes locally the one in which a slope
condition of a step is asked as well: that condition is convex and can be met.

## Main results

* `CobordismLow.DimensionTwo.Framed.isLocal_saddleStepSlope`, `isLocal_birthStepSlope`,
  `isLocal_secondStepSlope`: the three steps.
-/

open Set
open CobordismLow.DimensionTwo.Generation (saddleSub birthSub)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

/-- A convex condition on the slope which can be met costs nothing in a class which reads no
slope. -/
theorem isLocal_criticalSub_and {Q R : CriticalData → Prop} (hQ : ∀ J, Q J → J.IsFramed)
    (hopen : IsOpenCondition fun J ↦ Q J ∧ R J)
    (hfree : ∀ z s, Q (ofJet (withSlope z s)) ↔ Q (ofJet z))
    (hconv : ∀ z, Convex ℝ {s | R (ofJet (withSlope z s))})
    (hne : ∀ z, ∃ s, R (ofJet (withSlope z s))) :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono fun J (h : Q J ∧ R J) ↦ h.1)) := by
  have hconvQ : ∀ z, Convex ℝ {s | Q (ofJet (withSlope z s))} := fun z ↦ by
    simp only [hfree]
    exact fun _ hs _ _ _ _ _ _ _ ↦ hs
  exact isLocal_criticalSub_slope (fun _ h ↦ h.1) hQ hopen hconvQ
    (fun z ↦ (hconvQ z).inter (hconv z))
    fun z hz ↦ (hne z).imp fun s hs ↦ ⟨(hfree z s).2 hz, hs⟩

/-- The bordisms with saddles of cone slope include locally in those with saddles. -/
theorem isLocal_saddleStepSlope :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono fun J
      (h : (J.IsMinimum ∨ J.IsSaddle) ∧ J.IsSaddleStepSlope) ↦ h.1 :
        criticalSub (fun J ↦ (J.IsMinimum ∨ J.IsSaddle) ∧ J.IsSaddleStepSlope) ≤ saddleSub)) :=
  isLocal_criticalSub_and (fun _ h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)) isOpenCondition_saddleStep
    (fun _ _ ↦ Iff.rfl) convex_saddleStepSlope exists_saddleStepSlope

/-- The bordisms with births of indices zero and one of cone slope include locally in those with
such births. -/
theorem isLocal_birthStepSlope :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono fun J
      (h : (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope) ↦ h.1 :
        criticalSub (fun J ↦ (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope) ≤
          birthSub)) :=
  isLocal_criticalSub_and
    (fun _ h ↦ by
      rcases h with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inl h)))])
    isOpenCondition_birthStep (fun _ _ ↦ Iff.rfl) convex_birthStepSlope exists_birthStepSlope

/-- The bordisms with births of indices one and two of fold slope include locally in all framed
ones. -/
theorem isLocal_secondStepSlope :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono fun J
      (h : J.IsFramed ∧ J.IsSecondStepSlope) ↦ h.1 :
        criticalSub (fun J ↦ J.IsFramed ∧ J.IsSecondStepSlope) ≤ framedSub)) :=
  isLocal_criticalSub_and (fun _ h ↦ h) isOpenCondition_secondStep (fun _ _ ↦ Iff.rfl)
    convex_secondStepSlope exists_secondStepSlope

end CobordismLow.DimensionTwo.Framed
