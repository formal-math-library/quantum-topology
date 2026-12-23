import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes

/-!
# The filtration of the framed bordisms by index

The labelled bordisms with a framed function as last time are filtered by the kinds of critical
points that occur: none, minima, saddles, births of indices zero and one, maxima, births of
indices one and two.

## Main definitions

* `CobordismLow.DimensionTwo.Generation.noCriticalSub`, `minimumSub`, `saddleSub`, `birthSub`,
  `maximumSub`: the steps; the last is `Framed.framedSub`.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow.DimensionTwo.Generation

open Framed

/-- No critical points. -/
abbrev noCriticalSub : Local.Sub (Opens.fieldBord labelType) := criticalSub fun _ ↦ False

/-- Critical points are minima. -/
abbrev minimumSub : Local.Sub (Opens.fieldBord labelType) := criticalSub CriticalData.IsMinimum

/-- Critical points are minima or saddles. -/
abbrev saddleSub : Local.Sub (Opens.fieldBord labelType) :=
  criticalSub fun J ↦ J.IsMinimum ∨ J.IsSaddle

/-- Critical points are minima, saddles or births of indices zero and one. -/
abbrev birthSub : Local.Sub (Opens.fieldBord labelType) :=
  criticalSub fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne

/-- Critical points are those of framed functions other than births of indices one and two. -/
abbrev maximumSub : Local.Sub (Opens.fieldBord labelType) :=
  criticalSub fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum

/-- Bordisms without critical points have only minima. -/
theorem noCriticalSub_le : noCriticalSub ≤ minimumSub :=
  criticalSub_mono fun _ ↦ False.elim

/-- Minima are allowed among saddles. -/
theorem minimumSub_le : minimumSub ≤ saddleSub :=
  criticalSub_mono fun _ ↦ Or.inl

/-- Saddles are allowed among births of indices zero and one. -/
theorem saddleSub_le : saddleSub ≤ birthSub :=
  criticalSub_mono fun _ h ↦ h.imp_right Or.inl

/-- Births of indices zero and one are allowed among maxima. -/
theorem birthSub_le : birthSub ≤ maximumSub :=
  criticalSub_mono fun _ h ↦ h.imp_right fun h' ↦ h'.imp_right Or.inl

/-- All these critical points are framed. -/
theorem maximumSub_le : maximumSub ≤ framedSub :=
  criticalSub_mono fun _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))

end CobordismLow.DimensionTwo.Generation
