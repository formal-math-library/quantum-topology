/-
Colourings of planar codes are invariants of Reidemeister equivalence.
-/
import Canon.Bridge.Proofs.Montesinos.Triangle

/-!
# Colourings and shadow sums are invariant

Reidemeister equivalent codes have transfers of colourings: a natural bijection that keeps the
subgroup of the colours and every shadow sum.

## Main results

* `Canon.UnorientedDiagram.ReidemeisterEquiv.nonempty_colouringTransfer`
-/

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- A single move keeps colourings and their sums. -/
theorem ReidemeisterStep.nonempty_colouringTransfer (h : D.ReidemeisterStep D') :
    Nonempty (ColouringTransfer D D') := by
  obtain ⟨D₁, D₂, h₁, h₂, p₁, p₂, hstep⟩ := h
  obtain ⟨T₁⟩ := h₁.nonempty_colouringTransfer
  obtain ⟨T₂⟩ := h₂.nonempty_colouringTransfer
  have key : ∀ {E E' : UnorientedDiagram}, E.IsPlanar →
      (E.IsReidemeisterOne E' ∨ E.IsReidemeisterTwo E' ∨ E.IsReidemeisterThree E') →
      Nonempty (ColouringTransfer E E') := by
    intro E E' hE h
    rcases h with h | h | h
    exacts [h.nonempty_colouringTransfer hE, h.nonempty_colouringTransfer hE,
      h.nonempty_colouringTransfer hE]
  rcases hstep with h | h
  · obtain ⟨T⟩ := key p₁ h
    exact ⟨(T₁.trans T).trans T₂.symm⟩
  · obtain ⟨T⟩ := key p₂ h
    exact ⟨(T₁.trans T.symm).trans T₂.symm⟩

/-- Reidemeister equivalent codes have transfers of colourings. -/
theorem ReidemeisterEquiv.nonempty_colouringTransfer (h : D.ReidemeisterEquiv D') :
    Nonempty (ColouringTransfer D D') := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    exacts [h.nonempty_colouringTransfer, h.nonempty_colouringTransfer]
  | refl a => exact ⟨.refl a⟩
  | symm a b _ ih => exact ih.map ColouringTransfer.symm
  | trans a b c _ _ ih ih' =>
    obtain ⟨T⟩ := ih
    obtain ⟨T'⟩ := ih'
    exact ⟨T.trans T'⟩

end Canon.UnorientedDiagram
