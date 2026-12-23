/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookChoices
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowRatio

/-!
# The shears of a book with the plans of its windows

The shears of a book can be taken with the rows of the plans of its windows.  Then the lines of
the legs are planned, so one large ratio serves them, and for every slack the parameters of the
moves exist.

## Main results

* `Cell.exists_bookShears`: shears with the rows of the plans.
* `Cell.BookShears.hasPlannedLines`: their lines are planned.
* `Cell.exists_bookChoices`: shears, plans and, for every slack, the parameters.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookSchedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **Only the away legs of a window may start away from the viewer.** -/
theorem IsBookPlan.hasFrontStart {k : Fin (bookFlips w).length} {P : WindowPlan}
    (h : IsBookPlan w k P) {j : Fin 4} (hj : ¬IsAwayLeg w (k, j)) :
    HasFrontStart (windowDepthForm (bookSchedule w) k) (windowAcrossForm (bookSchedule w) k)
      P.index P.back j := by
  cases h with
  | @rest s b hk hf =>
    simp only [windowDepthForm, windowAcrossForm, corners_restWindow hk hf]
    exact hasFrontStart_rest s b j
  | @letter u v a i hW hk =>
    simp only [windowDepthForm, windowAcrossForm, corners_letterWindow hW hk]
    exact hasFrontStart_window a.1 _ a.2 j
      ⟨fun e => hj ⟨u, a, v, i, hW, hk, Or.inl e⟩, fun e => hj ⟨u, a, v, i, hW, hk, Or.inr e⟩⟩

/-- **Shears with the rows of the plans of the windows exist.** -/
theorem exists_bookShears (w : List (Fin (n - 1) × Bool)) :
    ∃ (s : BookShears w) (P : Fin (bookFlips w).length → WindowPlan), ∀ k,
      IsBookPlan w k (P k) ∧ s.index k = (P k).index ∧ s.back k = (P k).back := by
  choose P hP using fun k => exists_isBookPlan (w := w) k
  choose g ν hν hrows using fun k => exists_windowGains (bookSchedule w) (hP k).isTabled
  exact ⟨⟨fun k => (P k).index, fun k => (P k).back, g, ν, fun k => (hP k).isTabled,
    fun k => (hP k).hasFramingRules, fun k _ => (hP k).hasFrontStart, hν, hrows⟩, P, fun k => ⟨hP k, rfl, rfl⟩⟩

/-- **Shears with the rows of a plan give the lines of their window the plan.** -/
theorem BookShears.hasPlannedLines (s : BookShears w) {k : Fin (bookFlips w).length}
    {P : WindowPlan} (h : IsBookPlan w k P) (hi : s.index k = P.index) (hb : s.back k = P.back) :
    HasPlannedLines (s.forms k) (s.line k) P := by
  refine h.hasPlannedLines (s.rowFactor_pos k) ?_
  rw [← hi, ← hb]
  exact s.rows k

/-- **The parameters of a book exist for every slack**, with one choice of shears and plans. -/
theorem exists_bookChoices (w : List (Fin (n - 1) × Bool)) :
    ∃ (s : BookShears w) (P : Fin (bookFlips w).length → WindowPlan),
      (∀ k, IsBookPlan w k (P k) ∧ HasPlannedLines (s.forms k) (s.line k) (P k)) ∧
        ∀ slack : ℝ, 0 < slack → Nonempty (BookChoices s slack) := by
  obtain ⟨s, P, h⟩ := exists_bookShears w
  have hlines := fun k => s.hasPlannedLines (h k).1 (h k).2.1 (h k).2.2
  exact ⟨s, P, fun k => ⟨(h k).1, hlines k⟩,
    fun slack hslack => nonempty_bookChoices s hslack fun k => (hlines k).exists_ratio⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
