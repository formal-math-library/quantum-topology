/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PageRow
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.CutFree
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FlipRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels

/-!
# The row at the start of a turned book

In a turned cut book the stage after the first turns is the row of the front page.  If that row is
labelled, its degrees are the degrees of a row, and its rim
has the degree one but on its last side, so the runs through the flips of the book start from it.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.IsRowLabelledAt.isEdgeDegree`: the degrees of a row.
* `DefectTQFT.SurgeryHQFT.OpenBook.IsRowLabelledAt.rimDegree_pageEdge`: the rim.
* `FieldTheoryResults.CutBook.middleDegree_turned`: the first stage in the middle of a turned book.
-/

open Function

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages BookPage

variable {n : ℕ} {G : Type w'} [Group G] {w : List (Fin (n - 1) × Bool)}
  {η : PathDegree (punctured n) G} {t d : Fin n → G}

namespace IsRowLabelledAt

variable (h : IsRowLabelledAt w η t d)

include h

/-- **The degrees of a labelled row are degrees of a row.** -/
theorem isEdgeDegree : IsEdgeDegree d id (pageEdge w η) :=
  ⟨fun x => pageEdge_trans x 0 1 2, fun _ _ _ _ _ _ => pageEdge_congr, h.lower, h.upper⟩

/-- **The rim of a labelled row** has the degree one but on its last side. -/
theorem rimDegree_pageEdge {p : Fin 6} (hp : p ≠ 5) :
    FieldTheoryResults.BookStages.rimDegree (rimOf (pageEdge w η)) p = 1 := by
  rw [h.rimOf_eq]
  fin_cases p <;> first | rfl | exact absurd rfl hp

end IsRowLabelledAt

end DefectTQFT.SurgeryHQFT.OpenBook

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {R : Set (page n)} {d : C(page n, ℝ)}
  {S : Set (Fin (turnedLayering w).size)} {G : Type w'} [Group G]
  (ρ : PathDegree (CutBook w R) G)
  (hg : (turnedLayering w).IsCutMap S (turnedBook w) (cutBookMap w R d (bookSchedule w).isotopy))

/-- **The first stage in the middle of a turned book is the row of the front page.** -/
theorem middleDegree_turned :
    (fun y => middleDegree (turnFlips w) ((bookSchedule w).exists_tri_eq (Nat.zero_le _))
        (bookHomeomorph w) (bookHomeomorph_apply w)
        (fun p => (Model.pageMonodromy_mem_innerPage_iff w _).trans
          ((bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff 1 p))
        (isBookMap_turnedBook w) hg
        (ρ.comap (squeezedIncl w R d (bookSchedule w).isotopy)) 0 (number n y)) =
      pageEdge w (ρ.comap (pageFront w R)) :=
  funext fun x => funext₂ fun a b => stageDegree_row ρ hg x a b

end FieldTheoryResults.CutBook

end
