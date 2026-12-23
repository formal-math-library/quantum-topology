/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDegrees

/-!
# The row of the first stage of an open book

In a row labelled by the presentation the degrees of the first stage are a row of a page with
the labels of the slots on its legs and one on the rim but the last side.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rowEdge`: the degrees of the sides of the row.

## Main results

* `Presentation.isRow_bookRow`: they are a row.
* `Presentation.legs_bookRow`, `Presentation.rimOf_rowEdge`: its legs and its rim.
-/

open Set
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage Stages

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {ρ : PathDegree M G}

/-- The degrees of the sides of the row at the first stage. -/
def rowEdge (ρ : PathDegree M G) (x : Index n) (a b : Fin 3) : G :=
  P.bookDegree hh ρ 0 (number n x) a b

variable (hρ : P.IsRowLabelled ρ t d)

include hρ in
/-- **The degrees of the first stage are those of a row.** -/
theorem isRow_bookRow : IsRow d (rimOf (P.rowEdge hh ρ))
    (rowOf (ReshetikhinTuraev.Component.mk w) (P.rowEdge hh ρ)) := by
  refine isRow_rowOf ⟨fun x => ?_, fun x x' a b a' b' ha hb hne => ?_, fun k => ?_, fun k => ?_⟩
  · exact Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
      (Nat.zero_le _) _ 0 1 2
  · exact P.bookDegree_congr hh ρ (Nat.zero_le _) (by simpa [after_nil, corner] using ha)
      (by simpa [after_nil, corner] using hb) (by simpa [after_nil, corner] using hne)
  · rw [rowEdge, bookDegree_zero, ← hρ.lower k]
    rfl
  · rw [rowEdge, bookDegree_zero, ← hρ.upper k]
    rfl

omit [T2Space M] in
include hρ in
/-- **The legs have the labels of the slots.** -/
theorem legs_bookRow :
    legs (rowOf (ReshetikhinTuraev.Component.mk w) (P.rowEdge hh ρ)).blocks =
      slotRow w t := by
  simp only [legs, rowOf, slotRow, List.map_ofFn]
  exact congrArg _ (funext fun k => by simp [blockOf, rowEdge, bookDegree_zero, hρ.leg])

include hρ in
/-- **The rim has the degree one** but on its last side. -/
theorem rimOf_rowEdge : rimOf (P.rowEdge hh ρ) =
    { bv := 1, vw := 1, bw := 1, wt := 1, bg := 1, gf := 1,
      ft := P.bindingDegree ρ (.inl 5), gt := P.bindingDegree ρ (.inl 5) } := by
  have hR := P.isRow_bookRow hh hρ
  have hbv : (rimOf (P.rowEdge hh ρ)).bv = 1 := by
    rw [← hρ.rim 2 (by decide)]; exact P.bookDegree_zero hh ρ _ _ _
  have hvw : (rimOf (P.rowEdge hh ρ)).vw = 1 := by
    rw [← hρ.rim 1 (by decide)]; exact P.bookDegree_zero hh ρ _ _ _
  have hgf : (rimOf (P.rowEdge hh ρ)).gf = 1 := by
    rw [← hρ.rim 4 (by decide)]; exact P.bookDegree_zero hh ρ _ _ _
  have hft : (rimOf (P.rowEdge hh ρ)).ft = P.bindingDegree ρ (.inl 5) :=
    P.bookDegree_zero hh ρ _ _ _
  have hgt : (rimOf (P.rowEdge hh ρ)).gt =
      (rimOf (P.rowEdge hh ρ)).gf * (rimOf (P.rowEdge hh ρ)).ft :=
    Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
      (Nat.zero_le _) _ 0 1 2
  have hbw := hR.1
  rw [hgf, hft, one_mul] at hgt
  rw [hbv, hvw, one_mul] at hbw
  have hwt : (rimOf (P.rowEdge hh ρ)).wt = 1 := by
    rw [← hρ.rim 0 (by decide)]; exact P.bookDegree_zero hh ρ _ _ _
  have hbg : (rimOf (P.rowEdge hh ρ)).bg = 1 := by
    rw [← hρ.rim 3 (by decide)]; exact P.bookDegree_zero hh ρ _ _ _
  cases hr : rimOf (P.rowEdge hh ρ)
  simp_all

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
