/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.RowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDegrees

/-!
# The degrees of a labelled row of the page

A degree of paths of the plane without the slots gives degrees of the sides of the row of
triangles.  On a row with labels they are the degrees of a row of a page, with the slots as
labels, with the legs given and one on the rim but the last side.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.pageEdge`: the degrees of the sides of the row.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.tri_edgeCurve_eq`: one curve at a common side.
* `IsRowLabelledAt.isRow`, `IsRowLabelledAt.legs_eq`, `IsRowLabelledAt.rimOf_eq`.
-/

open Set

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages BookPage

variable {n : ℕ} {G : Type w'} [Group G]

/-- **A side that is no slit is one curve** in all triangles of a stage at it: their points have
equal weights, and none of them is inside a slit. -/
theorem tri_edgeCurve_eq (w : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : k ≤ (bookFlips w).length)
    {i i' : Fin (4 * (n + 1))} {a b a' b' : Fin 3}
    (ha : (after (rowTable n) ((bookFlips w).take k) i).1 a =
      (after (rowTable n) ((bookFlips w).take k) i').1 a')
    (hb : (after (rowTable n) ((bookFlips w).take k) i).1 b =
      (after (rowTable n) ((bookFlips w).take k) i').1 b')
    (hne : ∀ j, s((after (rowTable n) ((bookFlips w).take k) i).1 a,
        (after (rowTable n) ((bookFlips w).take k) i).1 b) ≠
      s(Model.Vertex.leftEnd j, Model.Vertex.rightEnd j)) (s : unitInterval) :
    (bookSchedule w).tri k i (edgeCurve a b s) =
      (bookSchedule w).tri k i' (edgeCurve a' b' s) := by
  classical
  generalize bookSchedule w = hr
  apply ((hr.isFixedIsotopy_motion k).bijective 1).1
  dsimp only
  rw [hr.motion_tri hk, hr.motion_tri hk, Model.stage_eq_iff]
  refine ⟨funext fun u => by simp only [weight_edgeCurve, ha, hb], fun j ⟨_, hl, hr'⟩ => ?_⟩
  have hends : ∀ {u : Model.Vertex n},
      Model.weight (fun l => anticlockwise (after (rowTable n) ((bookFlips w).take k) l)) i
          (stdSimplex.map (turnover (after (rowTable n) ((bookFlips w).take k) i).2)
            (edgeCurve a b s)) u ≠ 0 →
        (after (rowTable n) ((bookFlips w).take k) i).1 a = u ∨
          (after (rowTable n) ((bookFlips w).take k) i).1 b = u := fun {u} h => by
    by_contra! h'
    simp [weight_edgeCurve, h'.1, h'.2] at h
  exfalso
  rcases hends hl with h₁ | h₁ <;> rcases hends hr' with h₂ | h₂
  exacts [absurd (h₁.symm.trans h₂) (by simp), hne j (by rw [h₁, h₂]),
    hne j (by rw [h₁, h₂, Sym2.eq_swap]), absurd (h₁.symm.trans h₂) (by simp)]

/-- The degrees of the sides of the row in the plane without the slots. -/
def pageEdge (w : List (Fin (n - 1) × Bool)) (η : PathDegree (punctured n) G) (x : Index n)
    (a b : Fin 3) : G :=
  η.deg (rowPath w x a b)

variable {w : List (Fin (n - 1) × Bool)} {η : PathDegree (punctured n) G}

/-- The degrees multiply round a triangle of the row. -/
theorem pageEdge_trans (x : Index n) (a b c : Fin 3) :
    pageEdge w η x a c = pageEdge w η x a b * pageEdge w η x b c := by
  simp only [pageEdge, rowPath]
  rw [← η.deg_trans, ← Path.map_trans]
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  exact η.deg_congr
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨fun q => (⟨(bookSchedule w).tri 0 (number n x)
      q, page_subset_punctured (Subtype.prop _)⟩ : punctured n), by fun_prop⟩)

/-- A common side of two triangles of the row that is no slit has one degree. -/
theorem pageEdge_congr {x x' : Index n} {a b a' b' : Fin 3} (ha : corner x a = corner x' a')
    (hb : corner x b = corner x' b')
    (hne : ∀ j, s(corner x a, corner x b) ≠ s(Model.Vertex.leftEnd j, Model.Vertex.rightEnd j)) :
    pageEdge w η x a b = pageEdge w η x' a' b' :=
  η.deg_eq_of_apply_eq _ _ fun s => Subtype.ext <| congrArg (fun p : page n => (p : ℂ))
    (tri_edgeCurve_eq w (Nat.zero_le _) (by simpa [after_nil, corner] using ha)
      (by simpa [after_nil, corner] using hb) (by simpa [after_nil, corner] using hne) s)

namespace IsRowLabelledAt

variable {t d : Fin n → G} (h : IsRowLabelledAt w η t d)

include h

/-- **The degrees of a labelled row are those of a row of a page.** -/
theorem isRow : IsRow d (rimOf (pageEdge w η)) (rowOf id (pageEdge w η)) :=
  isRow_rowOf ⟨fun x => pageEdge_trans x 0 1 2, fun _ _ _ _ _ _ => pageEdge_congr, h.lower,
    h.upper⟩

/-- **The legs have their labels.** -/
theorem legs_eq : legs (rowOf id (pageEdge w η)).blocks = List.ofFn fun k => (t k, k) := by
  simp only [legs, rowOf, List.map_ofFn]
  exact congrArg _ (funext fun k => Prod.ext (h.leg k) rfl)

/-- **The rim has the degree one** but on its last side. -/
theorem rimOf_eq : rimOf (pageEdge w η) =
    { bv := 1, vw := 1, bw := 1, wt := 1, bg := 1, gf := 1,
      ft := (rimOf (pageEdge w η)).ft, gt := (rimOf (pageEdge w η)).ft } := by
  have hbv : (rimOf (pageEdge w η)).bv = 1 := (h.rim 2 (by decide))
  have hvw : (rimOf (pageEdge w η)).vw = 1 := (h.rim 1 (by decide))
  have hgf : (rimOf (pageEdge w η)).gf = 1 := (h.rim 4 (by decide))
  have hwt : (rimOf (pageEdge w η)).wt = 1 := (h.rim 0 (by decide))
  have hbg : (rimOf (pageEdge w η)).bg = 1 := (h.rim 3 (by decide))
  have hgt : (rimOf (pageEdge w η)).gt =
      (rimOf (pageEdge w η)).gf * (rimOf (pageEdge w η)).ft := pageEdge_trans _ 0 1 2
  have hbw : (rimOf (pageEdge w η)).bw =
      (rimOf (pageEdge w η)).bv * (rimOf (pageEdge w η)).vw := pageEdge_trans _ 0 1 2
  rw [hgf, one_mul] at hgt
  rw [hbv, hvw, one_mul] at hbw
  cases hr : rimOf (pageEdge w η)
  simp_all

end IsRowLabelledAt

end DefectTQFT.SurgeryHQFT.OpenBook

end
