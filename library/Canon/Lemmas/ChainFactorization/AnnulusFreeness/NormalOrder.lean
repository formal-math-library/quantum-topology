/-
Sorting the annuli of a cell to the front.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutSign
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface

/-!
# The normal order of a cell

The items of a cell are sorted stably: annuli in the order of their circles, then everything
else.  This multiplies the chain by the sign with exponent `cutSign`.

* `ChainFactorization.CellList.normalOrder`: the sorted list.
* `ChainFactorization.CellList.chainClass_normalOrder`: the sign of sorting.
-/

universe w u

namespace ChainFactorization.CellList

variable {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- The items sorted by their places in the normal order, stably. -/
def normalOrder (l : CellList α β) : CellList α β :=
  (List.range (β.numClosed + 1)).flatMap fun r => l.filter fun y => decide (cutRank y = r)

/-- The items before a place in the sorted list have the degree below it. -/
theorem degree_sorted_below (l : CellList α β) :
    ∀ r, CellList.degree ((List.range r).flatMap fun i =>
      l.filter fun y => decide (cutRank y = i)) d = degreeBelow d r l := by
  intro r
  induction r with
  | zero => simp [CellList.degree, degreeBelow]
  | succ r ih =>
    have h : ∀ m : CellList α β, degreeBelow d (r + 1) m =
        degreeBelow d r m + CellList.degree (m.filter fun y => decide (cutRank y = r)) d := by
      intro m
      induction m with
      | nil => simp [degreeBelow, CellList.degree]
      | cons x m ih' =>
        rw [degreeBelow_cons, degreeBelow_cons, ih', List.filter_cons]
        rcases lt_trichotomy (cutRank x) r with hx | hx | hx
        · simp only [hx, Nat.lt_succ_of_lt hx, decide_eq_true_eq, hx.ne, if_true, if_false]
          ring
        · simp only [hx, lt_irrefl, Nat.lt_succ_self, decide_true, if_true, if_false,
            CellList.degree, List.map_cons, List.sum_cons]
          ring
        · simp only [hx.not_gt, show ¬cutRank x < r + 1 by omega, decide_eq_true_eq, hx.ne',
            if_false]
          ring
    rw [h, ← ih, List.range_succ, List.flatMap_append]
    simp [CellList.degree]

/-- The sorted list of a list with a first item. -/
theorem normalOrder_cons (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)) (l : CellList α β) :
    ∃ B A : CellList α β, normalOrder l = B ++ A ∧ normalOrder (x :: l) = B ++ x :: A ∧
      B.degree d = degreeBelow d (cutRank x) l := by
  obtain ⟨n, hn⟩ : ∃ n, β.numClosed + 1 = cutRank x + (n + 1) :=
    ⟨β.numClosed - cutRank x, by have := cutRank_le x; omega⟩
  refine ⟨(List.range (cutRank x)).flatMap fun i => l.filter fun y => decide (cutRank y = i),
    (List.range (n + 1)).flatMap fun i => l.filter fun y => decide (cutRank y = cutRank x + i),
    ?_, ?_, degree_sorted_below l _⟩
  · rw [normalOrder, hn, List.range_add, List.flatMap_append, List.flatMap_map]
  · rw [normalOrder, hn, List.range_add, List.flatMap_append, List.flatMap_map,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map, Nat.add_zero]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => ?_) ?_
    · rw [List.mem_range] at hi
      simp [hi.ne']
    · rw [List.filter_cons, if_pos (by simp), List.cons_append]
      refine congrArg _ (congrArg₂ (· ++ ·) rfl (List.flatMap_congr fun i _ => ?_))
      simp

/-- Sorting permutes the items. -/
theorem perm_normalOrder (l : CellList α β) : l.Perm (normalOrder l) := by
  induction l with
  | nil => simp [normalOrder]
  | cons x l ih =>
    obtain ⟨B, A, h₁, h₂, -⟩ := normalOrder_cons (d := 0) x l
    rw [h₂]
    rw [h₁] at ih
    exact (ih.cons x).trans List.perm_middle.symm

variable (K : Type w) [CommRing K]

/-- **The sign of sorting** the annuli to the front. -/
theorem chainClass_normalOrder (l : CellList α β) :
    ∀ pre : CellList α β, chainClass K d (pre ++ l) =
      (((cutSign d l).negOnePow : ℤ) : K) • chainClass K d (pre ++ normalOrder l) := by
  induction l with
  | nil => intro pre; simp [normalOrder, cutSign, chains_one_smul, List.flatMap_eq_nil_iff.2]
  | cons x l ih =>
    intro pre
    obtain ⟨B, A, h₁, h₂, h₃⟩ := normalOrder_cons (d := d) x l
    have h := ih (pre ++ [x])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    rw [h, h₁, chainClass_move_item x pre B A, chains_smul_smul, h₂, h₃, cutSign_cons,
      ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]

end ChainFactorization.CellList
