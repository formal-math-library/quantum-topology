/-
The visits of the code of a row diagram among its entering ends.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Follow
import Canon.Lemmas.Knot.CrowellMurasugi.Code
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The code of an oriented row diagram

`CodeOf` says that an oriented planar code is read off an oriented closed row diagram.  Its visits
are then the entering ends at crossings, and the next visit along a smoothing is the next such end
along the walk of the smoothed row diagram.

## Main results

* `BorderedKnot.StateSum.CodeOf.visitEnd_eq`: the two visits of a crossing.
* `BorderedKnot.StateSum.CodeOf.exists_iterate_succ`: the next visit along the walk.
* `BorderedKnot.StateSum.CodeOf.sameCycle_iff`: the cycles through visits.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Knot.CrowellMurasugi LinkPoly.Descent Function

/-- The code `D` with the orientation `O` is read off the oriented row diagram `(w, o)`: the dart
`d` stands for the end `endOf d`, in the order bottom left, bottom right, top right, top left,
the arcs follow the strands, and upper strands and directions are those of the picture. -/
structure CodeOf (w : List (List Elementary)) (o : List (List Bool)) (D : PD)
    (O : D.Orientation) where
  /-- The end of a crossing that a dart stands for. -/
  endOf : D.Dart → ℕ × Bool × ℕ
  endOf_injective : Injective endOf
  /-- The row of a crossing. -/
  row : D.Crossing → ℕ
  row_lt : ∀ x, row x < w.length
  isCross_row : ∀ x, (turnPiece (layer w (row x))).isCross = true
  exists_row : ∀ j < w.length, (turnPiece (layer w j)).isCross = true → ∃ x, row x = j
  endOf_zero : ∀ x, endOf (x, 0) = (row x, false, turnAt (layer w (row x)))
  endOf_one : ∀ x, endOf (x, 1) = (row x, false, turnAt (layer w (row x)) + 1)
  endOf_two : ∀ x, endOf (x, 2) = (row x, true, turnAt (layer w (row x)) + 1)
  endOf_three : ∀ x, endOf (x, 3) = (row x, true, turnAt (layer w (row x)))
  firstCross_edge : ∀ d, FirstCross w (Sliced.cross (endOf d)) (endOf (D.edge d))
  isOver_zero : ∀ x, D.isOver (x, 0) = decide (turnPiece (layer w (row x)) = Elementary.crossPos)
  out_eq : ∀ d, O.out d = !along o (endOf d)

variable {w : List (List Elementary)} {o : List (List Bool)} {D : PD} {O : D.Orientation}
variable (C : CodeOf w o D O)

namespace CodeOf

/-- The end at which a visit enters its crossing. -/
def visitEnd (v : D.Crossing × Bool) : ℕ × Bool × ℕ := C.endOf (arrival O v)

/-- Different visits enter at different ends. -/
theorem visitEnd_injective : Injective C.visitEnd :=
  C.endOf_injective.comp (arrival_injective O)

/-- Different crossings lie in different rows. -/
theorem row_injective : Injective C.row := fun x y h =>
  congrArg Prod.fst (C.endOf_injective ((C.endOf_zero x).trans
    ((congrArg (fun j => (j, false, turnAt (layer w j))) h).trans (C.endOf_zero y).symm)))

/-- The rows of a set of crossings. -/
def rows (S : Finset D.Crossing) : Finset ℕ := S.image C.row

/-- A crossing is in a set if and only if its row is in the rows of the set. -/
theorem row_mem_rows {S : Finset D.Crossing} {x : D.Crossing} : C.row x ∈ C.rows S ↔ x ∈ S := by
  simp [rows, C.row_injective.eq_iff]

/-- Whether the upper left and right ends above a crossing have different directions. -/
def mixed (x : D.Crossing) : Bool :=
  dir o (C.row x) (turnAt (layer w (C.row x))) !=
    dir o (C.row x) (turnAt (layer w (C.row x)) + 1)

variable (hd : IsRowDiagram w o)
include hd

/-- The directions at a crossing. -/
theorem out_dart (x : D.Crossing) :
    let a := dir o (C.row x) (turnAt (layer w (C.row x)))
    let b := dir o (C.row x) (turnAt (layer w (C.row x)) + 1)
    O.out (x, 0) = !b ∧ O.out (x, 1) = !a ∧ O.out (x, 2) = b ∧ O.out (x, 3) = a := by
  obtain ⟨q, hs⟩ := hd.shape (C.row_lt x)
  obtain ⟨h₀, h₁⟩ := hs.cross (C.isCross_row x)
  have hb : ∀ i, along o (C.row x, false, i) = dir o (C.row x + 1) i := fun _ => rfl
  have ht : ∀ i, along o (C.row x, true, i) = !dir o (C.row x) i := fun _ => rfl
  simp only [C.out_eq, C.endOf_zero, C.endOf_one, C.endOf_two, C.endOf_three, hb, ht, h₀, h₁,
    Bool.not_not, and_self]

/-- **The two visits of a crossing** are its two entering ends. -/
theorem visitEnd_eq (x : D.Crossing) (v : Bool) :
    C.visitEnd (x, v) = if v == C.mixed x then inRight o (C.row x) (turnAt (layer w (C.row x)))
      else inLeft o (C.row x) (turnAt (layer w (C.row x))) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := C.out_dart hd x
  have e0 : ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧ ((2 : ZMod 4) + 1 = 3) ∧
      ((3 : ZMod 4) + 1 = 0) := by decide
  have e2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧
      ((3 : ZMod 4) + 2 = 1) := by decide
  unfold visitEnd mixed
  cases ha : dir o (C.row x) (turnAt (layer w (C.row x))) <;>
    cases hb : dir o (C.row x) (turnAt (layer w (C.row x)) + 1) <;> cases v <;>
    simp [arrival, PD.firstOut, PD.opp, PD.rot, h₀, h₁, ha, hb, e0, e2, C.endOf_zero,
      C.endOf_one, C.endOf_two, C.endOf_three, inLeft, inRight]

/-- The visit on the upper strand of the picture. -/
theorem upperNorth_eq (x : D.Crossing) :
    upperNorth O x = if turnPiece (layer w (C.row x)) = Elementary.crossPos then C.mixed x
      else !C.mixed x := by
  obtain ⟨h₀, h₁, -, -⟩ := C.out_dart hd x
  have hover := C.isOver_zero x
  have hr1 : D.isOver (x, 1) = !D.isOver (x, 0) := by rw [← D.isOver_rot x 0, zero_add]
  have hr2 : D.isOver (x, 2) = D.isOver (x, 0) := by
    rw [show (2 : ZMod 4) = 1 + 1 from rfl, D.isOver_rot, hr1, Bool.not_not]
  have hr3 : D.isOver (x, 3) = !D.isOver (x, 0) := by
    rw [show (3 : ZMod 4) = 2 + 1 from rfl, D.isOver_rot, hr2]
  unfold upperNorth mixed PD.firstOut
  cases ha : dir o (C.row x) (turnAt (layer w (C.row x))) <;>
    cases hb : dir o (C.row x) (turnAt (layer w (C.row x)) + 1) <;>
    by_cases hp : turnPiece (layer w (C.row x)) = Elementary.crossPos <;>
    simp_all

/-- A visit enters at an end at which a strand enters a crossing. -/
theorem isEntering_visitEnd (v : D.Crossing × Bool) :
    IsEntering w o (C.visitEnd v) ∧ isCrossEnd w (C.visitEnd v) = true := by
  obtain ⟨x, v⟩ := v
  obtain ⟨q, hs⟩ := hd.shape (C.row_lt x)
  have hc := C.isCross_row x
  obtain ⟨hl, hr⟩ := hs.isEntering_in hc
  have hends : (turnPiece (layer w (C.row x))).ends true = 2 ∧
      (turnPiece (layer w (C.row x))).ends false = 2 := by
    revert hc
    cases turnPiece (layer w (C.row x)) <;> simp [Elementary.isCross, Elementary.ends]
  have hcross : ∀ side i, i < 2 →
      isCrossEnd w (C.row x, side, turnAt (layer w (C.row x)) + i) = true := by
    intro side i hi
    have := isCrossEnd_of_piece hs.row side (loc := i) (by cases side <;> omega)
    rw [simpleEnds_replicate] at this
    rw [this, hc]
  refine ⟨by rw [C.visitEnd_eq hd]; split_ifs <;> assumption, ?_⟩
  rw [C.visitEnd_eq hd, inLeft, inRight]
  split_ifs
  exacts [hcross false 0 (by omega), hcross true 1 (by omega), hcross false 1 (by omega),
    hcross true 0 (by omega)]

/-- Every entering end at a crossing is the end of a visit. -/
theorem exists_visitEnd_eq {g : ℕ × Bool × ℕ} (hg : IsEntering w o g)
    (hc : isCrossEnd w g = true) : ∃ v, C.visitEnd v = g := by
  obtain ⟨j, side, a⟩ := g
  have hj := lt_length_of_lt_simpleEnds hg.1
  obtain ⟨q, hs⟩ := hd.shape (j := j) hj
  set p := turnAt (layer w j) with hp
  set e := turnPiece (layer w j) with he
  have ha : a < p + e.ends side + q := by
    have h₀ : a < simpleEnds (layer w j) side := hg.1
    cases side
    · rwa [hs.bottom_eq, hs.bottom] at h₀
    · rwa [hs.top] at h₀
  have hside : ∀ (s₁ s₂ : List Elementary) (hrow : w[j]? = some (s₁ ++ Elementary.id :: s₂)),
      a ≠ simpleEnds s₁ side := fun s₁ s₂ hrow h₀ => by
    have h₁ := isCrossEnd_of_piece hrow side (loc := 0) (by simp [Elementary.ends])
    rw [Nat.add_zero, ← h₀, hc] at h₁
    simp [Elementary.isCross] at h₁
  have hin : p ≤ a ∧ a < p + e.ends side := by
    by_contra hne
    rcases lt_or_ge a p with hap | hap
    · refine hside (List.replicate a Elementary.id)
        (List.replicate (p - a - 1) Elementary.id ++ e :: List.replicate q Elementary.id) ?_
        (simpleEnds_replicate a side).symm
      rw [hs.row]
      obtain ⟨r, hr⟩ : ∃ r, p = a + 1 + r := ⟨p - a - 1, by omega⟩
      rw [hr, show a + 1 + r - a - 1 = r by omega, List.replicate_add, List.replicate_add]
      simp
    · refine hside (List.replicate p Elementary.id ++ e ::
          List.replicate (a - (p + e.ends side)) Elementary.id)
        (List.replicate (q - (a - (p + e.ends side)) - 1) Elementary.id) ?_ ?_
      · rw [hs.row, List.append_assoc, List.cons_append, ← List.replicate_succ,
          ← List.replicate_add,
          show a - (p + e.ends side) + (q - (a - (p + e.ends side)) - 1 + 1) = q by omega]
      · rw [simpleEnds_append_cons, simpleEnds_replicate, simpleEnds_replicate]
        omega
  have hcross : e.isCross = true := by
    have h₁ := isCrossEnd_of_piece hs.row side (loc := a - p) (by omega)
    rwa [simpleEnds_replicate, show p + (a - p) = a by omega, hc, eq_comm] at h₁
  obtain ⟨x, hx⟩ := C.exists_row j hj hcross
  subst hx
  obtain ⟨h₀, h₁⟩ := hs.cross hcross
  have hends : e.ends side = 2 := by
    clear_value e
    cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends]
  have halong := hg.2
  have hval : inLeft o (C.row x) p = (C.row x, side, a) ∨
      inRight o (C.row x) p = (C.row x, side, a) := by
    have hb : ∀ i, along o (C.row x, false, i) = dir o (C.row x + 1) i := fun _ => rfl
    have ht : ∀ i, along o (C.row x, true, i) = !dir o (C.row x) i := fun _ => rfl
    rcases (show a = p ∨ a = p + 1 by omega) with rfl | rfl <;> cases side <;>
      simp only [hb, ht, h₀, h₁, Bool.not_eq_true'] at halong <;>
      simp [inLeft, inRight, halong]
  rcases hval with h | h
  · exact ⟨(x, !C.mixed x), by rw [C.visitEnd_eq hd, if_neg (by simp), ← hp, h]⟩
  · exact ⟨(x, C.mixed x), by rw [C.visitEnd_eq hd, if_pos (by simp), ← hp, h]⟩

/-- The exchange at smoothed crossings is that of the visits. -/
theorem flipEnd_visitEnd (S : Finset D.Crossing) (v : D.Crossing × Bool) :
    StateSum.flipEnd w o (C.rows S) (C.visitEnd v) = C.visitEnd (flipOn S v) := by
  obtain ⟨x, v⟩ := v
  have hfst : (C.visitEnd (x, v)).1 = C.row x := by
    rw [C.visitEnd_eq hd]
    split_ifs <;> simp [inLeft_fst]
  rw [StateSum.flipEnd, hfst, flipOn_apply]
  by_cases hx : x ∈ S
  · rw [if_pos ⟨C.row_mem_rows.2 hx, C.isCross_row x⟩, if_pos hx, C.visitEnd_eq hd x v,
      C.visitEnd_eq hd x (!v)]
    cases v <;> cases C.mixed x <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rw [if_neg fun h => hx (C.row_mem_rows.1 h.1), if_neg hx]

/-- The next visit is entered at the first crossing along the strand. -/
theorem firstCross_visitEnd (v : D.Crossing × Bool) :
    FirstCross w (Sliced.next w (C.visitEnd v)) (C.visitEnd (succPerm O v)) := by
  have h := C.firstCross_edge (D.opp (arrival O v))
  have hexit : exit w (C.visitEnd v) = C.endOf (D.opp (arrival O v)) := by
    unfold visitEnd
    obtain ⟨x, i⟩ := arrival O v
    obtain ⟨q, hs⟩ := hd.shape (C.row_lt x)
    have hc := C.isCross_row x
    have hk : ∀ side a, a < 2 → exit w (C.row x, side, turnAt (layer w (C.row x)) + a) =
        (C.row x, !side, turnAt (layer w (C.row x)) + (1 - a)) := by
      intro side a ha
      rw [hs.exit_turn (by
        revert hc; cases turnPiece (layer w (C.row x)) <;> cases side <;>
          simp [Elementary.isCross, Elementary.ends] <;> omega)]
      revert hc
      cases turnPiece (layer w (C.row x)) <;> simp [Elementary.isCross, Elementary.through]
    have e2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧
        ((3 : ZMod 4) + 2 = 1) := by decide
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have h00 := hk false 0 (by omega)
    have h01 := hk false 1 (by omega)
    have h10 := hk true 0 (by omega)
    have h11 := hk true 1 (by omega)
    rcases key i with rfl | rfl | rfl | rfl <;>
      simp_all [PD.opp, C.endOf_zero, C.endOf_one, C.endOf_two, C.endOf_three]
  rw [Sliced.next, hexit]
  unfold visitEnd
  rw [arrival_succPerm, nextPass_apply]
  exact h

/-- An end that is at no crossing is not exchanged. -/
theorem stepEnd_of_not_isCrossEnd (S : Finset D.Crossing) {g : ℕ × Bool × ℕ}
    (hg : IsEntering w o g) (hc : isCrossEnd w g = false) :
    StateSum.stepEnd w o (C.rows S) g = Sliced.next w g := by
  rw [StateSum.stepEnd]
  congr 1
  by_contra hne
  have hrow : g.1 ∈ C.rows S ∧ (turnPiece (layer w g.1)).isCross = true := by
    by_contra h
    exact hne (flipEnd_of_not _ h)
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hrow.1
  have hlr : g = inLeft o g.1 (turnAt (layer w g.1)) ∨
      g = inRight o g.1 (turnAt (layer w g.1)) := by
    by_contra h
    rw [not_or] at h
    exact hne (flipEnd_of_ne _ rfl h.1 h.2)
  have hv : ∃ v, C.visitEnd (x, v) = g := by
    rcases hlr with h | h
    · exact ⟨!C.mixed x, by rw [C.visitEnd_eq hd, if_neg (by simp), hx]; exact h.symm⟩
    · exact ⟨C.mixed x, by rw [C.visitEnd_eq hd, if_pos (by simp), hx]; exact h.symm⟩
  obtain ⟨v, rfl⟩ := hv
  rw [(C.isEntering_visitEnd hd (x, v)).2] at hc
  simp at hc

/-- The entering end of a visit. -/
def visitPt (v : D.Crossing × Bool) : Entering w o :=
  ⟨C.visitEnd v, (C.isEntering_visitEnd hd v).1⟩

/-- **The next visit along a smoothing** is the next entering end at a crossing along the walk. -/
theorem exists_iterate_succ (S : Finset D.Crossing) (v : D.Crossing × Bool) :
    ∃ k, (stepPerm hd (C.rows S))^[k + 1] (C.visitPt hd v) =
        C.visitPt hd (succ (succPerm O) S v) ∧
      ∀ i, 1 ≤ i → i ≤ k →
        isCrossEnd w ((stepPerm hd (C.rows S))^[i] (C.visitPt hd v)).1 = false := by
  obtain ⟨k, hlt, -, hk⟩ := C.firstCross_visitEnd hd (flipOn S v)
  have hfirst : stepEnd w o (C.rows S) (C.visitEnd v) =
      Sliced.next w (C.visitEnd (flipOn S v)) := by
    rw [StateSum.stepEnd, C.flipEnd_visitEnd hd]
  have hiter : ∀ i ≤ k, ((stepPerm hd (C.rows S))^[i + 1] (C.visitPt hd v)).1 =
      (Sliced.next w)^[i] (Sliced.next w (C.visitEnd (flipOn S v))) := by
    intro i hi
    induction i with
    | zero => exact hfirst
    | succ i ih =>
      have ih := ih (by omega)
      rw [iterate_succ_apply', stepPerm_val, ih, C.stepEnd_of_not_isCrossEnd hd S
        (ih ▸ ((stepPerm hd (C.rows S))^[i + 1] (C.visitPt hd v)).2) (hlt i (by omega)),
        iterate_succ_apply']
  refine ⟨k, Subtype.ext ((hiter k le_rfl).trans hk), fun i hi hik => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [hiter i (by omega)]
  exact hlt i (by omega)

/-- **The cycles through visits** of the walk are those of the smoothing. -/
theorem sameCycle_iff (S : Finset D.Crossing) (v v' : D.Crossing × Bool) :
    (stepPerm hd (C.rows S)).SameCycle (C.visitPt hd v) (C.visitPt hd v') ↔
      (succ (succPerm O) S).SameCycle v v' := by
  set f := stepPerm hd (C.rows S)
  set σ := succ (succPerm O) S
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    induction n using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [show v = v' from C.visitEnd_injective (congrArg Subtype.val hn)]
      obtain ⟨k, hk, hmid⟩ := C.exists_iterate_succ hd S v
      have hkn : k + 1 ≤ n := by
        by_contra hgt
        have h₁ := hmid n hpos (by omega)
        rw [hn, show (C.visitPt hd v').1 = C.visitEnd v' from rfl,
          (C.isEntering_visitEnd hd v').2] at h₁
        simp at h₁
      have h₁ : f^[n - (k + 1)] (C.visitPt hd (σ v)) = C.visitPt hd v' := by
        rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel hkn]
        exact hn
      have h₂ : f.SameCycle (C.visitPt hd (σ v)) (C.visitPt hd v') :=
        ⟨((n - (k + 1) : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact h₁⟩
      exact Equiv.Perm.sameCycle_apply_left.1 (ih _ (by omega) (σ v) h₂ h₁)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hn
    induction n generalizing v with
    | zero =>
      rw [show v = v' from hn]
    | succ n ih =>
      rw [iterate_succ_apply] at hn
      obtain ⟨k, hk, -⟩ := C.exists_iterate_succ hd S v
      refine Equiv.Perm.SameCycle.trans ⟨((k + 1 : ℕ) : ℤ), ?_⟩
        (ih (σ v) (Equiv.Perm.sameCycle_apply_left.2 h) hn)
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact hk

end CodeOf

end BorderedKnot.StateSum
