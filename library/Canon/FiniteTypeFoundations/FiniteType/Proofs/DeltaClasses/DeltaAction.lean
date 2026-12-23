/-
Words of crossings at positions and the action of the braid group on delta tangles.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaBraid
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaMoves
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords

/-!
# The braid action on delta tangles

A list of positions and signs is read as a word of crossings from the bottom up.  It acts on
delta tangles and has a sum of signs times a weight of the two labels at each crossing.  Both
depend only on the braid, and the action respects the delta move.

## Main definitions

* `FiniteTypeFoundations.DeltaTangle.act`, `FiniteTypeFoundations.signSum`.
* `FiniteTypeFoundations.DeltaTangle.braidAction`, `Canon.BraidGroup.weightSum`.
-/

open TangleB TangleB.RibbonCat Autonomous.WordCat
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (σ left right toPerm ofWord natGen)

noncomputable section

namespace FiniteTypeFoundations

variable {α : Type*} {G : α → α → ℤ}

namespace DeltaTangle

/-- A word of crossings put on top of a delta tangle, from the bottom up. -/
def act (w : List (ℕ × Bool)) (x : DeltaTangle) : DeltaTangle :=
  w.foldl (fun y c => cross c.1 c.2 y) x

theorem act_append (w w' : List (ℕ × Bool)) (x : DeltaTangle) :
    act (w ++ w') x = act w' (act w x) := List.foldl_append ..

theorem top_cross_eq_swapAt (i : ℕ) (p : Bool) (x : DeltaTangle) :
    (cross i p x).top = swapAt i x.top := by
  rcases le_or_gt x.top.length (i + 1) with h | h
  · rw [cross_of_le h, swapAt_of_le _ _ h]
  · obtain ⟨l, s, t, r, hx, hl⟩ := exists_split_two h
    rw [top_cross hx hl, hx, ← hl, swapAt_append]

theorem top_act (w : List (ℕ × Bool)) (x : DeltaTangle) :
    (act w x).top = permuteBy w x.top := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact (ih _).trans (congrArg (permuteBy w) (top_cross_eq_swapAt _ _ _))

theorem length_act (w : List (ℕ × Bool)) (x : DeltaTangle) :
    (act w x).top.length = x.top.length := by
  rw [top_act, length_permuteBy]

theorem act_shiftBy_cup (w : List (ℕ × Bool)) (s : Bool) (x : DeltaTangle) :
    act (shiftBy 2 w) (cup 0 s x) = cup 0 s (act w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    show act (shiftBy 2 w) (cross (c.1 + 2) c.2 (cup 0 s x)) = _
    rw [cross_cup (Nat.zero_le _), ih]
    rfl

/-- The delta tangles on `n` strands. -/
abbrev Level (n : ℕ) : Type := {x : DeltaTangle // x.top.length = n}

/-- A crossing, as a permutation of the delta tangles on `n` strands. -/
def crossPerm (n i : ℕ) : Equiv.Perm (Level n) where
  toFun x := ⟨cross i true x.1, (length_cross _ _ _).trans x.2⟩
  invFun x := ⟨cross i false x.1, (length_cross _ _ _).trans x.2⟩
  left_inv x := Subtype.ext (cross_cross_cancel i true x.1)
  right_inv x := Subtype.ext (cross_cross_cancel i false x.1)

/-- The action of the braid group on the delta tangles on `n` strands. -/
def braidAction (n : ℕ) : BraidGroup n →* Equiv.Perm (Level n) :=
  Canon.BraidGroup.lift (fun i => crossPerm n i)
    (fun _ _ h => Equiv.ext fun x => Subtype.ext (cross_comm h true true x.1).symm)
    (fun i j h => Equiv.ext fun x => Subtype.ext (by
      show cross i true (cross j true (cross i true x.1)) =
        cross j true (cross i true (cross j true x.1))
      rw [← h]
      exact cross_braid (by have := x.2; omega)))

theorem respectsDelta_braidAction (n : ℕ) :
    Canon.BraidGroup.RespectsDelta (braidAction n) := by
  intro i j h
  refine Equiv.ext fun x => Subtype.ext ?_
  simp only [braidAction, pow_two, Equiv.Perm.mul_apply]
  show cross i true (cross i true (cross j true (cross j true x.1))) =
    cross j true (cross j true (cross i true (cross i true x.1)))
  rw [← h]
  exact (cross_sq_comm (by have := x.2; omega)).symm

end DeltaTangle

namespace DeltaTangle

theorem act_braidWordOf {n : ℕ} (w : List (ℕ × Bool)) (x : DeltaTangle)
    (hx : x.top.length = n) : act (positions (braidWordOf n w)) x = act w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    show _ = act w (cross c.1 c.2 x)
    by_cases h : c.1 < n - 1
    · rw [← ih _ ((length_cross _ _ _).trans hx)]
      simp [positions, braidWordOf, h, List.filterMap_append, act]
    · rw [cross_of_le (by omega), ← ih _ hx]
      simp [positions, braidWordOf, h, List.filterMap_append]

theorem act_positions {n : ℕ} (v : BraidWord n) (x : Level n) :
    act (positions v) x.1 = (braidAction n (ofWord v) x).1 := by
  induction v with
  | nil => simp [positions, act]
  | cons c v ih =>
    rw [positions_cons, act_append, Canon.BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
    obtain ⟨i, p⟩ := c
    cases p
    · simp only [cond_false, map_inv, braidAction, Canon.BraidGroup.lift_σ]
      rfl
    · simp only [cond_true, braidAction, Canon.BraidGroup.lift_σ]
      rfl

end DeltaTangle

theorem signSum_braidWordOf {n : ℕ} (w : List (ℕ × Bool)) {L : List α} (hL : L.length = n) :
    signSum G (positions (braidWordOf n w)) L = signSum G w L := by
  induction w generalizing L with
  | nil => rfl
  | cons c w ih =>
    show _ = signAt G c.1 c.2 L + signSum G w (swapAt c.1 L)
    by_cases h : c.1 < n - 1
    · rw [← ih ((length_swapAt _ _).trans hL)]
      simp [positions, braidWordOf, h, List.filterMap_append, signSum]
    · rw [swapAt_of_le _ _ (by omega), signAt_of_le _ _ _ (by omega), zero_add, ← ih hL]
      simp [positions, braidWordOf, h, List.filterMap_append]

theorem swapAt_ofFn {n : ℕ} (f : Fin n → α) (i : Fin (n - 1)) :
    swapAt i (List.ofFn f) = List.ofFn (f ∘ Equiv.swap (left i) (right i)) := by
  refine List.ext_getElem (by simp [length_swapAt]) fun j h₁ h₂ => ?_
  have hi : (i : ℕ) + 1 < (List.ofFn f).length := by simp; omega
  have := getD_swapAt hi j (f (left i))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁] at this
  simp only [Option.getD_some] at this
  rw [this, List.getElem_ofFn, Function.comp_apply]
  have hj : j < n := by simpa [length_swapAt] using h₁
  have e : Equiv.swap (i : ℕ) ((i : ℕ) + 1) j =
      (Equiv.swap (left i) (right i) (⟨j, hj⟩ : Fin n) : ℕ) := by
    simp only [Equiv.swap_apply_def, Fin.ext_iff, left, right]
    split_ifs <;> rfl
  rw [List.getD_eq_getElem?_getD, e]
  simp

private theorem toPerm_ofWord_cons {n : ℕ} (c : Fin (n - 1) × Bool) (v : BraidWord n) :
    toPerm (ofWord (c :: v)) = Equiv.swap (left c.1) (right c.1) * toPerm (ofWord v) := by
  obtain ⟨i, p⟩ := c
  cases p <;> simp [Equiv.Perm.inv_def]

theorem permuteBy_positions {n : ℕ} (v : BraidWord n) (f : Fin n → α) :
    permuteBy (positions v) (List.ofFn f) = List.ofFn (f ∘ (toPerm (ofWord v)).symm) := by
  induction v with
  | nil => simp [positions, permuteBy]; rfl
  | cons c v ih =>
    rw [positions_cons, permuteBy_append, ih]
    show swapAt c.1 (List.ofFn _) = _
    rw [swapAt_ofFn]
    refine congrArg List.ofFn (funext fun j => congrArg f ?_)
    rw [toPerm_ofWord_cons]
    simp [← Equiv.Perm.inv_def]

theorem signSum_positions {n : ℕ} (hG : ∀ a b, G a b = G b a) (v : BraidWord n) (f : Fin n → α) :
    signSum G (positions v) (List.ofFn f) =
      BraidWord.crossingLabelSum G v (f ∘ (toPerm (ofWord v)).symm) := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    obtain ⟨i, p⟩ := c
    rw [positions_cons, signSum_append, permuteBy_positions, ih]
    simp only [BraidWord.crossingLabelSum, BraidWord.labelBelow, signSum, add_zero]
    have hperm : toPerm (ofWord ((i, p) :: v)) =
        Equiv.swap (left i) (right i) * toPerm (ofWord v) := toPerm_ofWord_cons _ _
    rw [show (f ∘ (toPerm (ofWord ((i, p) :: v))).symm) ∘ Equiv.swap (left i) (right i) =
        f ∘ (toPerm (ofWord v)).symm by rw [hperm]; funext j; simp [← Equiv.Perm.inv_def]]
    generalize hg : f ∘ (toPerm (ofWord v)).symm = g
    have hl : g ∘ Equiv.swap (left i) (right i) = f ∘ (toPerm (ofWord ((i, p) :: v))).symm := by
      rw [hperm, ← hg]; funext j; simp [← Equiv.Perm.inv_def]
    rw [← hl, add_comm]
    congr 1
    obtain ⟨l, r, hlr, hlen⟩ : ∃ l r, List.ofFn g = l ++ g (left i) :: g (right i) :: r ∧
        l.length = i := by
      refine ⟨(List.ofFn g).take i, (List.ofFn g).drop (i + 2), ?_, by simp; omega⟩
      have h1 : (i : ℕ) + 1 < (List.ofFn g).length := by simp; omega
      have e1 : g (left i) = (List.ofFn g)[(i : ℕ)] := by simp [left]
      have e2 : g (right i) = (List.ofFn g)[(i : ℕ) + 1] := by simp [right]
      rw [e1, e2, List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    rw [hlr, ← hlen, signAt_append]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hG]
    split_ifs <;> simp

end FiniteTypeFoundations

end
