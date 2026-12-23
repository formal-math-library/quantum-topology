/-
Tests for link diagrams drawn by ladders with crossings.
-/
import Canon.FoamCategories.Sl2.LinkDiagram
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.FoamCategories.Sl2.SlicedStrands
import Mathlib.Tactic

/-!
# Tests for link diagrams of ladders with crossings

* The action of the letters: a Rickard complex exchanges two labels, as the reflection of the
  weight does, and every letter keeps the sum of the labels.
* A letter is determined by its step, its action and its piece.
* The rows of a composite fit together, so the code is that of a sliced link diagram.
* Standard diagrams: the circle, circles without a crossing, the curl, the Hopf link, the
  trefoils, and what happens away from two uprights labelled `1`.
* The picture of a closed composite tells nested circles from circles side by side; its code is
  the link diagram of the composite.
-/

namespace FoamCat.Sl2.LinkDiagramSanity

open Diagram PresentedBicategory

/-- The rung labelled `1` of `E_i` as a letter. -/
abbrev upE (m : ℕ) (i : Fin (m - 1)) : Letter m := .rung (.single (1, i))

/-- The rung labelled `1` of `F_i` as a letter. -/
abbrev upF (m : ℕ) (i : Fin (m - 1)) : Letter m := .rung (.single (-1, i))

/-- The Rickard complex `T_i` as a letter. -/
abbrev tPos (m : ℕ) (i : Fin (m - 1)) : Letter m := .crossing (1, i)

/-- The inverse Rickard complex `T_i⁻¹` as a letter. -/
abbrev tNeg (m : ℕ) (i : Fin (m - 1)) : Letter m := .crossing (-1, i)

/-- A curl on two uprights. -/
abbrev curl (e : ℤˣ) : List (Letter 2) := [upE 2 0, .crossing (e, 0), upF 2 0]

/-- The plat closure of `n` crossings of the middle strands on four uprights. -/
abbrev twists (e : ℤˣ) (n : ℕ) : List (Letter 4) :=
  upE 4 0 :: upE 4 2 :: List.replicate n (.crossing (e, 1)) ++ [upF 4 2, upF 4 0]

/-! ### The action of the letters -/

/-- A Rickard complex exchanges the labels of its two uprights, in both signs and at every node,
and a rung moves units; where that is impossible the value is the zero object. -/
theorem act_values :
    (tPos 3 0).act (some ![1, 2, 0]) = some ![2, 1, 0] ∧
      (tPos 3 1).act (some ![1, 2, 0]) = some ![1, 0, 2] ∧
      (tNeg 3 1).act (some ![1, 2, 0]) = some ![1, 0, 2] ∧
      (tPos 2 0).act (some ![1, 1]) = some ![1, 1] ∧
      (upF 2 0).act (some ![2, 0]) = some ![1, 1] ∧
      (upE 2 0).act (some ![2, 0]) = none ∧
      (Letter.rung (.double ((1, 0) : Step 2))).act (some ![0, 2]) = some ![2, 0] := by
  decide

/-- The zero object absorbs every letter, and a crossing letter sends no sequence to it. -/
theorem act_zero {m : ℕ} (L : Letter m) (a : Step m) (ℓ : Labels m) :
    L.act none = none ∧ ((Letter.crossing a).act (some ℓ)).isSome := by
  cases L <;> simp [Letter.act]

/-- A crossing letter reflects the difference of the labels at its node and, applied twice, changes
nothing. -/
theorem act_crossing_reflects {m : ℕ} (a : Step m) (ℓ ℓ' : Labels m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') :
    (ℓ' a.left : ℤ) - ℓ' a.right = -((ℓ a.left : ℤ) - ℓ a.right) ∧
      (Letter.crossing a).act (some ℓ') = some ℓ := by
  simp only [Letter.act, Option.map_some, Option.some.injEq] at h
  subst h
  refine ⟨by simp, ?_⟩
  simp [Letter.act, Function.comp_def]

/-- Every letter keeps the sum of the labels. -/
theorem act_sum {m : ℕ} (L : Letter m) (ℓ ℓ' : Labels m) (h : L.act (some ℓ) = some ℓ') :
    ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ) := by
  cases L with
  | crossing a =>
    simp only [Letter.act, Option.map_some, Option.some.injEq] at h
    subst h
    exact Equiv.sum_comp (Equiv.swap a.left a.right) fun j => (ℓ j : ℕ)
  | rung l =>
    simp only [Letter.act, Rung.act] at h
    split_ifs at h with hl
    obtain rfl := Option.some.inj h
    have hne := l.step.source_ne_target
    have hs : ∀ f : Fin m → ℕ, ∑ j, f j =
        f l.step.source + f l.step.target +
          ∑ j ∈ (Finset.univ.erase l.step.source).erase l.step.target, f j := fun f => by
      rw [add_assoc, Finset.add_sum_erase _ _ (by simp [hne.symm]),
        Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    rw [hs fun j => ((Function.update (Function.update ℓ l.step.source _) l.step.target _) j : ℕ),
      hs fun j => (ℓ j : ℕ), Function.update_self, Function.update_of_ne hne,
      Function.update_self]
    have hrest : ∀ a b, ∑ j ∈ (Finset.univ.erase l.step.source).erase l.step.target,
        ((Function.update (Function.update ℓ l.step.source a) l.step.target b) j : ℕ) =
          ∑ j ∈ (Finset.univ.erase l.step.source).erase l.step.target, (ℓ j : ℕ) := fun a b =>
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2]
    rw [hrest]
    simp only
    omega

/-- The letters at two uprights: two rungs of each label and the two signs of a crossing. -/
theorem letters_two (L : Letter 2) :
    L ∈ [upE 2 0, upF 2 0, tPos 2 0, tNeg 2 0, .rung (.double (1, 0)), .rung (.double (-1, 0))] ∧
      [upE 2 0, upF 2 0, tPos 2 0, tNeg 2 0, .rung (.double (1, 0)),
        .rung (.double (-1, 0))].Nodup := by
  refine ⟨?_, by decide⟩
  rcases L with (⟨⟨e, i⟩⟩ | ⟨⟨e, i⟩⟩) | ⟨e, i⟩ <;>
    rcases Int.units_eq_one_or e with rfl | rfl <;> fin_cases i <;> simp

/-- A letter is determined by where it acts, how it moves the labels and what it draws. -/
theorem letters_ext (L L' : Letter 2) (hs : L.step = L'.step)
    (ha : ∀ ℓ, L.act (some ℓ) = L'.act (some ℓ))
    (hp : L.piece ![1, 1] ![1, 1] = L'.piece ![1, 1] ![1, 1]) : L = L' := by
  rcases L with (⟨⟨e, i⟩⟩ | ⟨⟨e, i⟩⟩) | ⟨e, i⟩ <;> rcases L' with (⟨⟨f, j⟩⟩ | ⟨⟨f, j⟩⟩) | ⟨f, j⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs <;> first
      | rfl
      | (exfalso; fin_cases i; rcases Int.units_eq_one_or e with rfl | rfl <;>
          revert ha hp <;> decide +kernel)

/-! ### The rows -/

/-- The rows of four uprights with two crossings in the middle, from the top down; uprights
labelled `0` and `2` are no strands. -/
theorem linkRows_values :
    linkRows (some ![2, 0, 2, 0]) (twists 1 2) =
      [[.max], [.id, .id, .max], [.id, .crossPos, .id], [.id, .crossPos, .id],
        [.id, .id, .min], [.min]] ∧
      linkRows (some ![2, 2, 0]) [upE 3 1, tNeg 3 1, upF 3 1] = [[.max], [.crossNeg], [.min]] ∧
      linkRows (some ![2, 0, 0]) [upE 3 0, upE 3 1, upF 3 1, upF 3 0] =
        [[.max], [.id, .id], [.id, .id], [.min]] ∧
      linkRows (some ![2, 0]) [tPos 2 0, tNeg 2 0] = [[], []] := by
  decide

/-- The strands of a sequence are its labels `1`. -/
abbrev ones {m : ℕ} (ℓ : Labels m) : ℕ := (List.ofFn ℓ).count 1

/-- The labels `1` of a sequence, split at the two uprights of a step. -/
theorem ones_split {m : ℕ} (a : Step m) (ℓ : Labels m) :
    ones ℓ = ((List.ofFn ℓ).take a.left).count 1 + [ℓ a.left, ℓ a.right].count 1 +
      ((List.ofFn ℓ).drop ((a.right : ℕ) + 1)).count 1 := by
  have hr := a.right.isLt
  have hlr : (a.right : ℕ) = a.left + 1 := rfl
  conv_lhs => rw [ones, ← List.take_append_drop (a.left : ℕ) (List.ofFn ℓ)]
  rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
  simp only [List.count_append, List.count_cons, List.count_nil, List.getElem_ofFn, Fin.eta,
    show (⟨(a.left : ℕ) + 1, by omega⟩ : Fin m) = a.right from Fin.ext hlr.symm, hlr]
  omega

/-- A rung moving units between two labels changes their labels `1` by a maximum, a minimum, a
vertical strand or nothing. -/
theorem pair_moves : ∀ p q p' q' : Fin 3, (p : ℕ) + q = p' + q' → p ≠ p' →
    ([p, q].count 1, [p', q'].count 1) ∈ [(2, 0), (0, 2), (1, 1), (0, 0)] := by
  decide

/-- The piece of a letter joins the labels `1` of its two uprights below to those above. -/
theorem piece_ends {m : ℕ} (L : Letter m) (ℓ ℓ' : Labels m) (h : L.act (some ℓ) = some ℓ') :
    simpleEnds (L.piece ℓ ℓ') true = [ℓ' L.step.left, ℓ' L.step.right].count 1 ∧
      simpleEnds (L.piece ℓ ℓ') false = [ℓ L.step.left, ℓ L.step.right].count 1 := by
  cases L with
  | crossing a =>
    simp only [Letter.act, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [Letter.piece, Letter.step, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    generalize ℓ a.left = p
    generalize ℓ a.right = q
    rcases Int.units_eq_one_or a.1 with e | e <;> fin_cases p <;> fin_cases q <;>
      simp [simpleEnds, e] <;> decide
  | rung l =>
    simp only [Letter.act, Rung.act] at h
    split_ifs at h with hl
    obtain rfl := Option.some.inj h
    have hne := l.step.source_ne_target
    have hlab : 1 ≤ l.label := by cases l <;> simp [Rung.label]
    simp only [Letter.piece, Letter.step]
    set ℓ' := Function.update (Function.update ℓ l.step.source _) l.step.target _ with hℓ'
    have hs : (ℓ' l.step.source : ℕ) = ℓ l.step.source - l.label := by
      simp [hℓ', Function.update_of_ne hne]
    have ht : (ℓ' l.step.target : ℕ) = ℓ l.step.target + l.label := by simp [hℓ']
    have hmem : ([ℓ l.step.left, ℓ l.step.right].count 1,
        [ℓ' l.step.left, ℓ' l.step.right].count 1) ∈ [(2, 0), (0, 2), (1, 1), (0, 0)] := by
      refine pair_moves _ _ _ _ ?_ ?_ <;>
      rcases Int.units_eq_one_or l.step.1 with e | e <;>
        simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide, Fin.ext_iff]
          at hs ht hl ⊢ <;>
        omega
    revert hmem
    generalize [ℓ l.step.left, ℓ l.step.right].count 1 = i
    generalize [ℓ' l.step.left, ℓ' l.step.right].count 1 = j
    intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- The row of a letter joins the labels `1` below it to those above it. -/
theorem row_ends {m : ℕ} (L : Letter m) (ℓ ℓ' : Labels m) (h : L.act (some ℓ) = some ℓ') :
    simpleEnds (L.row ℓ ℓ') true = ones ℓ' ∧ simpleEnds (L.row ℓ ℓ') false = ones ℓ := by
  obtain ⟨ht, hb⟩ := piece_ends L ℓ ℓ' h
  have hoff : ∀ j, j ≠ L.step.left → j ≠ L.step.right → ℓ' j = ℓ j := by
    intro j hj hj'
    cases L with
    | crossing a =>
      simp only [Letter.act, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [Letter.step] at hj hj'
      exact congrArg ℓ (Equiv.swap_apply_of_ne_of_ne hj hj')
    | rung l =>
      simp only [Letter.act, Rung.act] at h
      split_ifs at h with hl
      obtain rfl := Option.some.inj h
      simp only [Letter.step] at hj hj'
      rw [Function.update_of_ne, Function.update_of_ne] <;>
        simp only [Step.source, Step.target] <;> split_ifs <;> assumption
  have hlr : (L.step.right : ℕ) = L.step.left + 1 := rfl
  have hl : (List.ofFn ℓ').take L.step.left = (List.ofFn ℓ).take L.step.left :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by
      simp only [List.length_take, List.length_ofFn] at h₁
      simp only [List.getElem_take, List.getElem_ofFn]
      exact hoff _ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hr : (List.ofFn ℓ').drop ((L.step.right : ℕ) + 1) =
      (List.ofFn ℓ).drop ((L.step.right : ℕ) + 1) :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by
      simp only [List.getElem_drop, List.getElem_ofFn]
      exact hoff _ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  constructor
  · rw [ones_split L.step ℓ', hl, hr, ← ht]
    simp [Letter.row, simpleEnds, show ∀ b, Elementary.id.ends b = 1 from fun b => rfl]
    ring
  · rw [ones_split L.step ℓ, ← hb]
    simp [Letter.row, simpleEnds, show ∀ b, Elementary.id.ends b = 1 from fun b => rfl]
    ring

/-- The rows of a composite fit together, with the labels `1` at both ends. -/
theorem isSliced_linkRows {m : ℕ} (ℓ : Labels m) : ∀ (w : List (Letter m)) (ℓ' : Labels m),
    wordAct Letter.act w (some ℓ) = some ℓ' →
      IsSliced (linkRows (some ℓ) w) (ones ℓ) (ones ℓ')
  | [], ℓ', h => by
    obtain rfl := Option.some.inj h
    rfl
  | L :: w, ℓ', h => by
    rw [wordAct_cons] at h
    rcases hw : wordAct Letter.act w (some ℓ) with _ | μ
    · rw [hw, (act_zero L L.step ℓ).1] at h
      cases h
    · rw [hw] at h
      have e : linkRows (some ℓ) (L :: w) = L.row μ ℓ' :: linkRows (some ℓ) w := by
        simp only [linkRows, wordAct_cons, hw, h]
      rw [e]
      refine ⟨(row_ends L μ ℓ' h).1, ?_⟩
      rw [(row_ends L μ ℓ' h).2]
      exact isSliced_linkRows ℓ w μ hw

/-- So a closed composite from labels without a `1` is a sliced link diagram. -/
theorem isSliced_closed {m : ℕ} (ℓ : Labels m) (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (h : wordAct Letter.act w (some ℓ) = some ℓ) : IsSliced (linkRows (some ℓ) w) 0 0 := by
  have h0 : ones ℓ = 0 := List.count_eq_zero.2 fun hm => by
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hm
    exact hℓ j hj
  simpa [h0] using isSliced_linkRows ℓ w ℓ h

/-- Sequences without a `1` are closed, the others are not. -/
theorem isClosedLabels_values :
    IsClosedLabels (![2, 0, 2, 0] : Labels 4) ∧ IsClosedLabels (![2, 2] : Labels 2) ∧
      ¬IsClosedLabels (![1, 1] : Labels 2) := by
  unfold IsClosedLabels
  decide

/-! ### The diagrams -/

/-- No rungs and no crossings draw nothing, and a crossing letter away from two uprights labelled
`1` draws nothing either. -/
theorem linkDiagram_empty :
    (linkDiagram ![2, 0] []).Iso (Diagram.Example.unlink 0) ∧
      (linkDiagram ![2, 0] [tPos 2 0, tNeg 2 0]).Iso (Diagram.Example.unlink 0) ∧
      (linkDiagram ![2, 0]
        [tPos 2 0, .rung (.double (1, 0)), tNeg 2 0, .rung (.double (-1, 0))]).Iso
        (Diagram.Example.unlink 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A minimum and a maximum draw a circle, two of them two circles, beside or above one
another. -/
theorem linkDiagram_circles :
    (linkDiagram ![2, 0] [upE 2 0, upF 2 0]).Iso Diagram.Example.unknot ∧
      (linkDiagram ![2, 0, 2, 0] (twists 1 0)).Iso (Diagram.Example.unlink 2) ∧
      (linkDiagram ![2, 0] [upE 2 0, upF 2 0, upE 2 0, upF 2 0]).Iso (Diagram.Example.unlink 2) ∧
      (linkDiagram ![2, 0, 0] [upE 3 0, upE 3 1, upF 3 1, upF 3 0]).Iso Diagram.Example.unknot := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- At a crossing letter `T_i` between two uprights labelled `1` the resolution in degree `0` is
vertical, at `T_i⁻¹` horizontal: the curl turns into one circle, or into two. -/
theorem linkDiagram_curl :
    (linkDiagram ![2, 0] (curl 1)).numCircles (fun _ => false) = 1 ∧
      (linkDiagram ![2, 0] (curl 1)).numCircles (fun _ => true) = 2 ∧
      (linkDiagram ![2, 0] (curl (-1))).numCircles (fun _ => false) = 2 ∧
      (linkDiagram ![2, 0] (curl (-1))).numCircles (fun _ => true) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The two curls are the standard diagrams of the unknot with one crossing. -/
theorem linkDiagram_curl_iso :
    (linkDiagram ![2, 0] (curl 1)).Iso Diagram.Example.kinkNeg ∧
      (linkDiagram ![2, 0] (curl (-1))).Iso Diagram.Example.kink := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Two middle crossings on four uprights draw the Hopf link, three the trefoils, one for each
sign. -/
theorem linkDiagram_hopf_trefoil :
    (linkDiagram ![2, 0, 2, 0] (twists 1 2)).Iso Diagram.Example.hopf ∧
      (linkDiagram ![2, 0, 2, 0] (twists 1 3)).Iso Diagram.Example.trefoilRight ∧
      (linkDiagram ![2, 0, 2, 0] (twists (-1) 3)).Iso Diagram.Example.trefoilLeft ∧
      ¬(linkDiagram ![2, 0, 2, 0] (twists (-1) 3)).Iso Diagram.Example.trefoilRight := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Uprights labelled `0` or `2` beside the picture change nothing. -/
theorem linkDiagram_more_uprights :
    (linkDiagram ![2, 2, 0, 0] [upE 4 1, tPos 4 1, upF 4 1]).Iso
        (linkDiagram ![2, 0] (curl 1)) := by
  decide +kernel

/-! ### The picture -/

/-- Two circles on four uprights, one inside the other: the left strand of the outer one stays on
the first upright, its right strand is taken to the last one and back. -/
abbrev nested : List (Letter 4) :=
  [upE 4 0, upF 4 1, upE 4 2, upE 4 1, upF 4 1, upF 4 2, upE 4 1, upF 4 0]

/-- The picture tells two circles side by side from two nested ones, which have the same code. -/
theorem linkPicture_nested :
    linkPicture ![2, 0, 2, 0] (twists 1 0) =
        [[.max], [.id, .id, .max], [.id, .id, .min], [.min]] ∧
      linkPicture ![2, 0, 2, 0] nested = [[.max], [.id, .max, .id], [.id, .min, .id], [.min]] ∧
      (linkDiagram ![2, 0, 2, 0] (twists 1 0)).Iso (linkDiagram ![2, 0, 2, 0] nested) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Crossings of the middle strands appear in the order of the word, its last letter at the
bottom. -/
theorem linkPicture_crossings :
    linkPicture ![2, 0, 2, 0] [upE 4 0, upE 4 2, tPos 4 1, tNeg 4 1, upF 4 2, upF 4 0] =
      [[.max], [.id, .id, .max], [.id, .crossPos, .id], [.id, .crossNeg, .id], [.id, .id, .min],
        [.min]] := by
  decide +kernel

/-- What happens away from two uprights labelled `1` leaves no row: a Rickard complex at labels
`2` and `0`, a rung labelled `2`, a strand that moves to the next upright. -/
theorem linkPicture_strands :
    linkPicture ![2, 0] [tPos 2 0, tNeg 2 0] = [] ∧
      linkPicture ![2, 0] [.rung (.double (1, 0)), .rung (.double (-1, 0))] = [] ∧
      linkPicture ![2, 0, 0] [upE 3 0, upE 3 1, upF 3 1, upF 3 0] = [[.max], [.min]] := by
  decide +kernel

/-- A factor draws at most one piece that is not a vertical strand. -/
theorem countP_row {m : ℕ} (L : Letter m) (ℓ ℓ' : Labels m) :
    (L.row ℓ ℓ').countP (· ≠ .id) ≤ 1 := by
  have h : (L.piece ℓ ℓ').length ≤ 1 := by
    unfold Letter.piece
    split
    · split_ifs <;> rfl
    all_goals simp
  have h0 : ∀ n, (List.replicate n Elementary.id).countP (· ≠ .id) = 0 := fun n => by
    simp [List.countP_replicate]
  rw [Letter.row, List.countP_append, List.countP_append, h0, h0, zero_add, add_zero]
  exact List.countP_le_length.trans h

/-- So do the rows of a composite. -/
theorem countP_linkRows {m : ℕ} (x : Option (Labels m)) : ∀ (w : List (Letter m)),
    ∀ r ∈ linkRows x w, r.countP (· ≠ .id) ≤ 1
  | [], r, h => by simp [linkRows] at h
  | L :: w, r, h => by
    rw [linkRows] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact countP_row L _ _
      · exact countP_linkRows x w r h
    · exact countP_linkRows x w r h

/-- The picture of a closed composite is a link diagram cut into rows, each with one crossing,
maximum or minimum beside vertical strands, and its code is the link diagram of the composite. -/
theorem linkPicture_closed {m : ℕ} (ℓ : Labels m) (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (h : wordAct Letter.act w (some ℓ) = some ℓ) :
    IsSliced (linkPicture ℓ w) 0 0 ∧ (∀ r ∈ linkPicture ℓ w, r.countP (· ≠ .id) = 1) ∧
      Sliced.toPD (linkPicture ℓ w) = linkDiagram ℓ w := by
  have hs := isSliced_closed ℓ hℓ w h
  refine ⟨FoamCat.isSliced_filter hs, fun r hr => ?_, FoamCat.toPD_filter hs⟩
  obtain ⟨hr, hany⟩ := List.mem_filter.1 hr
  exact le_antisymm (countP_linkRows _ w r hr) (List.countP_pos_iff.2 (by simpa using hany))

end FoamCat.Sl2.LinkDiagramSanity
