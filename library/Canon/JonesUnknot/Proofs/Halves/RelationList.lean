/-
The relations between words of letters that a table of discs uses.
-/
import Canon.JonesUnknot.Proofs.Halves.Clasp
import Canon.JonesUnknot.Proofs.Halves.ExchangeChain
import Canon.JonesUnknot.Proofs.Halves.Flype
import Canon.JonesUnknot.Proofs.Halves.FourEnds
import Canon.JonesUnknot.Proofs.Halves.Hanging
import Canon.JonesUnknot.Proofs.Halves.JoiningLetters
import Canon.JonesUnknot.Proofs.Halves.ShrinkingLetters

/-!
# A list of relations between words

Different words of letters make the same disc, whatever disc they are read on.  With the relations
of this file and their pictures nearly all discs with at most ten crossings are recognised that
arise in several ways.  Most of them say that the same crossings can be added in different orders.

## Main definitions

* `RefinedNotions.JonesUnknot.orderList`: words that add the same crossings in different orders.
* `RefinedNotions.JonesUnknot.relationList`: these relations and a few moves.

## Main result

* `RefinedNotions.JonesUnknot.equates_of_mem_relationList`: the relations hold.
-/

namespace RefinedNotions.JonesUnknot

open Disc

instance decidableCanReadAll : ∀ (m : ℕ) (w : List ℕ), Decidable (CanReadAll m w)
  | _, [] => .isTrue trivial
  | m, i :: w => @instDecidableAnd _ _ (by unfold CanRead; infer_instance)
      (decidableCanReadAll (endsAfter m i) w)

/-- Words that add the same crossings in different orders: the number `m` of arcs on the rim, a word
`u`, its last letter `g`, another word `v`, the picture `s` in which the disc appears then, and the
places at which single crossings are exchanged, one pair after the other. -/
def orderList : List (ℕ × List ℕ × ℕ × List ℕ × ℕ × List ℕ) :=
  [(4, [0], 18, [6, 30], 12, [0]), (4, [0], 19, [7, 30], 12, [0]),
    (4, [0], 24, [12, 24], 16, [0]), (4, [0], 25, [13, 24], 16, [0]),
    (4, [0], 14, [6, 33], 8, [0]), (4, [0], 15, [7, 33], 8, [0]), (4, [0], 20, [8, 18], 12, [0]),
    (4, [0], 21, [9, 18], 12, [0]), (4, [0], 10, [6, 34], 4, [0]), (4, [0], 11, [7, 34], 4, [0]),
    (4, [0], 16, [8, 21], 8, [0]), (4, [0], 17, [9, 21], 8, [0]), (4, [2], 14, [14, 14], 8, [0]),
    (4, [2], 15, [15, 14], 8, [0]), (6, [0], 14, [6, 45], 8, [0]), (6, [0], 15, [7, 45], 8, [0]),
    (6, [0], 20, [8, 30], 12, [0]), (6, [0], 21, [9, 30], 12, [0]),
    (6, [0], 26, [14, 24], 16, [0]), (6, [0], 27, [15, 24], 16, [0]),
    (6, [0], 10, [6, 46], 4, [0]), (6, [0], 11, [7, 46], 4, [0]), (6, [0], 16, [8, 33], 8, [0]),
    (6, [0], 17, [9, 33], 8, [0]), (6, [0], 22, [10, 18], 12, [0]),
    (6, [0], 23, [11, 18], 12, [0]), (6, [0], 28, [16, 12], 16, [0]),
    (6, [0], 29, [17, 12], 16, [0]), (6, [2], 14, [14, 26], 8, [0]),
    (6, [2], 15, [15, 26], 8, [0]), (6, [2], 20, [20, 20], 12, [0]),
    (6, [2], 21, [21, 20], 12, [0]), (6, [2], 10, [14, 29], 4, [0]),
    (6, [2], 11, [15, 29], 4, [0]), (6, [2], 16, [16, 14], 8, [0]),
    (6, [2], 17, [17, 14], 8, [0]), (8, [2], 14, [14, 38], 8, [0]),
    (8, [2], 15, [15, 38], 8, [0]), (8, [2], 20, [20, 32], 12, [0]),
    (8, [2], 21, [21, 32], 12, [0]), (8, [2], 26, [26, 26], 16, [0]),
    (8, [2], 27, [27, 26], 16, [0]), (8, [2], 10, [14, 41], 4, [0]),
    (8, [2], 11, [15, 41], 4, [0]), (8, [2], 16, [16, 26], 8, [0]),
    (8, [2], 17, [17, 26], 8, [0]), (8, [2], 22, [22, 20], 12, [0]),
    (8, [2], 23, [23, 20], 12, [0]), (8, [4], 10, [22, 22], 4, [0]),
    (8, [4], 11, [23, 22], 4, [0]), (8, [4], 16, [28, 16], 8, [0]),
    (8, [4], 17, [29, 16], 8, [0]), (8, [2], 54, [54, 26], 16, [0, 1]),
    (8, [2], 55, [55, 26], 16, [0, 1]), (8, [2], 52, [52, 32], 12, [0, 1]),
    (8, [2], 53, [53, 32], 12, [0, 1]), (8, [2], 57, [57, 20], 20, [0, 1]),
    (8, [2], 56, [56, 20], 20, [0, 1]), (8, [48], 11, [17, 31, 46], 8, [0, 1, 0]),
    (8, [48], 10, [16, 31, 46], 8, [0, 1, 0]), (6, [0], 53, [6, 3, 45], 12, [1, 0, 1]),
    (6, [0], 52, [7, 2, 45], 12, [1, 0, 1]), (6, [0], 55, [7, 10, 24], 16, [0, 1]),
    (6, [0], 54, [6, 11, 24], 16, [0, 1]), (6, [0], 57, [13, 10, 18], 20, [0, 1]),
    (6, [0], 56, [12, 11, 18], 20, [0, 1]), (8, [48], 16, [22, 25, 46], 12, [0, 1, 0]),
    (8, [48], 17, [23, 25, 46], 12, [0, 1, 0]), (8, [48], 17, [23, 18, 11], 8, [1, 0]),
    (8, [48], 16, [22, 18, 11], 8, [1, 0]), (8, [48], 5, [15, 44, 46], 4, [0, 1, 0]),
    (8, [48], 4, [14, 44, 46], 4, [0, 1, 0]), (6, [0], 56, [19, 46, 24], 20, [0, 1, 0]),
    (6, [0], 57, [18, 47, 24], 20, [0, 1, 0]), (6, [0], 54, [13, 46, 30], 16, [0, 1, 0]),
    (6, [0], 55, [12, 47, 30], 16, [0, 1, 0]), (8, [48], 11, [17, 24, 11], 4, [1, 0]),
    (8, [48], 10, [16, 24, 11], 4, [1, 0]), (8, [48], 53, [55, 56], 12, [1, 0, 2, 1]),
    (8, [48], 52, [54, 56], 12, [1, 0, 2, 1]), (8, [48], 54, [56, 54], 16, [1, 0, 2, 1]),
    (8, [48], 55, [57, 54], 16, [1, 0, 2, 1]), (8, [48], 51, [53, 58], 8, [1, 0, 2, 1]),
    (8, [48], 50, [52, 58], 8, [1, 0, 2, 1]), (6, [0, 3], 62, [30, 8, 51], 24, [1, 0, 2, 1, 2]),
    (6, [0, 3], 63, [31, 9, 51], 24, [1, 0, 2, 1, 2]),
    (8, [48, 3], 4, [53, 38, 46], 4, [0, 1, 0, 2, 1]),
    (8, [48, 2], 5, [52, 38, 46], 4, [0, 1, 0, 2, 1]),
    (4, [0, 0, 48], 39, [18, 13, 2, 9, 8], 16, [3, 2, 1, 0, 2, 1, 2, 3, 2])]

/-- Relations between words on every disc with `m` arcs on its rim: the number `m`, a word `u`, its
last letter `g`, another word `v`, and the picture `s` in which the disc appears then; `s = 32` if
the first word makes no part of a diagram with the least number of crossings. -/
def relationList : List (ℕ × List ℕ × ℕ × List ℕ × ℕ) :=
  orderList.map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1)) ++
    [(4, [], 2, [14], 2), (4, [0], 14, [12, 14], 12), (6, [0, 14], 8, [18, 14, 8], 16),
      (6, [0, 3], 47, [31, 9, 4], 20), (4, [0], 22, [], 32), (4, [0], 23, [], 32),
      (4, [2], 8, [], 32), (6, [0], 2, [], 32), (6, [0], 10, [], 32), (8, [2], 3, [], 32),
      (8, [2], 4, [], 32), (6, [2], 11, [20, 11], 8), (8, [2, 8], 11, [26, 8, 11], 12),
      (6, [2, 8], 8, [], 32)]

/-- Words that add the same crossings in different orders, with clasps as letters. -/
theorem equates_of_exchangeAll {A : Disc} {k m : ℕ} (hA : A.IsGrown k) (hm : A.rim.length = m)
    {u v js : List ℕ} {g s : ℕ} (hu : CanReadAll m (u ++ [g])) (hv : CanReadAll m v)
    (hf : Fits m ((u ++ [g]).flatMap spell)) (hs : s < 32)
    (h : exchangeAll m ((u ++ [g]).flatMap spell) js = some (v.flatMap spell, s)) :
    Equates A u g v s := by
  obtain ⟨w, i, hw⟩ : ∃ w i, (u ++ [g]).flatMap spell = w ++ [i] := by
    rcases lt_or_ge g 48 with hg | hg
    · exact ⟨u.flatMap spell, g, by simp [spell, hg]⟩
    · exact ⟨u.flatMap spell ++ [6 * (g / 2 - 24) + g % 2], 11 - g % 2, by
        rw [List.flatMap_append, List.flatMap_singleton, spell, if_neg hg.not_gt]; simp⟩
  rw [hw] at h hf
  subst hm
  exact (isRelation_exchangeAll hf h hs A k hA rfl).equates hw hu hv

/-- The crossings of the words in the first list can be added in both orders. -/
theorem equates_of_mem_orderList {r : ℕ × List ℕ × ℕ × List ℕ × ℕ × List ℕ} (h : r ∈ orderList)
    {A : Disc} {k : ℕ} (hA : A.IsGrown k) (hm : A.rim.length = r.1) :
    Equates A r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 := by
  have key : ∀ r ∈ orderList, CanReadAll r.1 (r.2.1 ++ [r.2.2.1]) ∧ CanReadAll r.1 r.2.2.2.1 ∧
      Fits r.1 ((r.2.1 ++ [r.2.2.1]).flatMap spell) ∧ r.2.2.2.2.1 < 32 ∧
      exchangeAll r.1 ((r.2.1 ++ [r.2.2.1]).flatMap spell) r.2.2.2.2.2 =
        some (r.2.2.2.1.flatMap spell, r.2.2.2.2.1) := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := key r h
  exact equates_of_exchangeAll hA hm h1 h2 h3 h4 h5

/-- **The relations of the list hold** on every disc with the given number of arcs on its rim. -/
theorem equates_of_mem_relationList {r : ℕ × List ℕ × ℕ × List ℕ × ℕ} (h : r ∈ relationList)
    {A : Disc} {k : ℕ} (hA : A.IsGrown k) (hm : A.rim.length = r.1) :
    Equates A r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := by
  have key : ∀ {m : ℕ} {u : List ℕ} {g : ℕ} {v : List ℕ} {s : ℕ}, A.rim.length = m →
      IsRelation m u g v s → CanReadAll m (u ++ [g]) → CanReadAll m v →
        (u ++ [g]).flatMap spell = u ++ [g] → v.flatMap spell = v → Equates A u g v s := by
    rintro _ u g v s rfl h h1 h2 h3 h4
    refine Relates.equates ?_ h3 h1 h2
    rw [h4]
    exact h A k hA rfl
  rcases List.mem_append.1 h with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    exact equates_of_mem_orderList hr hA hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key hm (isRelation_flype rfl) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_pass_two (h := 0) (by norm_num)) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_pass_three (h := 0) (by norm_num)) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_of_areSameDrawing (by decide +kernel)) (by decide) (by decide) rfl
        rfl
    · exact key hm (isRelation_summand rfl rfl) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_summand rfl rfl) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_hanging rfl) (by decide) (by decide) rfl rfl
    iterate 4
      exact key hm (isRelation_of_areShrinking (by decide)) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_joining_two (h := 2) rfl) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_joining_three (h := 2) rfl) (by decide) (by decide) rfl rfl
    · exact key hm (isRelation_hanging_three (h := 2) rfl) (by decide) (by decide) rfl rfl

end RefinedNotions.JonesUnknot
