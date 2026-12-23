/-
Crossings of a word that are exchanged one after the other.
-/
import Canon.JonesUnknot.Proofs.Halves.SameDrawing

/-!
# Chains of exchanges

Neighbouring letters of a word on the rim of a disc can be exchanged if both crossings meet the disc
that the letters before them make.  The letters behind them are then read on another picture of the
same disc.  Several exchanges, one after the other, may lead to a word that never has as many arcs
on the rim as the words between.

## Main definitions

* `RefinedNotions.JonesUnknot.turnWord`: a word on a picture of a disc.
* `RefinedNotions.JonesUnknot.exchangeAt`, `RefinedNotions.JonesUnknot.exchangeAll`: the word after an
  exchange, and after several.

## Main results

* `RefinedNotions.JonesUnknot.foldl_act_turn`: a word on a picture of a disc is a word on the disc.
* `RefinedNotions.JonesUnknot.isRelation_exchangeAll`: chains of exchanges are relations.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The number of arcs on the rim of a disc after a word, if there were `m` arcs before. -/
def endsAfterWord (m : ℕ) (w : List ℕ) : ℕ := w.foldl (fun m i => m + 2 - 2 * (i % 6 / 2)) m

/-- The word on a disc with `m` arcs on its rim that a word on its picture `s` stands for, and the
picture that is left when it has been read. -/
def turnWord : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | _, s, [] => ([], s)
  | m, s, i :: w =>
    let v := turnWord (m + 2 - 2 * (i % 6 / 2)) (turnAfter m s i) w
    (turnedLetter m s i :: v.1, v.2)

/-- The word that arises when the letters at the places `j` and `j + 1` of a word are exchanged, and
the picture in which the same disc appears. -/
def exchangeAt : ℕ → List ℕ → ℕ → Option (List ℕ × ℕ)
  | m, h :: g :: w, 0 => (exchangeLetters m h g).map fun x =>
      let v := turnWord (endsAfterWord m [h, g]) x.2.2 w
      (x.1 :: x.2.1 :: v.1, v.2)
  | m, h :: w, j + 1 => (exchangeAt (m + 2 - 2 * (h % 6 / 2)) w j).map fun x => (h :: x.1, x.2)
  | _, _, _ => none

/-- The word that arises when letters are exchanged at each of the places `js`, one after the other,
and the picture in which the same disc appears. -/
def exchangeAll (m : ℕ) : List ℕ → List ℕ → Option (List ℕ × ℕ)
  | w, [] => some (w, 0)
  | w, j :: js => (exchangeAt m w j).bind fun x =>
      (exchangeAll m x.1 js).map fun y => (y.1, turnMul (endsAfterWord m w) y.2 x.2)

namespace Disc

/-- The number of arcs on the rim after a word. -/
theorem length_rim_foldl_act : ∀ (w : List ℕ) {A : Disc}, Fits A.rim.length w →
    (w.foldl act A).rim.length = endsAfterWord A.rim.length w
  | [], _, _ => rfl
  | i :: w, A, h => by
    have h1 := length_rim_act h.1 i
    have h2 := length_rim_foldl_act w (A := A.act i) (by rw [h1]; exact h.2)
    rw [h1] at h2
    exact h2

end Disc

/-- Words on pictures of a disc can be read on the disc. -/
theorem fits_turnWord : ∀ (w : List ℕ) (m s : ℕ), Fits m (turnWord m s w).1 ↔ Fits m w
  | [], _, _ => Iff.rfl
  | i :: w, m, s => by
    rw [turnWord, Fits, Fits, turnedLetter_mod_div]
    exact and_congr_right fun _ => fits_turnWord w _ _

/-- **A word on a picture of a disc is a word on the disc.**  It leads to a picture of the disc that
arises. -/
theorem foldl_act_turn : ∀ (w : List ℕ) {A : Disc} (s : ℕ), A.IsWellFormed → Fits A.rim.length w →
    w.foldl act (A.turn s) ≈
      ((turnWord A.rim.length s w).1.foldl act A).turn (turnWord A.rim.length s w).2
  | [], _, _, _, _ => Setoid.refl _
  | i :: w, A, s, hA, hw => by
    have hl : (A.act (turnedLetter A.rim.length s i)).rim.length =
        A.rim.length + 2 - 2 * (i % 6 / 2) := by
      rw [length_rim_act hw.1, turnedLetter_mod_div]
    have h1 := turn_act hA hw.1 s i
    have h2 := foldl_act_turn w (turnAfter A.rim.length s i)
      (hA.act (turnedLetter A.rim.length s i)) (by rw [hl]; exact hw.2)
    rw [hl] at h2
    refine Setoid.trans (foldl_act_equiv w ((hA.turn s).act i) ((hA.act _).turn _) h1 ?_) h2
    rw [length_rim_act (by rw [length_rim_turn]; exact hw.1), length_rim_turn]
    exact hw.2

/-- An exchange makes the same disc, up to its picture. -/
theorem foldl_act_exchangeAt : ∀ (w : List ℕ) (j : ℕ) {A : Disc} {v : List ℕ} {s : ℕ},
    A.IsWellFormed → Fits A.rim.length w → exchangeAt A.rim.length w j = some (v, s) →
      Fits A.rim.length v ∧ w.foldl act A ≈ (v.foldl act A).turn s
  | [], j, _, _, _, _, _, h => by simp [exchangeAt] at h
  | [_], 0, _, _, _, _, _, h => by simp [exchangeAt] at h
  | h :: g :: w, 0, A, v, s, hA, hw, H => by
    rw [exchangeAt, Option.map_eq_some_iff] at H
    obtain ⟨⟨h', g', t⟩, h1, h2⟩ := H
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨h3, h4⟩ := fits_exchangeLetters h1
    have h5 := act_act_equiv hA h1
    have e := length_rim_foldl_act [h, g] h3
    have e' := length_rim_foldl_act [h', g'] h4
    simp only [List.foldl_cons, List.foldl_nil] at e e'
    have e1 : endsAfterWord A.rim.length [h', g'] = endsAfterWord A.rim.length [h, g] := by
      rw [← e', ← e, h5.1, length_rim_turn]
    have hw' : Fits (endsAfterWord A.rim.length [h, g]) w := hw.2.2
    have h6 := foldl_act_turn w (A := (A.act h').act g') t ((hA.act _).act _) (by
      rwa [e', e1])
    rw [e', e1] at h6
    refine ⟨⟨h4.1, h4.2.1, ?_⟩, Setoid.trans (foldl_act_equiv w ((hA.act _).act _)
      (((hA.act _).act _).turn _) h5 (by rwa [e])) h6⟩
    change Fits (endsAfterWord A.rim.length [h', g']) _
    rw [e1, fits_turnWord]
    exact hw'
  | h :: w, j + 1, A, v, s, hA, hw, H => by
    rw [exchangeAt, Option.map_eq_some_iff] at H
    · obtain ⟨⟨v', t⟩, h1, h2⟩ := H
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have e := length_rim_act hw.1 h
      obtain ⟨h3, h4⟩ := foldl_act_exchangeAt w j (A := A.act h) (hA.act h) (by rw [e]; exact hw.2)
        (by rw [e]; exact h1)
      exact ⟨⟨hw.1, by rwa [e] at h3⟩, h4⟩

/-- A chain of exchanges makes the same disc, up to its picture. -/
theorem foldl_act_exchangeAll : ∀ (js w : List ℕ) {A : Disc} {v : List ℕ} {s : ℕ},
    A.IsWellFormed → Fits A.rim.length w → exchangeAll A.rim.length w js = some (v, s) →
      Fits A.rim.length v ∧ w.foldl act A ≈ (v.foldl act A).turn s
  | [], w, A, v, s, _, hw, h => by
    simp only [exchangeAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hw, ?_⟩
    rw [show (0 : ℕ) = 4 * 0 from rfl, turn_four_mul, Disc.rotate, List.rotate_zero]
  | j :: js, w, A, v, s, hA, hw, h => by
    rw [exchangeAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u, t⟩, h1, h2⟩ := h
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨⟨v', t'⟩, h2, h3⟩ := h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨h4, h5⟩ := foldl_act_exchangeAt w j hA hw h1
    obtain ⟨h6, h7⟩ := foldl_act_exchangeAll js u hA h4 h2
    refine ⟨h6, Setoid.trans h5 ?_⟩
    have h8 := (turn_equiv_turn_iff t).2 h7
    have h9 : (v'.foldl act A).rim.length = endsAfterWord A.rim.length w := by
      rw [← length_rim_foldl_act w hw, h5.1, length_rim_turn, h7.1, length_rim_turn]
    rwa [turn_turn, h9] at h8

/-- **Chains of exchanges are relations** between words: the letters at the places `js` and the
places behind them are exchanged, one pair after the other. -/
theorem isRelation_exchangeAll {m : ℕ} {u : List ℕ} {g : ℕ} {js v : List ℕ} {s : ℕ}
    (hw : Fits m (u ++ [g])) (h : exchangeAll m (u ++ [g]) js = some (v, s)) (hs : s < 32) :
    IsRelation m u g v s := by
  rintro A _ hA rfl
  obtain ⟨h1, h2⟩ := foldl_act_exchangeAll js _ hA.isWellFormed hw h
  rw [List.foldl_append] at h2
  exact ⟨hw, h1, fun _ => h2, fun h => absurd hs h.not_gt⟩

end RefinedNotions.JonesUnknot
