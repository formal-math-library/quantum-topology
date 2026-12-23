/-
Tests for the words of cups and caps in ladder form.
-/
import Canon.FoamCategories.LadderPiece
import Canon.Lemmas.FoamCategories.Link.LadderWord
import Mathlib.Data.List.Range

/-!
# Tests for cups and caps in ladder form

The effect of a word on a sequence of labels is computed: a cup and a cap lead between the objects
of the words before and after, through labels in `0, …, n`, for all strands beside them and at
every stage that they fit.
-/

namespace FoamCat.LadderPieceSanity

/-- One letter on a sequence of labels: `E` moves `r` units from the upright `i + 1` to the
upright `i`, `F` the other way; `none` when a label leaves `0, …, n` or an upright is missing. -/
def act (n : ℕ) (e : ℤˣ × ℕ × ℕ) (l : List ℕ) : Option (List ℕ) :=
  match l[e.2.1]?, l[e.2.1 + 1]? with
  | some a, some b =>
    if e.1 = 1 then
      if e.2.2 ≤ b ∧ a + e.2.2 ≤ n then
        some ((l.set e.2.1 (a + e.2.2)).set (e.2.1 + 1) (b - e.2.2))
      else none
    else if e.2.2 ≤ a ∧ b + e.2.2 ≤ n then
      some ((l.set e.2.1 (a - e.2.2)).set (e.2.1 + 1) (b + e.2.2))
    else none
  | _, _ => none

/-- A word on a sequence of labels; the last letter acts first. -/
def actWord (n : ℕ) (w : List (ℤˣ × ℕ × ℕ)) (l : List ℕ) : Option (List ℕ) :=
  w.foldr (fun e o => o.bind (act n e)) (some l)

/-- The effect of words used in these tests is the one of `FoamCat.wordLabels`. -/
theorem actWord_eq_wordLabels (n : ℕ) (w : List (ℤˣ × ℕ × ℕ)) (l : List ℕ) :
    actWord n w l = wordLabels n w l := rfl

/-- Whether a cup leads from the object before it to the object after it. -/
def cupLands {n : ℕ} (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n)) : Bool :=
  actWord n (cupWord s p x q) (stageObject s (p ++ q)) ==
    some (stageObject s (p ++ [x, x.reverse] ++ q))

/-- Whether a cap leads from the object before it to the object after it. -/
def capLands {n : ℕ} (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n)) : Bool :=
  actWord n (capWord s p x q) (stageObject s (p ++ [x.reverse, x] ++ q)) ==
    some (stageObject s (p ++ q))

/-- Every cup lands, at every stage that it fits. -/
theorem cupLands_of_fits {n : ℕ} (s : ℕ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (hs : (p.length + q.length) / 2 < s) : cupLands s p x q = true := by
  rw [cupLands, actWord_eq_wordLabels, wordLabels_cupWord s p x q hs]
  exact beq_self_eq_true _

/-- Every cap lands, at every stage that it fits. -/
theorem capLands_of_fits {n : ℕ} (s : ℕ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (hs : (p.length + q.length) / 2 < s) : capLands s p x q = true := by
  rw [capLands, actWord_eq_wordLabels, wordLabels_capWord s p x q hs]
  exact beq_self_eq_true _

/-- A forward strand of colour `1` for `sl_4`. -/
def one : Strand 4 := ⟨1, Nat.one_pos, by omega, true⟩

/-- A backward strand of colour `2` for `sl_4`. -/
def two : Strand 4 := ⟨2, Nat.two_pos, by omega, false⟩

/-- An outermost cup and cap at stage one. -/
theorem lands_outermost :
    cupLands 1 [] one [] = true ∧ cupLands 1 [] two [] = true ∧
      capLands 1 [] one [] = true ∧ capLands 1 [] one.reverse [] = true := by
  decide +kernel

/-- A cup and a cap between strands, with labels `n` and `0` still behind them. -/
theorem lands_inner :
    cupLands 3 [two] one [two.reverse] = true ∧ cupLands 3 [one] two.reverse [one.reverse] = true ∧
      cupLands 4 [] one [two, one, one.reverse, two.reverse] = true ∧
      capLands 3 [two] one [two.reverse] = true ∧
      capLands 4 [one, two] two [two.reverse, one.reverse] = true := by
  decide +kernel

/-- At the smallest stage the word of an outermost cup is one rung, and so is that of a cap. -/
theorem words_outermost :
    cupWord 1 [] one [] = [(-1, 0, 3)] ∧ capWord 1 [] one [] = [(1, 0, 1)] := by
  decide +kernel

/-- A cup between strands: the label `n` and the label `0` pass the strand on the right, each by
one rung, and then the pair is split. -/
theorem word_inner :
    cupWord 2 [two] one [two.reverse] = [(-1, 1, 3), (-1, 2, 2), (1, 1, 2)] := by
  decide +kernel

/-- A cap beside four strands takes the label `0` past two strands and one label `n`. -/
theorem word_cap :
    capWord 4 [one, two] two [two.reverse, one.reverse] =
      [(-1, 3, 1), (-1, 2, 2), (1, 5, 4), (1, 4, 3), (1, 3, 2), (1, 2, 2)] := by
  decide +kernel

/-- A label changes places with its neighbour by a rung of the difference. -/
theorem transposeLetter_lands :
    act 4 (transposeLetter 0 4 1) [4, 1] = some [1, 4] ∧
      act 4 (transposeLetter 0 1 4) [1, 4] = some [4, 1] ∧
      act 4 (transposeLetter 0 0 2) [0, 2] = some [2, 0] := by
  decide +kernel

end FoamCat.LadderPieceSanity
