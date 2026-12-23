import Canon.Lemmas.Braid.ShuffleTwist
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Range

/-!
# Words in a family of elements of a group

Let `s : ℕ → G` be a family in a group, `s i` being the crossing of the strands `i` and `i + 1`.
A word is a list of letters `(i, e)`, the letter `(i, true)` standing for `s i` and `(i, false)`
for its inverse. Adding a strand on the right of a braid does not change its word, and adding
`r` strands on its left raises the indices of its letters by `r`, so that horizontal
concatenation of braids needs no change of group.

This file gives words for the runs and the Young–Jucys–Murphy elements of
`Canon.Lemmas.Braid.ShuffleTwist`, so that the complexes of Rouquier, which are attached to
words, can be formed for them.

## Main definitions

* `Garside.evalWord s w`: the value of the word `w` in the family `s`.
* `Garside.shiftWord r w`, `Garside.invWord w`: the word on strands moved `r` places to the
  right, and the inverse word.
* `Garside.ascWord a j`, `Garside.descWord a j`, `Garside.jmWord a j`: words whose values are
  `ascRun s a j`, `descRun s a j` and `jucysMurphy s a j`.

## Main results

* `Garside.evalWord_shiftWord`, `Garside.evalWord_invWord`: the values of the moved word and of
  the inverse word.
* `Garside.evalWord_ascWord`, `Garside.evalWord_descWord`, `Garside.evalWord_jmWord`: the values
  of the words of the runs and of the Young–Jucys–Murphy elements.
-/

namespace Garside

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

/-! ### Words and their values -/

/-- The value of a letter in a family: `(i, true)` is `s i` and `(i, false)` is its inverse. -/
def evalLetter (s : ℕ → G) (x : ℕ × Bool) : G :=
  if x.2 then s x.1 else (s x.1)⁻¹

/-- The value of a word in a family `s`: the product of the values of its letters, the first
letter on the left. -/
def evalWord (s : ℕ → G) (w : List (ℕ × Bool)) : G :=
  (w.map (evalLetter s)).prod

@[simp]
theorem evalLetter_true (s : ℕ → G) (i : ℕ) : evalLetter s (i, true) = s i := rfl

@[simp]
theorem evalLetter_false (s : ℕ → G) (i : ℕ) : evalLetter s (i, false) = (s i)⁻¹ := rfl

@[simp]
theorem evalWord_nil (s : ℕ → G) : evalWord s [] = 1 := rfl

@[simp]
theorem evalWord_cons (s : ℕ → G) (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    evalWord s (x :: w) = evalLetter s x * evalWord s w := by
  simp [evalWord]

@[simp]
theorem evalWord_append (s : ℕ → G) (w w' : List (ℕ × Bool)) :
    evalWord s (w ++ w') = evalWord s w * evalWord s w' := by
  simp [evalWord]

theorem evalWord_singleton (s : ℕ → G) (x : ℕ × Bool) : evalWord s [x] = evalLetter s x := by
  simp

/-- The word on the strands moved `r` places to the right: every index is raised by `r`. -/
def shiftWord (r : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.map fun x => (x.1 + r, x.2)

@[simp]
theorem shiftWord_nil (r : ℕ) : shiftWord r [] = [] := rfl

@[simp]
theorem shiftWord_cons (r : ℕ) (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    shiftWord r (x :: w) = (x.1 + r, x.2) :: shiftWord r w := rfl

@[simp]
theorem shiftWord_append (r : ℕ) (w w' : List (ℕ × Bool)) :
    shiftWord r (w ++ w') = shiftWord r w ++ shiftWord r w' := by
  simp [shiftWord]

theorem mem_shiftWord {r : ℕ} {w : List (ℕ × Bool)} {y : ℕ × Bool} :
    y ∈ shiftWord r w ↔ ∃ x ∈ w, (x.1 + r, x.2) = y := by
  simp [shiftWord]

/-- The value of a shifted word is the value of the word in the shifted family. -/
theorem evalWord_shiftWord (s : ℕ → G) (r : ℕ) (w : List (ℕ × Bool)) :
    evalWord s (shiftWord r w) = evalWord (fun i => s (i + r)) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [shiftWord_cons, evalWord_cons, evalWord_cons, ih]
    rfl

/-- The inverse word: the letters in the opposite order, each one inverted. -/
def invWord (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (w.map fun x => (x.1, !x.2)).reverse

@[simp]
theorem invWord_nil : invWord [] = [] := rfl

theorem invWord_cons (x : ℕ × Bool) (w : List (ℕ × Bool)) :
    invWord (x :: w) = invWord w ++ [(x.1, !x.2)] := by
  simp [invWord]

theorem mem_invWord {w : List (ℕ × Bool)} {y : ℕ × Bool} :
    y ∈ invWord w ↔ ∃ x ∈ w, (x.1, !x.2) = y := by
  simp [invWord]

/-- The value of the inverse word is the inverse of the value. -/
@[simp]
theorem evalWord_invWord (s : ℕ → G) (w : List (ℕ × Bool)) :
    evalWord s (invWord w) = (evalWord s w)⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [invWord_cons, evalWord_append, ih, evalWord_singleton, evalWord_cons, mul_inv_rev]
    congr 1
    obtain ⟨i, e⟩ := x
    cases e <;> simp [evalLetter]

/-! ### Runs -/

/-- The ascending word `s a * s (a + 1) * ⋯ * s (a + j - 1)`. As a braid on the strands
`a, …, a + j` it carries the strand `a` across the `j` strands on its right. -/
def ascWord (a j : ℕ) : List (ℕ × Bool) :=
  (List.range' a j).map fun i => (i, true)

/-- The descending word `s (a + j - 1) * ⋯ * s (a + 1) * s a`. -/
def descWord (a j : ℕ) : List (ℕ × Bool) :=
  (List.range' a j).reverse.map fun i => (i, true)

@[simp]
theorem descWord_zero (a : ℕ) : descWord a 0 = [] := rfl

theorem ascWord_succ (a j : ℕ) : ascWord a (j + 1) = ascWord a j ++ [(a + j, true)] := by
  simp [ascWord, List.range'_1_concat]

theorem descWord_succ (a j : ℕ) : descWord a (j + 1) = (a + j, true) :: descWord a j := by
  simp [descWord, List.range'_1_concat]

/-- The descending word is the ascending word read backwards. -/
theorem reverse_ascWord (a j : ℕ) : (ascWord a j).reverse = descWord a j := by
  simp [ascWord, descWord, List.map_reverse]

theorem mem_ascWord {a j : ℕ} {x : ℕ × Bool} :
    x ∈ ascWord a j ↔ a ≤ x.1 ∧ x.1 < a + j ∧ x.2 = true := by
  obtain ⟨i, e⟩ := x
  simp only [ascWord, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', rfl, rfl⟩
    exact ⟨hi'.1, hi'.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, ⟨h1, h2⟩, rfl, h3.symm⟩

theorem mem_descWord {a j : ℕ} {x : ℕ × Bool} :
    x ∈ descWord a j ↔ a ≤ x.1 ∧ x.1 < a + j ∧ x.2 = true := by
  rw [← reverse_ascWord, List.mem_reverse, mem_ascWord]

theorem shiftWord_descWord (r a j : ℕ) : shiftWord r (descWord a j) = descWord (a + r) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [descWord_succ, shiftWord_cons, ih, descWord_succ]; simp [add_right_comm]

/-- The value of the ascending word is the ascending run. -/
@[simp]
theorem evalWord_ascWord (s : ℕ → G) (a j : ℕ) : evalWord s (ascWord a j) = ascRun s a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ascWord_succ, evalWord_append, ih, ascRun_succ]; simp

/-- The value of the descending word is the descending run. -/
@[simp]
theorem evalWord_descWord (s : ℕ → G) (a j : ℕ) : evalWord s (descWord a j) = descRun s a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [descWord_succ, evalWord_cons, ih, descRun_succ]; simp

/-! ### Young–Jucys–Murphy elements -/

/-- A word for the Young–Jucys–Murphy element of the strand `a + j`, which runs around the `j`
strands on its left: `(s (a + j - 1) ⋯ s a) * (s a ⋯ s (a + j - 1))`. -/
def jmWord (a j : ℕ) : List (ℕ × Bool) :=
  descWord a j ++ ascWord a j

/-- The value of the word `jmWord a j` is the Young–Jucys–Murphy element. -/
@[simp]
theorem evalWord_jmWord (s : ℕ → G) (a j : ℕ) : evalWord s (jmWord a j) = jucysMurphy s a j := by
  rw [jmWord, evalWord_append, evalWord_descWord, evalWord_ascWord, jucysMurphy]

theorem mem_jmWord {a j : ℕ} {x : ℕ × Bool} (hx : x ∈ jmWord a j) :
    a ≤ x.1 ∧ x.1 < a + j ∧ x.2 = true := by
  rw [jmWord, List.mem_append] at hx
  exact hx.elim mem_descWord.1 mem_ascWord.1

end Garside
