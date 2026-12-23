import Canon.Lemmas.Braid.BlockTwist
import Canon.Lemmas.Braid.ShuffleWord

/-!
# Words for block twists

A word, with letters indexed by natural numbers, for the block twist `W_v` of a sequence `v` of
zeros and ones (`Garside.blockTwist`), so that the complex of Rouquier of `W_v` can be formed on
any number of strands.

## Main definitions

* `Garside.blockTwistWord v`: the word of `W_v`, built from the left end of `v` to its right
  end as `W_v` is.

## Main results

* `Garside.evalWord_blockTwistWord`: the value of the word is the block twist.
* `Garside.mem_blockTwistWord`: its letters are crossings of the first `|v|` strands.
-/

namespace Garside

variable {G : Type*} [Group G]

/-- The word of the block twist of the sequence whose letters are listed from the last to the
first. -/
def blockTwistWordAux : List Bool → List (ℕ × Bool)
  | [] => []
  | true :: u => ascWord (u.count true) (u.count false) ++ blockTwistWordAux u ++
      invWord (ascWord (u.count true) (u.count false))
  | false :: u => jmWord 0 u.length ++ blockTwistWordAux u

/-- A word for the block twist `W_v` of a sequence `v` of zeros (`false`) and ones (`true`): a
one at the end of a sequence with `ℓ` ones and `k` zeros conjugates the word by
`s ℓ ⋯ s (ℓ + k - 1)`, and a zero at the end of a sequence of length `n` puts the word of the
Young–Jucys–Murphy element of the strand `n` in front. -/
def blockTwistWord (v : List Bool) : List (ℕ × Bool) :=
  blockTwistWordAux v.reverse

@[simp]
theorem blockTwistWord_nil : blockTwistWord [] = [] := rfl

theorem blockTwistWord_append_true (v : List Bool) :
    blockTwistWord (v ++ [true]) =
      ascWord (v.count true) (v.count false) ++ blockTwistWord v ++
        invWord (ascWord (v.count true) (v.count false)) := by
  simp [blockTwistWord, blockTwistWordAux]

theorem blockTwistWord_append_false (v : List Bool) :
    blockTwistWord (v ++ [false]) = jmWord 0 v.length ++ blockTwistWord v := by
  simp [blockTwistWord, blockTwistWordAux]

/-- The value of the word of `W_v` is the block twist. -/
@[simp]
theorem evalWord_blockTwistWord (s : ℕ → G) (v : List Bool) :
    evalWord s (blockTwistWord v) = blockTwist s v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    cases b
    · rw [blockTwistWord_append_false, evalWord_append, ih, evalWord_jmWord,
        blockTwist_append_false]
    · rw [blockTwistWord_append_true, evalWord_append, evalWord_append, ih, evalWord_invWord,
        evalWord_ascWord, blockTwist_append_true]

/-- The letters of the word of `W_v` are crossings of the strands `0, …, |v| - 1`. -/
theorem mem_blockTwistWord {v : List Bool} {x : ℕ × Bool} (hx : x ∈ blockTwistWord v) :
    x.1 + 1 < v.length := by
  induction v using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton v b ih =>
    have hsum := List.count_true_add_count_false v
    rw [List.length_append, List.length_singleton]
    cases b
    · rw [blockTwistWord_append_false, List.mem_append] at hx
      rcases hx with hx | hx
      · have := mem_jmWord hx
        omega
      · have := ih hx
        omega
    · rw [blockTwistWord_append_true, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · have := mem_ascWord.1 hx
        omega
      · have := ih hx
        omega
      · obtain ⟨y, hy, rfl⟩ := mem_invWord.1 hx
        have := mem_ascWord.1 hy
        simp only
        omega

end Garside
