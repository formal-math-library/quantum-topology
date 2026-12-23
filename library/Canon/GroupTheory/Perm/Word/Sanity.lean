import Canon.GroupTheory.Perm.Word
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

namespace PermWord.Sanity

open List Equiv

/-- The defining property: the permutation of the tuple `I = (i_1, …, i_n)` sends `j` to the
`j`-th entry `i_j`. -/
theorem ofWord_apply_eq_getElem {n : ℕ} (w : List (Fin n)) (h : w.IsWord) (j : Fin n) :
    Equiv.Perm.ofWord w h j = w[(j : ℕ)]'(by rw [h.length_eq]; exact j.isLt) :=
  rfl

/-- The tuple `(2, 3, 1)` (here `[1, 2, 0]`, counting from `0`) has distinct entries, so it lies
in `S_3`. -/
theorem isWord_cycle : List.IsWord ([1, 2, 0] : List (Fin 3)) := by
  refine ⟨by decide, fun a => ?_⟩
  fin_cases a <;> simp

/-- The permutation with one-line notation `(2, 3, 1)` sends `1 ↦ 2`, `2 ↦ 3`, `3 ↦ 1`
(counting from `0`: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`). It is not its own inverse, so this separates
the convention `j ↦ i_j` from the convention `i_j ↦ j`, and from reading the tuple backwards. -/
theorem ofWord_cycle_apply :
    Equiv.Perm.ofWord ([1, 2, 0] : List (Fin 3)) isWord_cycle 0 = 1 ∧
      Equiv.Perm.ofWord ([1, 2, 0] : List (Fin 3)) isWord_cycle 1 = 2 ∧
      Equiv.Perm.ofWord ([1, 2, 0] : List (Fin 3)) isWord_cycle 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The inverse of the permutation `(2, 3, 1)` is the permutation `(3, 1, 2)`: it sends the
first letter to the third. -/
theorem ofWord_cycle_symm_apply :
    (Equiv.Perm.ofWord ([1, 2, 0] : List (Fin 3)) isWord_cycle).symm 0 = 2 := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- The one-line notation of a permutation `π` is the tuple `(π(1), …, π(k))`, and the
permutation of that tuple is `π` again. -/
theorem ofWord_ofFn {n : ℕ} (o : Equiv.Perm (Fin n)) :
    Equiv.Perm.ofWord (List.ofFn o) (List.isWord_ofFn o) = o :=
  Equiv.Perm.ext_ofFn (Equiv.Perm.ofFn_ofWord _ _)

/-- Tuples with distinct entries and permutations correspond bijectively: the map sending a
permutation to its one-line notation is a bijection onto the words, inverse to `ofWord`. -/
theorem exists_equiv_ofWord (n : ℕ) :
    ∃ e : {w : List (Fin n) // w.IsWord} ≃ Equiv.Perm (Fin n),
      (∀ w, e w = Equiv.Perm.ofWord w.1 w.2) ∧ ∀ o, (e.symm o).1 = List.ofFn o :=
  ⟨{ toFun := fun w => Equiv.Perm.ofWord w.1 w.2
     invFun := fun o => ⟨List.ofFn o, List.isWord_ofFn o⟩
     left_inv := fun w => Subtype.ext (Equiv.Perm.ofFn_ofWord w.1 w.2)
     right_inv := fun o => ofWord_ofFn o }, fun _ => rfl, fun _ => rfl⟩

/-- The source's criterion: an `n`-tuple with entries in `[n]` lies in `S_n` exactly when its
entries are pairwise distinct. -/
theorem isWord_iff_nodup_of_length_eq {n : ℕ} (w : List (Fin n)) (hw : w.length = n) :
    w.IsWord ↔ w.Nodup := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun a => ?_⟩⟩
  have hcard : w.toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup h, hw, Fintype.card_fin]
  have huniv : w.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.1 (huniv ▸ Finset.mem_univ a)

/-- A tuple with a repeated entry does not lie in `S_n`: `(1, 1, 2) ∉ S_3`. -/
theorem not_isWord_of_repeat : ¬ List.IsWord ([0, 0, 1] : List (Fin 3)) :=
  fun h => absurd h.1 (by decide)

/-- A tuple that is too short does not lie in `S_n`, though its entries are distinct. -/
theorem not_isWord_of_short : ¬ List.IsWord ([0] : List (Fin 2)) :=
  fun h => absurd h.length_eq (by decide)

/-- The increasing tuple `(1, 2, …, n)` is the one-line notation of the identity. -/
theorem ofWord_finRange (n : ℕ) (h : (List.finRange n).IsWord) :
    Equiv.Perm.ofWord (List.finRange n) h = 1 := by
  apply Equiv.Perm.ext_ofFn
  rw [Equiv.Perm.ofFn_ofWord, Equiv.Perm.coe_one, List.ofFn_id]

/-- The tuple `(2, 1)` is the one-line notation of the transposition. -/
theorem ofWord_swap (h : List.IsWord ([1, 0] : List (Fin 2))) :
    Equiv.Perm.ofWord ([1, 0] : List (Fin 2)) h = Equiv.swap 0 1 := by
  ext j
  fin_cases j <;> rfl

/-- One-line notation of a product: the tuple of `σ ∘ τ` is the tuple of `τ` with `σ` applied
to each entry. -/
theorem ofFn_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    List.ofFn (σ * τ : Equiv.Perm (Fin n)) = (List.ofFn τ).map σ := by
  rw [List.map_ofFn]
  rfl

/-- There are `n!` tuples in `S_n`. -/
theorem natCard_isWord (n : ℕ) : Nat.card {w : List (Fin n) // w.IsWord} = n.factorial := by
  obtain ⟨e, -⟩ := exists_equiv_ofWord n
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end PermWord.Sanity

namespace WordComp.Sanity

open List

/-- Block sizes `j_1 = 2`, `j_2 = 1`: the letters are `{0, 1, 2}`, the first block is `{0, 1}`
and the second is `{2}`. -/
def twoOne : Fin 2 → ℕ
  | 0 => 2
  | 1 => 1

/-- Words on the two blocks of `twoOne`: `v_1 = 1 0` and `v_2 = 0`. -/
def twoOneWords : ∀ i : Fin 2, List (Fin (twoOne i))
  | 0 => ([1, 0] : List (Fin 2))
  | 1 => ([0] : List (Fin 1))

/-- Block sizes `j_1 = 1`, `j_2 = 2`, `j_3 = 1`: the letters are `{0, 1, 2, 3}`, the blocks are
`{0}`, `{1, 2}` and `{3}`. -/
def oneTwoOne : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

/-- Words on the three blocks of `oneTwoOne`: `v_1 = 0`, `v_2 = 1 0` and `v_3 = 0`. -/
def oneTwoOneWords : ∀ i : Fin 3, List (Fin (oneTwoOne i))
  | 0 => ([0] : List (Fin 1))
  | 1 => ([1, 0] : List (Fin 2))
  | 2 => ([0] : List (Fin 1))

/-- The data of the first example are words: `w = 2 1` on the block labels, and each `v_i` on
its block. -/
theorem isWord_twoOne :
    List.IsWord ([1, 0] : List (Fin 2)) ∧ ∀ i, List.IsWord (twoOneWords i) := by
  refine ⟨⟨by decide, by decide⟩, fun i => ?_⟩
  fin_cases i
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Blocks `{0, 1}` and `{2}` visited in the order `w = 2 1`, with `v_1 = 1 0`: the second
block is written first, then the first block in the order of `v_1`, giving `2 1 0`. -/
theorem wordComp_twoOne :
    (List.wordComp twoOne [1, 0] twoOneWords).map Fin.val = [2, 1, 0] := by
  decide

/-- The same blocks visited in the order `w = 1 2`: the first block, written in the order of
`v_1 = 1 0`, then the letter `2`, giving `1 0 2`. The blocks come in the order of `w` and the
letters inside a block in the order of its own word. -/
theorem wordComp_twoOne_id :
    (List.wordComp twoOne [0, 1] twoOneWords).map Fin.val = [1, 0, 2] := by
  decide

/-- Blocks `{0}`, `{1, 2}`, `{3}` visited in the order `w = 3 1 2` (a word that is not its own
inverse), the middle block written as `2 1`: the result is `3 0 2 1`. Visiting the blocks in
the order of the inverse `2 3 1` of `w` would give `2 1 3 0`, and reading `w` backwards would
give `2 1 0 3`. -/
theorem wordComp_oneTwoOne :
    (List.wordComp oneTwoOne [2, 0, 1] oneTwoOneWords).map Fin.val = [3, 0, 2, 1] := by
  decide

/-- Blocks of size one: substituting one-letter words into `w` gives `w` back. -/
theorem wordComp_ones :
    (List.wordComp (fun _ : Fin 3 => 1) [2, 0, 1] fun _ => [0]).map Fin.val = [2, 0, 1] := by
  decide

/-- The substituted word has length `N = j_1 + ⋯ + j_k`. -/
theorem length_wordComp {k : ℕ} (js : Fin k → ℕ) {w : List (Fin k)}
    {v : ∀ i, List (Fin (js i))} (hw : w.IsWord) (hv : ∀ i, (v i).IsWord) :
    (List.wordComp js w v).length = ∑ i, js i :=
  (hw.wordComp js hv).length_eq

/-- The substituted word contains each letter of `{0, …, N-1}` exactly once. -/
theorem count_wordComp {k : ℕ} (js : Fin k → ℕ) {w : List (Fin k)}
    {v : ∀ i, List (Fin (js i))} (hw : w.IsWord) (hv : ∀ i, (v i).IsWord)
    (a : Fin (∑ i, js i)) : (List.wordComp js w v).count a = 1 :=
  List.count_eq_one_of_mem (hw.wordComp js hv).1 ((hw.wordComp js hv).2 a)

/-- No blocks visited: nothing is written. -/
theorem wordComp_nil {k : ℕ} (js : Fin k → ℕ) (v : ∀ i, List (Fin (js i))) :
    List.wordComp js [] v = [] :=
  rfl

/-- The substituted word is the concatenation of its pieces, in the order of `w`: visiting
the blocks `w₁ ++ w₂` gives the piece for `w₁` followed by the piece for `w₂`. -/
theorem wordComp_append {k : ℕ} (js : Fin k → ℕ) (w₁ w₂ : List (Fin k))
    (v : ∀ i, List (Fin (js i))) :
    List.wordComp js (w₁ ++ w₂) v = List.wordComp js w₁ v ++ List.wordComp js w₂ v :=
  List.flatMap_append

/-- The number `s_i = j_1 + ⋯ + j_{i-1}` of letters in the blocks before block `i`, as a sum
over the labels below `i`. -/
theorem sum_castLE_eq_sum_ite {k : ℕ} (js : Fin k → ℕ) (i : Fin k) :
    ∑ i' : Fin i, js (Fin.castLE i.2.le i') = ∑ i' : Fin k, if i' < i then js i' else 0 := by
  rw [← Finset.sum_filter]
  have hmap : (Finset.univ.filter fun i' : Fin k => i' < i) =
      (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb i.2.le) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩
  rw [hmap, Finset.sum_map]
  rfl

/-- The piece written down when block `i` is reached has as many letters as `v_i`, and its
`p`-th letter is `s_i + r`, where `r` is the `p`-th letter of `v_i` and
`s_i = j_1 + ⋯ + j_{i-1}`. -/
theorem wordComp_singleton {k : ℕ} (js : Fin k → ℕ) (i : Fin k) (v : ∀ i, List (Fin (js i))) :
    (List.wordComp js [i] v).length = (v i).length ∧
      ∀ (p : ℕ) (hp : p < (List.wordComp js [i] v).length) (hp' : p < (v i).length),
        (((List.wordComp js [i] v)[p]'hp : Fin (∑ i, js i)) : ℕ) =
          (∑ i' : Fin k, if i' < i then js i' else 0) + ((v i)[p]'hp' : ℕ) := by
  have hlen : (List.wordComp js [i] v).length = (v i).length := by simp [List.wordComp]
  refine ⟨hlen, fun p hp hp' => ?_⟩
  have hget : (List.wordComp js [i] v)[p]'hp = finSigmaFinEquiv ⟨i, (v i)[p]'hp'⟩ := by
    simp [List.wordComp]
  rw [hget, finSigmaFinEquiv_apply, sum_castLE_eq_sum_ite]

/-- Substituting the increasing words into the increasing word gives the increasing word
`0 1 ⋯ N-1`: the substitution of identities is the identity. -/
theorem wordComp_finRange_twoOne :
    (List.wordComp twoOne (List.finRange 2) fun i => List.finRange (twoOne i)).map Fin.val =
      [0, 1, 2] := by
  decide

end WordComp.Sanity
