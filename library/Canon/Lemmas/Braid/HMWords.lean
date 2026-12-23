/-
The braid words of the computation of Hogancamp and Mellit.
-/
import Canon.Lemmas.Braid.BlockWord
import Canon.Lemmas.Braid.BlockCrossing

/-!
# Words for the braids of Hogancamp and Mellit

Hogancamp and Mellit compute the homology of the torus links from the complexes `C(v, w)` of two
sequences `v`, `w` of zeros and ones with equally many ones: the complex of Rouquier of a braid
made of the crossing `X_{m,n}` of two cables and of two shuffle braids, with a symmetrizer on the
strands of the ones. This file writes that braid as a word with letters indexed by natural
numbers, in the mirror image of the picture of the source: the strands of the ones are the first
strands. With `l` ones, `m` zeros in `v` and `n` zeros in `w`, and read from the symmetrizer on,
the word is

* the crossing of the cable of the `m` zero strands of `v` and the cable of the `n` zero strands
  of `w`, on the strands `l, …, l + m + n - 1`;
* the braid `B_w`, which takes the `l` one strands and the `n` zero strands of `w`, sorted with
  the ones first, to the order of `w` read backwards;
* the braid `A_v`, which sorts the first `l + m` strands, standing in the order of `v` read
  backwards, with the ones first.

The relations of the recursion of Hogancamp and Mellit become identities between these words,
which are proved here for the values of the words in an arbitrary group, on a family of elements
that satisfies the braid relations.

## Main definitions

* `Garside.blockCrossingWord a m n`: the word of the crossing of two cables, moved `a` places to
  the right.
* `Garside.hmSortWord v`, `Garside.hmUnsortWord w`: the words of `A_v` and `B_w`.
* `Garside.hmWord v w`: the word of the pair `(v, w)`.

## Main results

* `Garside.ArtinFamily.evalWord_mul_descRun`: a descending run that crosses a word moves it by
  one strand.
* `Garside.hmWord_append_true_true`: a one at the end of both sequences moves the word by one
  strand.
* `Garside.ArtinFamily.evalWord_hmWord_append_false_true`: the word of `(v0, w1)` from the word
  of `(v, 1w)`.
* `Garside.hmWord_append_true_false`, `Garside.ArtinFamily.evalWord_hmWord_true_cons_mul`: the
  word of `(v1, w0)` and the word of `(1v, w)`, each conjugated by a crossing of cables.
* `Garside.ArtinFamily.evalWord_hmWord_append_false_false`,
  `Garside.ArtinFamily.evalWord_hmWord_true_cons_true_cons`,
  `Garside.ArtinFamily.evalWord_hmWord_false_cons_false_cons`,
  `Garside.ArtinFamily.descRun_mul_evalWord_hmWord_true_cons_true_cons`: the words of `(v0, w0)`,
  `(1v, 1w)` and `(0v, 0w)` from one word.
-/

namespace Garside

variable {G : Type*} [Group G]

/-! ### Runs crossing a word -/

namespace ArtinFamily

variable {s : ℕ → G} {M : ℕ}

/-- The relations of a family in the form used for the crossing of two cables. -/
theorem rel (h : ArtinFamily s M) : _root_.ArtinFamily.Rel s M :=
  ⟨h.comm, h.braid⟩

/-- A descending run that crosses a word moves it one strand to the right. -/
theorem evalWord_mul_descRun (h : ArtinFamily s M) {a k : ℕ} (hk : a + k ≤ M)
    {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, a ≤ x.1 ∧ x.1 + 1 < a + k) :
    evalWord s u * descRun s a k = descRun s a k * evalWord s (shiftWord 1 u) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    have hi := hu (i, e) List.mem_cons_self
    have key : s i * descRun s a k = descRun s a k * s (i + 1) := h.mul_descRun hi.1 hi.2 hk
    have ih' := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
    rw [shiftWord_cons, evalWord_cons, evalWord_cons]
    cases e
    · have key' : (s i)⁻¹ * descRun s a k = descRun s a k * (s (i + 1))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, key, mul_inv_cancel_right]
      rw [evalLetter_false, evalLetter_false, mul_assoc, ih', ← mul_assoc, key', mul_assoc]
    · rw [evalLetter_true, evalLetter_true, mul_assoc, ih', ← mul_assoc, key, mul_assoc]

/-- A crossing behind a descending run, conjugated by the run, is the crossing in front of the
run that starts one strand earlier, conjugated by the inverse of that run:
`(s (p + k) * ⋯ * s (p + 1)) * s p * (s (p + k) * ⋯ * s (p + 1))⁻¹ =
(s (p + k - 1) * ⋯ * s p)⁻¹ * s (p + k) * (s (p + k - 1) * ⋯ * s p)`. -/
theorem descRun_mul_mul_inv_descRun (h : ArtinFamily s M) {p k : ℕ} (hk : p + k + 1 ≤ M) :
    descRun s (p + 1) k * s p * (descRun s (p + 1) k)⁻¹ =
      (descRun s p k)⁻¹ * s (p + k) * descRun s p k := by
  apply MulOpposite.op_injective
  have key := h.op.inv_ascRun_mul_mul_ascRun hk
  simp only [MulOpposite.op_mul, MulOpposite.op_inv, op_descRun]
  rw [← mul_assoc, ← mul_assoc]
  exact key

/-- Descending runs on disjoint sets of strands that are not neighbours commute. -/
theorem commute_descRun_of_lt (h : ArtinFamily s M) {a j b k : ℕ} (hab : a + j < b)
    (hb : b + k ≤ M) : Commute (descRun s a j) (descRun s b k) := by
  refine commute_descRun fun i hi hik => ?_
  refine (commute_descRun fun i' hi' hik' => ?_).symm
  exact (h.comm i' i (by omega) (by omega)).symm

/-- An ascending and a descending run on sets of strands that are not neighbours commute. -/
theorem commute_ascRun_descRun_of_lt (h : ArtinFamily s M) {a j b k : ℕ} (hab : a + j < b)
    (hb : b + k ≤ M) : Commute (ascRun s a j) (descRun s b k) := by
  refine commute_descRun fun i hi hik => ?_
  refine (commute_ascRun fun i' hi' hik' => ?_).symm
  exact (h.comm i' i (by omega) (by omega)).symm

/-- A descending and an ascending run on sets of strands that are not neighbours commute. -/
theorem commute_descRun_ascRun_of_lt (h : ArtinFamily s M) {a j b k : ℕ} (hab : a + j < b)
    (hb : b + k ≤ M) : Commute (descRun s a j) (ascRun s b k) := by
  refine commute_ascRun fun i hi hik => ?_
  refine (commute_descRun fun i' hi' hik' => ?_).symm
  exact (h.comm i' i (by omega) (by omega)).symm

end ArtinFamily

/-! ### The crossing of two cables -/

/-- The word of the crossing of a cable of `m` strands and a cable of `n` strands on the strands
`a, …, a + m + n - 1`: the concatenation, for `j = 0, …, m - 1`, of the descending words
`s (a + j + n - 1) ⋯ s (a + j)`. For `a = 0` it is a word of `Braid.blockCrossing m n`: above,
the cable of `n` strands is on the left; below, the cable of `m` strands is. -/
def blockCrossingWord (a : ℕ) : ℕ → ℕ → List (ℕ × Bool)
  | 0, _ => []
  | m + 1, n => blockCrossingWord a m n ++ descWord (a + m) n

@[simp]
theorem blockCrossingWord_zero_left (a n : ℕ) : blockCrossingWord a 0 n = [] := rfl

theorem blockCrossingWord_succ_left (a m n : ℕ) :
    blockCrossingWord a (m + 1) n = blockCrossingWord a m n ++ descWord (a + m) n := rfl

@[simp]
theorem blockCrossingWord_zero_right (a m : ℕ) : blockCrossingWord a m 0 = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blockCrossingWord_succ_left, ih, descWord_zero, List.append_nil]

/-- The crossing with one more strand in the first cable, the new strand crossing first. -/
theorem blockCrossingWord_succ_left' (a m n : ℕ) :
    blockCrossingWord a (m + 1) n = descWord a n ++ blockCrossingWord (a + 1) m n := by
  induction m with
  | zero => simp [blockCrossingWord]
  | succ m ih =>
    rw [blockCrossingWord_succ_left, ih, blockCrossingWord_succ_left, List.append_assoc,
      Nat.add_right_comm a 1 m]
    rfl

theorem shiftWord_blockCrossingWord (r a m n : ℕ) :
    shiftWord r (blockCrossingWord a m n) = blockCrossingWord (a + r) m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockCrossingWord_succ_left, shiftWord_append, ih, shiftWord_descWord,
      blockCrossingWord_succ_left, Nat.add_right_comm a m r]

/-- The letters of the word of the crossing are generators of the strands `a, …, a + m + n - 1`,
not inverted. -/
theorem mem_blockCrossingWord {a m n : ℕ} {x : ℕ × Bool} (hx : x ∈ blockCrossingWord a m n) :
    a ≤ x.1 ∧ x.1 + 2 ≤ a + m + n ∧ x.2 = true := by
  induction m with
  | zero => simp at hx
  | succ m ih =>
    rw [blockCrossingWord_succ_left, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨h1, h2, h3⟩ := ih hx
      exact ⟨h1, by omega, h3⟩
    · obtain ⟨h1, h2, h3⟩ := mem_descWord.1 hx
      exact ⟨by omega, by omega, h3⟩

/-- A descending run as a descending product of a shifted family. -/
theorem descRun_eq_descProd_shift (s : ℕ → G) (b n : ℕ) :
    descRun s b n = _root_.ArtinFamily.descProd (_root_.ArtinFamily.shift b s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descRun_succ, ih, _root_.ArtinFamily.descProd_succ,
      _root_.ArtinFamily.shift_apply]

/-- An ascending run as an ascending product of a shifted family. -/
theorem ascRun_eq_ascProd_shift (s : ℕ → G) (b n : ℕ) :
    ascRun s b n = ascProd (_root_.ArtinFamily.shift b s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascRun_succ, ih, ascProd_succ, _root_.ArtinFamily.shift_apply]

/-- The value of the word of the crossing of two cables is the product of descending blocks of
the shifted family. -/
theorem evalWord_blockCrossingWord (s : ℕ → G) (a m n : ℕ) :
    evalWord s (blockCrossingWord a m n) =
      _root_.ArtinFamily.blockProd (_root_.ArtinFamily.shift a s) m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockCrossingWord_succ_left, evalWord_append, ih, evalWord_descWord,
      _root_.ArtinFamily.blockProd_succ_left, _root_.ArtinFamily.shift_shift,
      descRun_eq_descProd_shift]

/-- The value of the word of the crossing of two cables on the first strands. -/
theorem evalWord_blockCrossingWord_zero (s : ℕ → G) (m n : ℕ) :
    evalWord s (blockCrossingWord 0 m n) = _root_.ArtinFamily.blockProd s m n := by
  rw [evalWord_blockCrossingWord]
  congr 1
  funext i
  rw [_root_.ArtinFamily.shift_apply, Nat.zero_add]

namespace ArtinFamily

variable {s : ℕ → G} {M : ℕ}

/-- The crossing with one more strand in the second cable, the new strand, the last of its
cable, crossing first. -/
theorem evalWord_blockCrossingWord_succ_right (h : ArtinFamily s M) {a m n : ℕ}
    (hM : a + m + n ≤ M) :
    evalWord s (blockCrossingWord a m (n + 1)) =
      ascRun s (a + n) m * evalWord s (blockCrossingWord a m n) := by
  rw [evalWord_blockCrossingWord, evalWord_blockCrossingWord,
    ((h.rel.shifted a).blockProd_succ_right (m := m) (n := n) (by omega)),
    _root_.ArtinFamily.shift_shift, ascRun_eq_ascProd_shift]

/-- The crossing with one more strand in the second cable, the new strand, the first of its
cable, crossing last. -/
theorem evalWord_blockCrossingWord_succ_right' (h : ArtinFamily s M) {a m n : ℕ}
    (hM : a + m + n ≤ M) :
    evalWord s (blockCrossingWord a m (n + 1)) =
      evalWord s (blockCrossingWord (a + 1) m n) * ascRun s a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : Commute (ascRun s a m) (descRun s (a + m + 1) n) :=
      h.commute_ascRun_descRun_of_lt (by omega) (by omega)
    rw [blockCrossingWord_succ_left, evalWord_append, ih (by omega), evalWord_descWord,
      descRun_succ', blockCrossingWord_succ_left, evalWord_append, evalWord_descWord, ascRun_succ,
      Nat.add_right_comm a 1 m]
    simp only [mul_assoc]
    rw [← mul_assoc (ascRun s a m), hc.eq, mul_assoc]

/-- A generator of the first cable passes through the crossing: above the crossing the cable
occupies the places `a + n, …, a + n + m - 1`, below it the places `a, …, a + m - 1`. -/
theorem mul_evalWord_blockCrossingWord (h : ArtinFamily s M) {a m n i : ℕ} (hi : i + 1 < m)
    (hM : a + m + n ≤ M + 1) :
    s (a + n + i) * evalWord s (blockCrossingWord a m n) =
      evalWord s (blockCrossingWord a m n) * s (a + i) := by
  have key := (h.rel.shifted a).mul_blockProd (m := m) (n := n) hi (by omega)
  rw [_root_.ArtinFamily.shift_apply, _root_.ArtinFamily.shift_apply, ← Nat.add_assoc] at key
  rw [evalWord_blockCrossingWord]
  exact key

/-- A descending run of generators of the first cable passes through the crossing. -/
theorem descRun_mul_evalWord_blockCrossingWord (h : ArtinFamily s M) {a m n k : ℕ} (hk : k < m)
    (hM : a + m + n ≤ M + 1) :
    descRun s (a + n) k * evalWord s (blockCrossingWord a m n) =
      evalWord s (blockCrossingWord a m n) * descRun s a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descRun_succ, descRun_succ, mul_assoc, ih (by omega), ← mul_assoc,
      h.mul_evalWord_blockCrossingWord (by omega) hM, mul_assoc]

/-- An ascending run of generators of the first cable passes through the crossing. -/
theorem ascRun_mul_evalWord_blockCrossingWord (h : ArtinFamily s M) {a m n k : ℕ} (hk : k < m)
    (hM : a + m + n ≤ M + 1) :
    ascRun s (a + n) k * evalWord s (blockCrossingWord a m n) =
      evalWord s (blockCrossingWord a m n) * ascRun s a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascRun_succ, ascRun_succ, mul_assoc, h.mul_evalWord_blockCrossingWord (by omega) hM,
      ← mul_assoc, ih (by omega), mul_assoc]

end ArtinFamily

/-! ### The two shuffle braids -/

/-- The word of `A_v` for the sequence `v` read backwards. -/
def hmSortAux : List Bool → List (ℕ × Bool)
  | [] => []
  | true :: u => shiftWord 1 (hmSortAux u)
  | false :: u => shiftWord 1 (hmSortAux u) ++ ascWord 0 (u.count true)

/-- The word of the braid `A_v` of a sequence `v` of zeros (`false`) and ones (`true`): it sorts
the strands, which stand in the order of `v` read backwards, with the ones first, the strands of
the ones remaining parallel, and those of the zeros as well. A one at the end of `v` adds a
strand on the left; a zero at the end adds a strand on the left that crosses the strands of the
ones. -/
def hmSortWord (v : List Bool) : List (ℕ × Bool) :=
  hmSortAux v.reverse

/-- The word of `B_w` for the sequence `w` read backwards. -/
def hmUnsortAux : List Bool → List (ℕ × Bool)
  | [] => []
  | true :: u => shiftWord 1 (hmUnsortAux u)
  | false :: u => descWord 0 (u.count true) ++ shiftWord 1 (hmUnsortAux u)

/-- The word of the braid `B_w` of a sequence `w` of zeros (`false`) and ones (`true`): it takes
the strands, sorted with the ones first, to the order of `w` read backwards; it is the word of
`A_w` read backwards. -/
def hmUnsortWord (w : List Bool) : List (ℕ × Bool) :=
  hmUnsortAux w.reverse

@[simp]
theorem hmSortWord_nil : hmSortWord [] = [] := rfl

theorem hmSortWord_append_true (v : List Bool) :
    hmSortWord (v ++ [true]) = shiftWord 1 (hmSortWord v) := by
  simp [hmSortWord, hmSortAux]

theorem hmSortWord_append_false (v : List Bool) :
    hmSortWord (v ++ [false]) = shiftWord 1 (hmSortWord v) ++ ascWord 0 (v.count true) := by
  simp [hmSortWord, hmSortAux]

@[simp]
theorem hmUnsortWord_nil : hmUnsortWord [] = [] := rfl

theorem hmUnsortWord_append_true (w : List Bool) :
    hmUnsortWord (w ++ [true]) = shiftWord 1 (hmUnsortWord w) := by
  simp [hmUnsortWord, hmUnsortAux]

theorem hmUnsortWord_append_false (w : List Bool) :
    hmUnsortWord (w ++ [false]) = descWord 0 (w.count true) ++ shiftWord 1 (hmUnsortWord w) := by
  simp [hmUnsortWord, hmUnsortAux]

/-- A zero at the head of the sequence does not change the word of `A_v`. -/
theorem hmSortWord_false_cons (v : List Bool) : hmSortWord (false :: v) = hmSortWord v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    cases b
    · rw [← List.cons_append, hmSortWord_append_false, hmSortWord_append_false, ih,
        List.count_cons_of_ne (by decide)]
    · rw [← List.cons_append, hmSortWord_append_true, hmSortWord_append_true, ih]

/-- A zero at the head of the sequence does not change the word of `B_w`. -/
theorem hmUnsortWord_false_cons (w : List Bool) : hmUnsortWord (false :: w) = hmUnsortWord w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    cases b
    · rw [← List.cons_append, hmUnsortWord_append_false, hmUnsortWord_append_false, ih,
        List.count_cons_of_ne (by decide)]
    · rw [← List.cons_append, hmUnsortWord_append_true, hmUnsortWord_append_true, ih]

/-- The letters of the word of `A_v` are generators of the strands `0, …, v.length - 1`, not
inverted. -/
theorem mem_hmSortWord {v : List Bool} {x : ℕ × Bool} (hx : x ∈ hmSortWord v) :
    x.1 + 2 ≤ v.length ∧ x.2 = true := by
  induction v using List.reverseRecOn generalizing x with
  | nil => simp at hx
  | append_singleton v b ih =>
    have hc : v.count true ≤ v.length := List.count_le_length
    rw [List.length_append, List.length_singleton]
    cases b
    · rw [hmSortWord_append_false, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := mem_shiftWord.1 hx
        exact ⟨by have := (ih hy).1; omega, (ih hy).2⟩
      · obtain ⟨-, h2, h3⟩ := mem_ascWord.1 hx
        exact ⟨by omega, h3⟩
    · rw [hmSortWord_append_true] at hx
      obtain ⟨y, hy, rfl⟩ := mem_shiftWord.1 hx
      exact ⟨by have := (ih hy).1; omega, (ih hy).2⟩

/-- The letters of the word of `B_w` are generators of the strands `0, …, w.length - 1`, not
inverted. -/
theorem mem_hmUnsortWord {w : List Bool} {x : ℕ × Bool} (hx : x ∈ hmUnsortWord w) :
    x.1 + 2 ≤ w.length ∧ x.2 = true := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp at hx
  | append_singleton w b ih =>
    have hc : w.count true ≤ w.length := List.count_le_length
    rw [List.length_append, List.length_singleton]
    cases b
    · rw [hmUnsortWord_append_false, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨-, h2, h3⟩ := mem_descWord.1 hx
        exact ⟨by omega, h3⟩
      · obtain ⟨y, hy, rfl⟩ := mem_shiftWord.1 hx
        exact ⟨by have := (ih hy).1; omega, (ih hy).2⟩
    · rw [hmUnsortWord_append_true] at hx
      obtain ⟨y, hy, rfl⟩ := mem_shiftWord.1 hx
      exact ⟨by have := (ih hy).1; omega, (ih hy).2⟩

namespace ArtinFamily

variable {s : ℕ → G} {M : ℕ}

/-- A one at the head of the sequence: below `A_v`, the strand of the new one, which stands
behind the other ones, crosses the strands of the zeros. -/
theorem evalWord_hmSortWord_true_cons (h : ArtinFamily s M) {v : List Bool}
    (hv : v.length ≤ M) :
    evalWord s (hmSortWord (true :: v)) =
      evalWord s (hmSortWord v) * descRun s (v.count true) (v.count false) := by
  induction v using List.reverseRecOn generalizing s M with
  | nil => simp [hmSortWord, hmSortAux]
  | append_singleton v b ih =>
    rw [List.length_append, List.length_singleton] at hv
    have hlen : v.count true + v.count false = v.length := List.count_true_add_count_false v
    have ih' := ih (h.shiftBy 1) (by omega)
    rw [descRun_shift, ← evalWord_shiftWord, ← evalWord_shiftWord] at ih'
    cases b
    · have hc : Commute (ascRun s 0 (v.count true))
          (descRun s (v.count true + 1) (v.count false)) :=
        h.commute_ascRun_descRun_of_lt (by omega) (by omega)
      rw [← List.cons_append, hmSortWord_append_false, hmSortWord_append_false, evalWord_append,
        evalWord_append, ih', evalWord_ascWord, evalWord_ascWord, List.count_cons_self,
        List.count_append, List.count_append]
      simp only [List.count_singleton_self, List.count_singleton, Bool.false_eq_true,
        beq_iff_eq, if_false, Nat.add_zero]
      rw [ascRun_succ, descRun_succ', Nat.zero_add]
      simp only [mul_assoc]
      rw [← mul_assoc (descRun s (v.count true + 1) (v.count false)), ← hc.eq, mul_assoc]
    · rw [← List.cons_append, hmSortWord_append_true, hmSortWord_append_true, ih',
        List.count_append, List.count_append]
      simp

/-- A one at the head of the sequence: above `B_w`, the strand of the new one, which stands
behind the other ones, crosses the strands of the zeros. -/
theorem evalWord_hmUnsortWord_true_cons (h : ArtinFamily s M) {w : List Bool}
    (hw : w.length ≤ M) :
    evalWord s (hmUnsortWord (true :: w)) =
      ascRun s (w.count true) (w.count false) * evalWord s (hmUnsortWord w) := by
  induction w using List.reverseRecOn generalizing s M with
  | nil => simp [hmUnsortWord, hmUnsortAux]
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton] at hw
    have hlen : w.count true + w.count false = w.length := List.count_true_add_count_false w
    have ih' := ih (h.shiftBy 1) (by omega)
    rw [ascRun_shift, ← evalWord_shiftWord, ← evalWord_shiftWord] at ih'
    cases b
    · have hc : Commute (descRun s 0 (w.count true))
          (ascRun s (w.count true + 1) (w.count false)) :=
        h.commute_descRun_ascRun_of_lt (by omega) (by omega)
      rw [← List.cons_append, hmUnsortWord_append_false, hmUnsortWord_append_false,
        evalWord_append, evalWord_append, ih', evalWord_descWord, evalWord_descWord,
        List.count_cons_self, List.count_append, List.count_append]
      simp only [List.count_singleton_self, List.count_singleton, Bool.false_eq_true,
        beq_iff_eq, if_false, Nat.add_zero]
      rw [descRun_succ, ascRun_succ', Nat.zero_add]
      simp only [mul_assoc]
      rw [← mul_assoc (descRun s 0 (w.count true)), hc.eq, mul_assoc]
    · rw [← List.cons_append, hmUnsortWord_append_true, hmUnsortWord_append_true, ih',
        List.count_append, List.count_append]
      simp

end ArtinFamily

/-! ### The words of the pairs -/

/-- The word of the braid of a pair `(v, w)` of sequences of zeros and ones, with `l` ones each,
`m` zeros in `v` and `n` zeros in `w`, on `l + m + n` strands, read towards the symmetrizer of the
first `l` strands: the crossing of the cable of the `n` zero strands of `w` and the cable of the
`m` zero strands of `v` on the last `m + n` strands, then `B_w` on the first `l + n` strands,
then `A_v` on the first `l + m` strands. -/
def hmWord (v w : List Bool) : List (ℕ × Bool) :=
  blockCrossingWord (v.count true) (w.count false) (v.count false) ++ hmUnsortWord w ++
    hmSortWord v

theorem hmSortWord_replicate_false (m : ℕ) : hmSortWord (List.replicate m false) = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, hmSortWord_false_cons, ih]

theorem hmUnsortWord_replicate_false (n : ℕ) : hmUnsortWord (List.replicate n false) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, hmUnsortWord_false_cons, ih]

/-- The word of a pair of sequences of zeros is the word of the crossing of the two cables. -/
theorem hmWord_replicate_false (m n : ℕ) :
    hmWord (List.replicate m false) (List.replicate n false) = blockCrossingWord 0 n m := by
  have h0 : (List.replicate m false).count true = 0 :=
    List.count_eq_zero.mpr fun h => by simp at h
  simp [hmWord, hmSortWord_replicate_false, hmUnsortWord_replicate_false, h0]

/-- The word of the pair of the empty sequence and a sequence of zeros is empty. -/
theorem hmWord_nil_replicate_false (n : ℕ) : hmWord [] (List.replicate n false) = [] := by
  simpa using hmWord_replicate_false 0 n

/-- The word of the pair of a sequence of zeros and the empty sequence is empty. -/
theorem hmWord_replicate_false_nil (m : ℕ) : hmWord (List.replicate m false) [] = [] := by
  simpa using hmWord_replicate_false m 0

/-- A one at the end of both sequences moves the word by one strand. -/
theorem hmWord_append_true_true (v w : List Bool) :
    hmWord (v ++ [true]) (w ++ [true]) = shiftWord 1 (hmWord v w) := by
  simp [hmWord, hmSortWord_append_true, hmUnsortWord_append_true, shiftWord_blockCrossingWord,
    List.count_append]

/-- A zero at the head of both sequences adds a strand to each of the two cables. -/
theorem hmWord_false_cons_false_cons (v w : List Bool) :
    hmWord (false :: v) (false :: w) =
      blockCrossingWord (v.count true) (w.count false + 1) (v.count false + 1) ++
        hmUnsortWord w ++ hmSortWord v := by
  simp [hmWord, hmSortWord_false_cons, hmUnsortWord_false_cons]

/-- A one at the end of the first sequence and a zero at the end of the second. -/
theorem hmWord_append_true_false (v w : List Bool) :
    hmWord (v ++ [true]) (w ++ [false]) =
      blockCrossingWord (v.count true + 1) (w.count false + 1) (v.count false) ++
        (descWord 0 (w.count true) ++ shiftWord 1 (hmUnsortWord w ++ hmSortWord v)) := by
  simp [hmWord, hmSortWord_append_true, hmUnsortWord_append_false, List.count_append]

/-- The letters of the word of a pair are generators of the strands `0, …, l + m + n - 1`, not
inverted. -/
theorem mem_hmWord {v w : List Bool} (hvw : v.count true = w.count true) {x : ℕ × Bool}
    (hx : x ∈ hmWord v w) : x.1 + 2 ≤ v.length + w.count false ∧ x.2 = true := by
  have hv := List.count_true_add_count_false v
  have hw := List.count_true_add_count_false w
  rw [hmWord, List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨-, h2, h3⟩ := mem_blockCrossingWord hx
    exact ⟨by omega, h3⟩
  · obtain ⟨h2, h3⟩ := mem_hmUnsortWord hx
    exact ⟨by omega, h3⟩
  · obtain ⟨h2, h3⟩ := mem_hmSortWord hx
    exact ⟨by omega, h3⟩

/-! ### The relations of the recursion -/

namespace ArtinFamily

variable {s : ℕ → G} {M : ℕ}

/-- **The word of `(v0, w1)`** is the word of `(v, 1w)` moved by one strand, followed by a strand
that crosses the strands of the ones (Hogancamp–Mellit, Lemma 3.7, on the side of the braids). -/
theorem evalWord_hmWord_append_false_true (h : ArtinFamily s M) {v w : List Bool}
    (hvw : v.count true = w.count true + 1) (hM : v.length + w.count false ≤ M) :
    evalWord s (hmWord (v ++ [false]) (w ++ [true])) =
      evalWord s (shiftWord 1 (hmWord v (true :: w))) * ascRun s 0 (v.count true) := by
  have hv := List.count_true_add_count_false v
  have hw := List.count_true_add_count_false w
  have hB := (h.shiftBy 1).evalWord_hmUnsortWord_true_cons (w := w) (by omega)
  rw [ascRun_shift, ← evalWord_shiftWord, ← evalWord_shiftWord, ← hvw] at hB
  have hX := h.evalWord_blockCrossingWord_succ_right' (a := v.count true) (m := w.count false)
    (n := v.count false) (by omega)
  have e1 : hmWord (v ++ [false]) (w ++ [true]) =
      blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
        shiftWord 1 (hmUnsortWord w) ++
          (shiftWord 1 (hmSortWord v) ++ ascWord 0 (v.count true)) := by
    simp [hmWord, hmSortWord_append_false, hmUnsortWord_append_true, List.count_append]
  have e2 : shiftWord 1 (hmWord v (true :: w)) =
      blockCrossingWord (v.count true + 1) (w.count false) (v.count false) ++
        shiftWord 1 (hmUnsortWord (true :: w)) ++ shiftWord 1 (hmSortWord v) := by
    simp [hmWord, shiftWord_blockCrossingWord]
  rw [e1, e2]
  simp only [evalWord_append, evalWord_ascWord, hX, hB, mul_assoc]

/-- **The word of `(1v, w)`**, conjugated by the crossing of the two cables of zeros, is the word
in which the strand of the new one crosses the cable of the zeros of `v` above the crossing
of the cables (Hogancamp–Mellit, Lemma 3.8, on the side of the braids). -/
theorem evalWord_hmWord_true_cons_mul (h : ArtinFamily s M) {v : List Bool} (w : List Bool)
    (hv : v.length ≤ M) :
    evalWord s (hmWord (true :: v) w) *
        evalWord s (blockCrossingWord (v.count true + 1) (w.count false) (v.count false)) =
      evalWord s (blockCrossingWord (v.count true + 1) (w.count false) (v.count false)) *
        evalWord s (hmUnsortWord w ++ hmSortWord v ++
          blockCrossingWord (v.count true) (w.count false + 1) (v.count false)) := by
  have e1 : hmWord (true :: v) w =
      blockCrossingWord (v.count true + 1) (w.count false) (v.count false) ++ hmUnsortWord w ++
        hmSortWord (true :: v) := by
    simp [hmWord]
  rw [e1, blockCrossingWord_succ_left']
  simp only [evalWord_append, evalWord_descWord, h.evalWord_hmSortWord_true_cons hv, mul_assoc]

/-- A descending run with the inverse of its upper part: the crossing in the middle, conjugated,
and the lower part. -/
theorem descRun_mul_inv_descRun (h : ArtinFamily s M) {a j k : ℕ} (hM : a + j + k + 1 ≤ M) :
    descRun s a (j + k + 1) * (descRun s (a + j + 1) k)⁻¹ =
      (descRun s (a + j) k)⁻¹ * s (a + j + k) * descRun s (a + j) k * descRun s a j := by
  have hc : Commute (descRun s a j) (descRun s (a + j + 1) k) :=
    h.commute_descRun_of_lt (by omega) (by omega)
  rw [Nat.add_assoc j k 1, descRun_add, descRun_succ', ← h.descRun_mul_mul_inv_descRun (by omega),
    mul_assoc, mul_assoc, mul_assoc, hc.inv_right.eq]
  simp only [mul_assoc]

/-- **The word of `(v0, w0)`** is a word followed by the braid `y_l` of the strand that goes
around the strands of the ones (Hogancamp–Mellit, Lemma 3.9, on the side of the braids). -/
theorem evalWord_hmWord_append_false_false (h : ArtinFamily s M) {v w : List Bool}
    (hvw : v.count true = w.count true) (hM : v.length + w.count false + 1 ≤ M) :
    descRun s (v.count true + v.count false + 1) (w.count false) *
        evalWord s (hmWord (v ++ [false]) (w ++ [false])) =
      evalWord s (blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
          hmUnsortWord w ++ hmSortWord v) *
        descRun s (v.count true) (v.count false + w.count false + 1) *
          (descRun s 0 (v.count true) * ascRun s 0 (v.count true)) := by
  have hv := List.count_true_add_count_false v
  have hw := List.count_true_add_count_false w
  have hX : descRun s (v.count true + v.count false + 1) (w.count false) *
      evalWord s (blockCrossingWord (v.count true) (w.count false + 1) (v.count false + 1)) =
      evalWord s (blockCrossingWord (v.count true) (w.count false) (v.count false + 1)) *
        descRun s (v.count true) (v.count false + w.count false + 1) := by
    rw [Nat.add_assoc (v.count true),
      h.descRun_mul_evalWord_blockCrossingWord (Nat.lt_succ_self _) (by omega),
      blockCrossingWord_succ_left, evalWord_append, evalWord_descWord, mul_assoc, ← descRun_add,
      Nat.add_comm (w.count false), Nat.add_right_comm (v.count false) 1]
  have hhop : evalWord s (hmUnsortWord w ++ hmSortWord v) *
      descRun s 0 (v.count true + (v.count false + w.count false + 1)) =
      descRun s 0 (v.count true + (v.count false + w.count false + 1)) *
        evalWord s (shiftWord 1 (hmUnsortWord w ++ hmSortWord v)) := by
    refine h.evalWord_mul_descRun (by omega) fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · have := (mem_hmUnsortWord hx).1
      omega
    · have := (mem_hmSortWord hx).1
      omega
  have e1 : hmWord (v ++ [false]) (w ++ [false]) =
      blockCrossingWord (v.count true) (w.count false + 1) (v.count false + 1) ++
        (descWord 0 (v.count true) ++ shiftWord 1 (hmUnsortWord w ++ hmSortWord v) ++
          ascWord 0 (v.count true)) := by
    simp [hmWord, hmSortWord_append_false, hmUnsortWord_append_false, List.count_append, hvw]
  rw [descRun_add, Nat.zero_add] at hhop
  rw [e1, evalWord_append, ← mul_assoc, hX]
  simp only [evalWord_append, evalWord_descWord, evalWord_ascWord, mul_assoc] at hhop ⊢
  have key := congrArg (fun x => x * ascRun s 0 (v.count true)) hhop
  simp only [mul_assoc] at key
  rw [key]

/-- **The word of `(1v, 1w)`**: the strand of the new ones, which stands behind the other ones,
is the first strand of the cable of the zeros of `v` in the crossing of the cables, and crosses
the other strands of that cable below `A_v`. -/
theorem evalWord_hmWord_true_cons_true_cons (h : ArtinFamily s M) {v w : List Bool}
    (hvw : v.count true = w.count true) (hM : v.length + w.count false ≤ M) :
    evalWord s (hmWord (true :: v) (true :: w)) =
      evalWord s (blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
          hmUnsortWord w ++ hmSortWord v) *
        descRun s (v.count true) (v.count false) := by
  have hv := List.count_true_add_count_false v
  have hw := List.count_true_add_count_false w
  have hX := h.evalWord_blockCrossingWord_succ_right' (a := v.count true) (m := w.count false)
    (n := v.count false) (by omega)
  have e1 : hmWord (true :: v) (true :: w) =
      blockCrossingWord (v.count true + 1) (w.count false) (v.count false) ++
        hmUnsortWord (true :: w) ++ hmSortWord (true :: v) := by
    simp [hmWord]
  rw [e1]
  simp only [evalWord_append, hX, h.evalWord_hmSortWord_true_cons (v := v) (by omega),
    h.evalWord_hmUnsortWord_true_cons (w := w) (by omega), ← hvw, mul_assoc]

/-- **The word of `(0v, 0w)`**: the last strand of the cable of the zeros of `w` crosses the
cable of the zeros of `v` first; its last crossing is the generator of the last two strands. -/
theorem evalWord_hmWord_false_cons_false_cons (h : ArtinFamily s M) {v w : List Bool}
    (hvw : v.count true = w.count true) (hM : v.length + w.count false + 1 ≤ M) :
    evalWord s (hmWord (false :: v) (false :: w)) =
      ascRun s (v.count true + v.count false) (w.count false) *
        s (v.count true + v.count false + w.count false) *
          evalWord s (blockCrossingWord (v.count true) (w.count false + 1) (v.count false) ++
            hmUnsortWord w ++ hmSortWord v) := by
  have hv := List.count_true_add_count_false v
  have hX := h.evalWord_blockCrossingWord_succ_right (a := v.count true) (m := w.count false + 1)
    (n := v.count false) (by omega)
  rw [hmWord_false_cons_false_cons]
  simp only [evalWord_append, hX, ascRun_succ, mul_assoc]

/-- The word of `(0v, 0w)` without the generator of the last two strands is conjugate to the word
of `(1v, 1w)`, by the crossing of the first strand of the cable of the zeros of `v` with the
others. -/
theorem descRun_mul_evalWord_hmWord_true_cons_true_cons (h : ArtinFamily s M) {v w : List Bool}
    (hvw : v.count true = w.count true) (hM : v.length + w.count false ≤ M) :
    descRun s (v.count true) (v.count false) * evalWord s (hmWord (true :: v) (true :: w)) =
      ascRun s (v.count true + v.count false) (w.count false) *
          evalWord s (blockCrossingWord (v.count true) (w.count false + 1) (v.count false) ++
            hmUnsortWord w ++ hmSortWord v) *
        descRun s (v.count true) (v.count false) := by
  have hv := List.count_true_add_count_false v
  have hX : ascRun s (v.count true + v.count false) (w.count false) *
      evalWord s (blockCrossingWord (v.count true) (w.count false + 1) (v.count false)) =
      descRun s (v.count true) (v.count false) *
        evalWord s (blockCrossingWord (v.count true) (w.count false) (v.count false + 1)) := by
    rw [h.ascRun_mul_evalWord_blockCrossingWord (Nat.lt_succ_self _) (by omega),
      h.evalWord_blockCrossingWord_succ_right' (by omega), blockCrossingWord_succ_left',
      evalWord_append, evalWord_descWord, mul_assoc]
  rw [h.evalWord_hmWord_true_cons_true_cons hvw hM]
  simp only [evalWord_append, mul_assoc]
  rw [← mul_assoc (ascRun s (v.count true + v.count false) (w.count false)), hX]
  simp only [mul_assoc]

end ArtinFamily

end Garside
