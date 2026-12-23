/-
The arcs of discs, read off from the numbers of their words.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Words

/-!
# The arcs of the disc that belongs to a number

The disc of a word has a code with lists of its arcs, its labels and the darts on its rim.  Here
they are read off from the number of the word, letter by letter, into one more number.  All steps
are plain operations on numbers.

## Main definitions

* `RefinedNotions.JonesUnknot.wordRead`: the number that tells the rim, the arcs and the labels.
* `RefinedNotions.JonesUnknot.leadsBack`: an arc of the disc, read off from this number.

## Main result

* `RefinedNotions.JonesUnknot.Spells.isReadFrom`: these are the arcs, the labels and the rim of the
  disc.
-/

namespace RefinedNotions.JonesUnknot

open Lanes

/-- The digit number `k` of `x` to the base `2 ^ s`. -/
def entry (s x k : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul s k)) (Nat.shiftLeft 1 s)

theorem entry_eq (s x k : ℕ) : entry s x k = x / 2 ^ (s * k) % 2 ^ s := by
  change x >>> (s * k) % 1 <<< s = _
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]

/-- The digits of two numbers, one behind the other. -/
theorem entry_add {s a b m k : ℕ} (ha : a < 2 ^ (s * m)) :
    entry s (a + b * 2 ^ (s * m)) k = if k < m then entry s a k else entry s b (k - m) := by
  rw [entry_eq, entry_eq, entry_eq]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : b * 2 ^ (s * (k + j + 1)) = 2 ^ (s * k) * (2 ^ s * (2 ^ (s * j) * b)) := by ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [mul_add, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]

/-- The digits behind the first ones. -/
theorem entry_div (s x j k : ℕ) : entry s (x / 2 ^ (s * j)) k = entry s x (j + k) := by
  rw [entry_eq, entry_eq, mul_add, pow_add, Nat.div_div_eq_div_mul]

/-- The first digits. -/
theorem entry_mod {s x j k : ℕ} (h : k < j) : entry s (x % 2 ^ (s * j)) k = entry s x k := by
  have h1 := entry_add (s := s) (b := x / 2 ^ (s * j)) (k := k)
    (Nat.mod_lt x (show 0 < 2 ^ (s * j) by positivity))
  rw [Nat.mod_add_div', if_pos h] at h1
  exact h1.symm

/-- The darts on a rim with `m` ends, read from the place `p` on. -/
def turnedRim (m p R : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight R (Nat.mul 8 p))
    (Nat.shiftLeft (Nat.mod R (Nat.shiftLeft 1 (Nat.mul 8 p))) (Nat.mul 8 (Nat.sub m p)))

/-- The darts on the rim after a crossing with the number `n` has been joined to the first `r` of
them. -/
def newRim (n r R : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.add (Nat.mul 67372036 n) 50462976) (Nat.mul 8 r))
    (Nat.shiftLeft (Nat.shiftRight R (Nat.mul 8 r)) (Nat.mul 8 (Nat.sub 4 r)))

/-- The digits of `E` to the base `2 ^ 88` belong to the crossings of a disc.  Such a digit is
`8 * R + 2 * r + b`, where `b` is the label of the crossing, `r` the number of arcs in which it has
met the disc, and `R` the rim at that time.  The arc at the dart `x` leads to the dart `y` of an
earlier crossing. -/
def leadsBack (E x y : ℕ) : Bool :=
  and (Nat.blt (Nat.mod x 4) (Nat.mod (Nat.div (entry 88 E (Nat.div x 4)) 2) 4)) <|
    Nat.beq y <| entry 8 (Nat.div (entry 88 E (Nat.div x 4)) 8) <|
      Nat.sub (Nat.mod (Nat.div (entry 88 E (Nat.div x 4)) 2) 4) (Nat.add (Nat.mod x 4) 1)

variable {A : Disc} {R E p r m k : ℕ} {b : Bool}

/-- The darts are read from another place. -/
theorem entry_turnedRim (hR : R < 2 ^ (8 * m)) (hp : p ≤ m) (hk : k < m) :
    entry 8 (turnedRim m p R) k = entry 8 R ((k + p) % m) := by
  change entry 8 (R >>> (8 * p) + (R % 1 <<< (8 * p)) <<< (8 * (m - p))) k = _
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, entry_add]
  · split_ifs with h
    · rw [entry_div, Nat.mod_eq_of_lt (by omega), add_comm]
    · rw [entry_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by lia)]
      congr 1
      lia
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add, Nat.sub_add_cancel hp]
    exact hR

theorem turnedRim_lt (hR : R < 2 ^ (8 * m)) (hp : p ≤ m) : turnedRim m p R < 2 ^ (8 * m) := by
  change R >>> (8 * p) + (R % 1 <<< (8 * p)) <<< (8 * (m - p)) < _
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : R / 2 ^ (8 * p) < 2 ^ (8 * (m - p)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add, Nat.sub_add_cancel hp]
    exact hR
  have h2 : R % 2 ^ (8 * p) + 1 ≤ 2 ^ (8 * p) := Nat.mod_lt _ (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ (8 * (m - p))) h2
  rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hp] at h3
  rw [add_mul, one_mul] at h3
  lia

/-- The new darts come first, the old ones that are left behind them. -/
theorem entry_newRim {n : ℕ} (hn : n < 64) (hr : r ≤ 4) : entry 8 (newRim n r R) k =
    if k < 4 - r then 4 * n + r + k else entry 8 R (k + 2 * r - 4) := by
  have h1 : 67372036 * n + 50462976 < 2 ^ (8 * 4) := by norm_num; lia
  have h2 : ∀ n < 64, ∀ k < 4, entry 8 (67372036 * n + 50462976) k = 4 * n + k := by
    decide +kernel
  change entry 8 ((67372036 * n + 50462976) >>> (8 * r) + R >>> (8 * r) <<< (8 * (4 - r))) k = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, entry_add]
  · split_ifs with h
    · rw [entry_div, h2 n hn _ (by omega), add_assoc]
    · rw [entry_div]
      congr 1
      lia
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add, Nat.sub_add_cancel hr]
    exact h1

theorem newRim_lt {n : ℕ} (hn : n < 64) (hr : r ≤ 4) (hm : r ≤ m) (hR : R < 2 ^ (8 * m)) :
    newRim n r R < 2 ^ (8 * (m + 4 - 2 * r)) := by
  have h1 : 67372036 * n + 50462976 < 2 ^ (8 * 4) := by norm_num; lia
  change (67372036 * n + 50462976) >>> (8 * r) + R >>> (8 * r) <<< (8 * (4 - r)) < _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h2 : (67372036 * n + 50462976) / 2 ^ (8 * r) < 2 ^ (8 * (4 - r)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add, Nat.sub_add_cancel hr]
    exact h1
  have h3 : R / 2 ^ (8 * r) + 1 ≤ 2 ^ (8 * (m - r)) := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add,
      Nat.sub_add_cancel hm]
    exact hR
  have h4 := Nat.mul_le_mul_right (2 ^ (8 * (4 - r))) h3
  rw [← pow_add, ← mul_add, show m - r + (4 - r) = m + 4 - 2 * r by lia, add_mul, one_mul] at h4
  omega

/-- The number `R` tells the rim of a disc, and `E` its arcs and its labels. -/
structure IsRead (A : Disc) (R E : ℕ) : Prop where
  /-- The code is well-formed. -/
  isWellFormed : A.IsWellFormed
  /-- There are no other digits. -/
  rim_lt : R < 2 ^ (8 * A.rim.length)
  /-- There are no other digits. -/
  lt : E < 2 ^ (88 * A.size)
  /-- The darts on the rim. -/
  rim : ∀ k (h : k < A.rim.length), entry 8 R k = A.rim[k]
  /-- The labels. -/
  over : ∀ c < A.size, A.over[c]? = some (Nat.mod (entry 88 E c) 2 == 1)
  /-- The arcs. -/
  edge : ∀ {x y}, leadsBack E x y = true → (y, x) ∈ A.edges

/-- The numbers for a single crossing. -/
theorem isRead_single (b : Bool) : IsRead (.single b) 50462976 b.toNat where
  isWellFormed := Disc.isWellFormed_single b
  rim_lt := by simp [Disc.single]
  lt := by cases b <;> simp [Disc.single]
  rim := by
    have : ∀ k (h : k < 4), entry 8 50462976 k = [0, 1, 2, 3][k] := by decide +kernel
    exact this
  over := by
    intro c hc
    obtain rfl : c = 0 := by simpa [Disc.single] using hc
    cases b <;> decide +kernel
  edge := by
    intro x y h
    have h1 : ∀ b : Bool, Nat.mod (Nat.div (entry 88 b.toNat (Nat.div x 4)) 2) 4 = 0 := by
      intro b
      rw [entry_eq]
      change b.toNat / 2 ^ (88 * (x / 4)) % 2 ^ 88 / 2 % 4 = 0
      have h2 : b.toNat / 2 ^ (88 * (x / 4)) ≤ 1 := (Nat.div_le_self _ _).trans b.toNat_le
      generalize b.toNat / 2 ^ (88 * (x / 4)) = a at h2
      omega
    rw [leadsBack, h1, Bool.and_eq_true] at h
    simp [Nat.blt] at h

/-- The rim may be read from another place. -/
theorem IsRead.rotate (h : IsRead A R E) (hp : p < A.rim.length) :
    IsRead (A.rotate p) (turnedRim A.rim.length p R) E where
  isWellFormed := h.isWellFormed.rotate p
  rim_lt := by
    rw [Disc.length_rim_rotate]
    exact turnedRim_lt h.rim_lt hp.le
  lt := h.lt
  rim := fun k hk => by
    rw [Disc.length_rim_rotate] at hk
    rw [entry_turnedRim h.rim_lt hp.le hk, h.rim _ (Nat.mod_lt _ (by lia))]
    exact (List.getElem_rotate ..).symm
  over := h.over
  edge := h.edge

/-- A crossing may be added. -/
theorem IsRead.attach (h : IsRead A R E) (h0 : 0 < r) (h4 : r < 4) (hr : r ≤ A.rim.length)
    (h10 : A.rim.length ≤ 10) (hs : A.size < 64) (b : Bool) :
    IsRead (A.attach r b) (newRim A.size r R)
      (E + (8 * R + 2 * r + b.toNat) * 2 ^ (88 * A.size)) := by
  have hR : R < 2 ^ 80 := h.rim_lt.trans_le (Nat.pow_le_pow_right two_pos (by lia))
  have hb := b.toNat_le
  have ht : 8 * R + 2 * r + b.toNat < 2 ^ 88 := by omega
  have hentry : ∀ c, entry 88 (E + (8 * R + 2 * r + b.toNat) * 2 ^ (88 * A.size)) c =
      if c < A.size then entry 88 E c else if c = A.size then 8 * R + 2 * r + b.toNat else 0 := by
    intro c
    rw [entry_add h.lt]
    split_ifs with h1 h2
    · rfl
    · rw [h2, Nat.sub_self, entry_eq, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt ht]
    · rw [entry_eq, Nat.div_eq_of_lt (ht.trans_le (Nat.pow_le_pow_right two_pos (by lia))),
        Nat.zero_mod]
  refine ⟨h.isWellFormed.attach h4.le b, ?_, ?_, fun k hk => ?_, fun c hc => ?_,
    fun {x y} hxy => ?_⟩
  · rw [Disc.length_rim_attach]
    exact (newRim_lt hs h4.le hr h.rim_lt).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  · change _ < 2 ^ (88 * (A.size + 1))
    have h1 := h.lt
    have h2 := Nat.mul_le_mul_right (2 ^ (88 * A.size)) (Nat.succ_le_iff.2 ht)
    rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (88 * A.size))]
    rw [Nat.succ_eq_add_one, add_mul, one_mul] at h2
    omega
  · rw [entry_newRim hs h4.le]
    rw [Disc.length_rim_attach] at hk
    have h1 : (A.attach r b).rim[k]? = if k < 4 - r then some (4 * A.size + r + k) else
        A.rim[k + 2 * r - 4]? := by
      change (List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r)[k]? = _
      rw [List.getElem?_append, List.length_range']
      split_ifs with h2
      · rw [List.getElem?_range' h2, one_mul]
      · rw [List.getElem?_drop]
        congr 1
        lia
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1]
    split_ifs with h2
    · rfl
    · rw [h.rim _ (by omega), List.getElem?_eq_getElem]
  · rw [hentry]
    change (A.over ++ [b])[c]? = _
    rw [List.getElem?_append, h.isWellFormed.length_over]
    split_ifs with h1 h2
    · exact h.over c h1
    · subst h2
      change _ = some ((8 * R + 2 * r + b.toNat) % 2 == 1)
      rw [show (8 * R + 2 * r + b.toNat) % 2 = b.toNat by lia]
      cases b <;> simp
    · change c < A.size + 1 at hc
      lia
  · unfold leadsBack at hxy
    change (_, _) ∈ A.edges ++ _
    rw [List.mem_append]
    rw [hentry] at hxy
    split_ifs at hxy with h1 h2
    · exact Or.inl (h.edge hxy)
    · right
      have h3 : Nat.mod (Nat.div (8 * R + 2 * r + b.toNat) 2) 4 = r ∧
          Nat.div (8 * R + 2 * r + b.toNat) 8 = R := by
        change (8 * R + 2 * r + b.toNat) / 2 % 4 = r ∧ (8 * R + 2 * r + b.toNat) / 8 = R
        lia
      have h5 : x / 4 = A.size := h2
      rw [h3.1, h3.2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hxy
      obtain ⟨h6, rfl⟩ := hxy
      change x % 4 < r at h6
      change (entry 8 R (r - (x % 4 + 1)), x) ∈ _
      refine List.mem_iff_getElem?.2 ⟨r - (x % 4 + 1), List.getElem?_zip_eq_some.2 ⟨?_, ?_⟩⟩
      · rw [List.getElem?_take_of_lt (by lia), List.getElem?_eq_getElem (by lia), h.rim]
      · rw [List.getElem?_reverse' (j := x % 4) (by rw [List.length_range']; omega),
          List.getElem?_range' h6]
        congr 1
        lia
    · rw [show Nat.mod (Nat.div 0 2) 4 = 0 from rfl] at hxy
      simp [Nat.blt] at hxy

/-- The numbers of a disc in one: the rim, the number `m` of its ends, the number `n` of crossings,
and the arcs and labels. -/
def joinRead (R m n E : ℕ) : ℕ :=
  Nat.add R (Nat.add (Nat.shiftLeft m 80) (Nat.add (Nat.shiftLeft n 88) (Nat.shiftLeft E 96)))

/-- A disc with the rim `R` meets a new crossing with the label `b` in the first `r` of its `m`
ends. -/
def attachRead (r b R m n E : ℕ) : ℕ :=
  joinRead (newRim n r R) (Nat.sub (Nat.add m 4) (Nat.mul 2 r)) (Nat.add n 1) <|
    Nat.add E (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul 8 R) (Nat.mul 2 r)) b) (Nat.mul 88 n))

/-- The disc `S` meets a new crossing with the label `b` in `r` ends, from the place `p` on. -/
def actRead (p r b S : ℕ) : ℕ :=
  attachRead r b
    (turnedRim (entry 8 S 10) (Nat.mod p (entry 8 S 10)) (Nat.mod S (Nat.shiftLeft 1 80)))
    (entry 8 S 10) (entry 8 S 11) (Nat.shiftRight S 96)

/-- The disc `S` gets the crossings of a letter with the digits `y`. -/
def letterRead (y S : ℕ) : ℕ :=
  cond (Nat.beq (Nat.div y 64) 3)
    (actRead 1 3 (Nat.sub 1 (Nat.mod (Nat.div y 4) 2))
      (actRead (Nat.mod (Nat.div y 8) 8) 1 (Nat.mod (Nat.div y 4) 2) S))
    (actRead (Nat.mod (Nat.div y 8) 8) (Nat.sub 3 (Nat.div y 64)) (Nat.mod (Nat.div y 4) 2) S)

/-- The numbers of the disc that belongs to `c`, a word of `N` letters. -/
def wordRead (c N : ℕ) : ℕ :=
  N.rec (fun _ => joinRead 50462976 4 1 1) (fun _ g c => call (fun b =>
    letterRead (Nat.mod c 256) (g b)) (Nat.div c 256)) c

theorem wordRead_succ {c N : ℕ} :
    wordRead c (N + 1) = letterRead (c % 256) (wordRead (c / 256) N) :=
  call_eq (fun b => letterRead (c % 256) (wordRead b N)) _

/-- A number tells the rim, the arcs and the labels of a disc. -/
structure IsReadFrom (A : Disc) (S : ℕ) : Prop extends IsRead A (S % 2 ^ 80) (S / 2 ^ 96) where
  /-- The number of arcs on the rim. -/
  length_rim : entry 8 S 10 = A.rim.length
  /-- The number of crossings. -/
  size : entry 8 S 11 = A.size

/-- The numbers of a disc are put together. -/
theorem IsRead.isReadFrom (h : IsRead A R E) (h10 : A.rim.length ≤ 10) (hs : A.size ≤ 64) {n : ℕ}
    (hm : m = A.rim.length) (hn : n = A.size) : IsReadFrom A (joinRead R m n E) := by
  have hR : R < 2 ^ 80 := h.rim_lt.trans_le (Nat.pow_le_pow_right two_pos (by lia))
  have h1 : joinRead R m n E = R + (m * 2 ^ 80 + (n * 2 ^ 88 + E * 2 ^ 96)) := by
    change R + (m <<< 80 + (n <<< 88 + E <<< 96)) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h2 : joinRead R m n E % 2 ^ 80 = R := by rw [h1]; omega
  have h3 : joinRead R m n E / 2 ^ 96 = E := by rw [h1]; omega
  refine ⟨by rwa [h2, h3], ?_, ?_⟩ <;> rw [h1, entry_eq] <;> omega

/-- The numbers for a new crossing, with the usual names of the operations. -/
theorem attachRead_eq {n r b m R E : ℕ} : attachRead r b R m n E = joinRead (newRim n r R)
    (m + 4 - 2 * r) (n + 1) (E + (8 * R + 2 * r + b) * 2 ^ (88 * n)) := by
  rw [← Nat.shiftLeft_eq]
  rfl

/-- A crossing is read. -/
theorem IsReadFrom.attach {S : ℕ} (h : IsReadFrom A S) (h0 : 0 < r) (h4 : r < 4)
    (hr : r ≤ A.rim.length) (h10 : A.rim.length ≤ 10) (h10' : A.rim.length + 4 - 2 * r ≤ 10)
    (hs : A.size < 64) (p : ℕ) (b : Bool) :
    IsReadFrom ((A.rotate p).attach r b) (actRead p r b.toNat S) := by
  have h1 := (h.toIsRead.rotate (Nat.mod_lt p (by lia))).attach h0 h4
    (by rwa [Disc.length_rim_rotate]) (by rwa [Disc.length_rim_rotate]) hs b
  rw [Disc.rotate_mod] at h1
  have h2 := h1.isReadFrom (m := A.rim.length + 4 - 2 * r) (n := A.size + 1)
    (by rw [Disc.length_rim_attach, Disc.length_rim_rotate]; omega) hs
    (by rw [Disc.length_rim_attach, Disc.length_rim_rotate]; lia) rfl
  have e1 : Nat.mod S (Nat.shiftLeft 1 80) = S % 2 ^ 80 := rfl
  have e2 : Nat.shiftRight S 96 = S / 2 ^ 96 := Nat.shiftRight_eq_div_pow ..
  rw [actRead, h.length_rim, h.size, e1, e2, attachRead_eq]
  exact h2

/-- A letter is read. -/
theorem IsReadFrom.step {S i e y : ℕ} (h : IsReadFrom A S) (hi : CanRead A.rim.length i)
    (h8 : A.rim.length ≤ 8) (hs : (A.step i).size ≤ 64) (he : e < 4)
    (hy : y = 64 * (letterKind i / 2) + 8 * letterPlace i + 4 * (letterKind i % 2) + e) :
    IsReadFrom (A.step i) (letterRead y S) := by
  have hb : ∀ i, (i % 2 == 1).toNat = i % 2 := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> rfl
  rw [Disc.size_step] at hs
  rcases hi with ⟨hi, h3⟩ | ⟨hi, hi', hm⟩
  · rw [if_pos hi] at hs
    rw [letterKind, letterPlace, if_pos hi, if_pos hi] at hy
    have h1 := h.attach (r := i % 6 / 2 + 1) (by lia) (by lia) (by lia) (by lia) (by lia)
      (by lia) (i / 6) (i % 2 == 1)
    have e1 : Nat.beq (Nat.div y 64) 3 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
      change y / 64 ≠ 3
      omega
    have e2 : Nat.mod (Nat.div y 8) 8 = i / 6 := by
      change y / 8 % 8 = _
      omega
    have e3 : Nat.sub 3 (Nat.div y 64) = i % 6 / 2 + 1 := by
      change 3 - y / 64 = _
      omega
    have e4 : Nat.mod (Nat.div y 4) 2 = i % 2 := by
      change y / 4 % 2 = _
      omega
    rw [hb] at h1
    rw [Disc.step_of_lt A hi, letterRead, e1, cond_false, e2, e3, e4]
    exact h1
  · rw [if_neg (by lia)] at hs
    rw [letterKind, letterPlace, if_neg (by omega), if_neg (by omega)] at hy
    have h1 := h.attach (r := 1) one_pos (by norm_num) (by lia) (by lia) (by lia) (by lia)
      (i / 2 - 24) (i % 2 == 1)
    have h2 := h1.attach (r := 3) three_pos (by norm_num)
      (by rw [Disc.length_rim_attach, Disc.length_rim_rotate]; lia)
      (by rw [Disc.length_rim_attach, Disc.length_rim_rotate]; omega)
      (by rw [Disc.length_rim_attach, Disc.length_rim_rotate]; lia)
      (show A.size + 1 < 64 by lia) 1 ((11 - i % 2) % 2 == 1)
    have e1 : Nat.beq (Nat.div y 64) 3 = true := by
      rw [Nat.beq_eq]
      change y / 64 = 3
      lia
    have e2 : Nat.mod (Nat.div y 8) 8 = i / 2 - 24 := by
      change y / 8 % 8 = _
      omega
    have e3 : Nat.mod (Nat.div y 4) 2 = i % 2 := by
      change y / 4 % 2 = _
      omega
    have e4 : Nat.sub 1 (i % 2) = (11 - i % 2) % 2 := by
      change 1 - i % 2 = _
      lia
    have e5 : A.step i = (((A.rotate (i / 2 - 24)).attach 1 (i % 2 == 1)).rotate 1).attach 3
        ((11 - i % 2) % 2 == 1) := by
      rw [Disc.step_of_le A hi, Disc.act, Disc.act, show (11 - i % 2) / 6 = 1 by lia,
        show (11 - i % 2) % 6 / 2 + 1 = 3 by lia,
        show (6 * (i / 2 - 24) + i % 2) / 6 = i / 2 - 24 by omega,
        show (6 * (i / 2 - 24) + i % 2) % 6 / 2 + 1 = 1 by omega,
        show (6 * (i / 2 - 24) + i % 2) % 2 = i % 2 by omega]
    rw [hb, hb] at h2
    rw [e5, letterRead, e1, cond_true, e2, e3, e4]
    exact h2

/-- **The rim, the arcs and the labels of a disc are read off from its number.** -/
theorem Spells.isReadFrom {c N : ℕ} (h : Spells c A) (hc : c / 256 ^ N = 1) (hA : A.size ≤ 64) :
    IsReadFrom A (wordRead c N) := by
  induction h generalizing N with
  | single =>
    obtain rfl : N = 0 := by
      by_contra hN
      rw [Nat.div_eq_of_lt (Nat.one_lt_pow hN (by norm_num))] at hc
      lia
    have h : IsReadFrom (.single true) (joinRead 50462976 4 1 true.toNat) :=
      (isRead_single true).isReadFrom (by simp [Disc.single]) (by simp [Disc.single])
        (by simp [Disc.single]) (by simp [Disc.single])
    exact h
  | @step c e i A h hi hm he ih =>
    obtain ⟨hp, hq⟩ := letter_lt hi
    have h0 := h.eq_single_or_le
    have h1 := h.isGrown.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have h2 : (256 * c + 64 * (letterKind i / 2) + 8 * letterPlace i + 4 * (letterKind i % 2) + e) /
      256 = c := by omega
    rcases N with _ | N
    · rw [pow_zero, Nat.div_one] at hc
      lia
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, h2] at hc
      have h3 := ih hc (by rw [Disc.size_step] at hA; omega)
      rw [wordRead_succ, h2]
      exact h3.step hi (by omega) hA he (by omega)

end RefinedNotions.JonesUnknot
