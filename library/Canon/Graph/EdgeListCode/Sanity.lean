import Canon.Graph.EdgeListCode
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Tests for the edge-list code of a multigraph

* Self-delimiting numerals: computed values, the length, the way to read one off the front of a
  word, and that no word begins with two different numerals.
* The code: computed words (no vertex, isolated vertices, one edge given by either order of its
  ends, a loop, a repeated edge, a triangle), the list of numbers that it writes, its length and
  a bound for it by a polynomial in the numbers of vertices and edges.
* Nothing is lost: the code determines the number of vertices, the number of edges and the list
  of edges in its order, and no code is the beginning of another.
-/

namespace Graph

/-! ### Self-delimiting numerals: values -/

/-- Zero is the digit `0`, doubled, then the end mark: `00 01`. -/
theorem selfDelimitingNat_zero : selfDelimitingNat 0 = [false, false, false, true] := by
  decide

/-- One is `11 01`. -/
theorem selfDelimitingNat_one : selfDelimitingNat 1 = [true, true, false, true] := by decide

/-- Two is `10` in binary, the high digit first: `11 00 01`. -/
theorem selfDelimitingNat_two :
    selfDelimitingNat 2 = [true, true, false, false, false, true] := by decide

/-- Six is `110` in binary: `11 11 00 01`. -/
theorem selfDelimitingNat_six :
    selfDelimitingNat 6 = [true, true, true, true, false, false, false, true] := by decide

/-- Eleven is `1011` in binary: `11 00 11 11 01`. -/
theorem selfDelimitingNat_eleven :
    selfDelimitingNat 11 =
      [true, true, false, false, true, true, true, true, false, true] := by decide

/-! ### Self-delimiting numerals: properties -/

/-- The binary digits of `k`, most significant first, the single digit `0` for `k = 0`. -/
def binaryDigits (k : ℕ) : List Bool := if k = 0 then [false] else k.bits.reverse

/-- The value of a list of binary digits, most significant digit first, added to `2 ^ len * a`:
Horner's rule from the left. -/
def digitsValue (a : ℕ) : List Bool → ℕ
  | [] => a
  | b :: l => digitsValue (2 * a + b.toNat) l

theorem digitsValue_append (a : ℕ) (l l' : List Bool) :
    digitsValue a (l ++ l') = digitsValue (digitsValue a l) l' := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih _

/-- The digits of `k` have the value `k`. -/
theorem digitsValue_bits_reverse (k : ℕ) : digitsValue 0 k.bits.reverse = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [digitsValue]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.reverse_cons, digitsValue_append, ih]
    cases b <;> simp [digitsValue, Nat.bit]

theorem digitsValue_binaryDigits (k : ℕ) : digitsValue 0 (binaryDigits k) = k := by
  unfold binaryDigits
  split_ifs with h
  · subst h; rfl
  · exact digitsValue_bits_reverse k

/-- The numeral is the digits, each doubled, then the end mark. -/
theorem selfDelimitingNat_eq (k : ℕ) :
    selfDelimitingNat k = (binaryDigits k).flatMap (fun b => [b, b]) ++ [false, true] := rfl

/-- The binary numeral of `k` has `⌊log₂ k⌋ + 1` digits. -/
theorem length_binaryDigits (k : ℕ) : (binaryDigits k).length = Nat.log 2 k + 1 := by
  unfold binaryDigits
  split_ifs with h
  · subst h; simp
  · rw [List.length_reverse, Nat.size_eq_bits_len]
    have h1 : k.size ≤ Nat.log 2 k + 1 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) k)
    have h2 : Nat.log 2 k < k.size := Nat.lt_size.2 (Nat.pow_log_le_self 2 h)
    omega

/-- The numeral of `k` has two letters for each binary digit of `k` and two for the end mark. -/
theorem length_selfDelimitingNat (k : ℕ) :
    (selfDelimitingNat k).length = 2 * (Nat.log 2 k + 1) + 2 := by
  rw [selfDelimitingNat_eq, List.length_append, List.length_flatMap, ← length_binaryDigits]
  simp [mul_comm]

/-- A numeral is short: at most `2 * k + 4` letters. -/
theorem length_selfDelimitingNat_le (k : ℕ) : (selfDelimitingNat k).length ≤ 2 * k + 4 := by
  rw [length_selfDelimitingNat]
  have : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  omega

/-- Reads a self-delimiting numeral off the front of a word, pair by pair: a pair `00` or `11`
is a digit, the pair `01` ends the numeral. The result is the number read so far (`a` at the
start) and the rest of the word; a word that ends early, or has the pair `10`, gives nothing. -/
def readNumeral (a : ℕ) : List Bool → Option (ℕ × List Bool)
  | false :: true :: w => some (a, w)
  | false :: false :: w => readNumeral (2 * a) w
  | true :: true :: w => readNumeral (2 * a + 1) w
  | _ => none

theorem readNumeral_doubled (a : ℕ) (l w : List Bool) :
    readNumeral a (l.flatMap (fun b => [b, b]) ++ w) = readNumeral (digitsValue a l) w := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simpa [readNumeral, digitsValue] using ih (2 * a)
    · simpa [readNumeral, digitsValue] using ih (2 * a + 1)

/-- Reading pair by pair up to the end mark gives the number back, and the rest of the word. -/
theorem readNumeral_selfDelimitingNat_append (k : ℕ) (w : List Bool) :
    readNumeral 0 (selfDelimitingNat k ++ w) = some (k, w) := by
  rw [selfDelimitingNat_eq, List.append_assoc, readNumeral_doubled, digitsValue_binaryDigits]
  rfl

/-- A word begins with at most one numeral: the numeral that a word starts with determines the
number and where the rest begins. -/
theorem selfDelimitingNat_append_inj {a b : ℕ} {x y : List Bool}
    (h : selfDelimitingNat a ++ x = selfDelimitingNat b ++ y) : a = b ∧ x = y := by
  have h' := readNumeral_selfDelimitingNat_append a x
  rw [h, readNumeral_selfDelimitingNat_append] at h'
  simpa [eq_comm] using h'

/-- Different numbers have different numerals. -/
theorem selfDelimitingNat_injective : Function.Injective selfDelimitingNat := by
  intro a b h
  have h' : selfDelimitingNat a ++ [] = selfDelimitingNat b ++ [] := by rw [h]
  exact (selfDelimitingNat_append_inj h').1

/-- No numeral is the beginning of another one. -/
theorem selfDelimitingNat_prefix {a b : ℕ} (h : selfDelimitingNat a <+: selfDelimitingNat b) :
    a = b := by
  obtain ⟨t, ht⟩ := h
  have h' : selfDelimitingNat a ++ t = selfDelimitingNat b ++ [] := by rw [ht, List.append_nil]
  exact (selfDelimitingNat_append_inj h').1

/-- A numeral ends with the mark `0`, `1`. -/
theorem selfDelimitingNat_suffix (k : ℕ) : [false, true] <:+ selfDelimitingNat k :=
  ⟨_, rfl⟩

/-- A numeral never starts with the mark: its first pair is a doubled digit. -/
theorem selfDelimitingNat_head (k : ℕ) :
    ∃ b w, selfDelimitingNat k = b :: b :: w := by
  rw [selfDelimitingNat_eq]
  have h : binaryDigits k ≠ [] := by
    intro h0
    have := length_binaryDigits k
    rw [h0] at this
    simp at this
  obtain ⟨b, l, hl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨b, _, by rw [hl]; rfl⟩

/-! ### The code: values -/

/-- The multigraph without vertices: the numerals of `0` and `0`. -/
theorem edgeListCode_empty :
    edgeListCode ⟨0, []⟩ = [false, false, false, true, false, false, false, true] := by
  decide

/-- Three isolated vertices: the numeral `11 11 01` of three, then that of zero edges. -/
theorem edgeListCode_isolated :
    edgeListCode ⟨3, []⟩ = [true, true, true, true, false, true, false, false, false, true] := by
  decide

/-- One edge between the two vertices `1` and `2`: the numerals of `2` (vertices), `1` (edge),
`1` and `2` (its ends, labelled from one). -/
theorem edgeListCode_edge :
    edgeListCode ⟨2, [s(0, 1)]⟩ =
      [true, true, false, false, false, true, true, true, false, true,
        true, true, false, true, true, true, false, false, false, true] := by
  decide

/-- The same edge with its ends named in the other order has the same word: the smaller end is
written first. -/
theorem edgeListCode_edge_swap :
    edgeListCode ⟨2, [s(1, 0)]⟩ =
      [true, true, false, false, false, true, true, true, false, true,
        true, true, false, true, true, true, false, false, false, true] := by
  decide

/-- A loop at the only vertex: the numerals of `1`, `1`, `1`, `1`. -/
theorem edgeListCode_loop :
    edgeListCode ⟨1, [s(0, 0)]⟩ =
      [true, true, false, true, true, true, false, true,
        true, true, false, true, true, true, false, true] := by
  decide

/-- An edge that is listed twice is written twice, and counted twice. -/
theorem edgeListCode_parallel :
    edgeListCode ⟨2, [s(0, 1), s(0, 1)]⟩ =
      selfDelimitingNat 2 ++ selfDelimitingNat 2 ++ selfDelimitingNat 1 ++ selfDelimitingNat 2 ++
        selfDelimitingNat 1 ++ selfDelimitingNat 2 := by
  decide

/-- The triangle on the vertices `1`, `2`, `3` with the edges `{1, 2}`, `{2, 3}`, `{3, 1}`: the
last edge is written as `(1, 3)`. -/
theorem edgeListCode_triangle :
    edgeListCode ⟨3, [s(0, 1), s(1, 2), s(2, 0)]⟩ =
      selfDelimitingNat 3 ++ selfDelimitingNat 3 ++ selfDelimitingNat 1 ++ selfDelimitingNat 2 ++
        selfDelimitingNat 2 ++ selfDelimitingNat 3 ++ selfDelimitingNat 1 ++
        selfDelimitingNat 3 := by
  decide

/-- The word belongs to the list of edges in its order: the same two edges listed the other way
round have another word. -/
theorem edgeListCode_order :
    edgeListCode ⟨2, [s(0, 0), s(0, 1)]⟩ ≠ edgeListCode ⟨2, [s(0, 1), s(0, 0)]⟩ := by
  decide

/-- An isolated vertex counts: one edge on two vertices and the same edge on three vertices
have different words. -/
theorem edgeListCode_isolated_vertex :
    edgeListCode ⟨2, [s(0, 1)]⟩ ≠ edgeListCode ⟨3, [s(0, 1)]⟩ := by
  decide

/-! ### The code: properties -/

/-- The labels that are written for the edges: for each edge the smaller end and then the
larger one, both counted from one. -/
def edgeLabels {n : ℕ} (es : List (Sym2 (Fin n))) : List ℕ :=
  es.flatMap fun e => [(e.inf : ℕ) + 1, (e.sup : ℕ) + 1]

/-- The code is the chain of the numerals of the number of vertices, of the number of edges and
of the labels of the ends of the edges. -/
theorem edgeListCode_eq_flatMap (n : ℕ) (es : List (Sym2 (Fin n))) :
    edgeListCode ⟨n, es⟩ = (n :: es.length :: edgeLabels es).flatMap selfDelimitingNat := by
  simp only [edgeListCode, edgeLabels, List.flatMap_cons, List.append_assoc]
  congr 2
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.flatMap_cons, ih]

/-- Every edge of the list is written by two labels. -/
theorem length_edgeLabels {n : ℕ} (es : List (Sym2 (Fin n))) :
    (edgeLabels es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [edgeLabels, List.flatMap_cons, mul_add] at ih ⊢; omega

/-- The labels lie between `1` and `n`, and the first label of an edge is at most the second. -/
theorem edgeLabels_cons {n : ℕ} (e : Sym2 (Fin n)) (es : List (Sym2 (Fin n))) :
    ∃ u v : ℕ, edgeLabels (e :: es) = u :: v :: edgeLabels es ∧ 1 ≤ u ∧ u ≤ v ∧ v ≤ n := by
  refine ⟨(e.inf : ℕ) + 1, (e.sup : ℕ) + 1, rfl, by omega, ?_, e.sup.isLt⟩
  have := Sym2.inf_le_sup e
  exact Nat.succ_le_succ this

/-- An edge between the vertices with labels `u + 1` and `v + 1`, given in either order of its
ends, is written as the smaller label followed by the larger one. -/
theorem edgeLabels_mk {n : ℕ} (u v : Fin n) (es : List (Sym2 (Fin n))) :
    edgeLabels (s(u, v) :: es) =
      (min (u : ℕ) (v : ℕ) + 1) :: (max (u : ℕ) (v : ℕ) + 1) :: edgeLabels es := by
  simp only [edgeLabels, List.flatMap_cons, Sym2.inf_mk, Sym2.sup_mk, List.cons_append,
    List.nil_append, List.cons.injEq, and_true, Nat.add_right_cancel_iff]
  exact ⟨by rcases le_total u v with h | h <;> simp [h],
    by rcases le_total u v with h | h <;> simp [h]⟩

/-- The labels determine the list of edges. -/
theorem edgeLabels_injective {n : ℕ} : Function.Injective (edgeLabels (n := n)) := by
  intro es es' h
  induction es generalizing es' with
  | nil =>
    cases es' with
    | nil => rfl
    | cons e' es' => simp [edgeLabels] at h
  | cons e es ih =>
    cases es' with
    | nil => simp [edgeLabels] at h
    | cons e' es' =>
      simp only [edgeLabels, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, Nat.add_right_cancel_iff, Fin.val_inj] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨h1, h2⟩, ih h3]

/-- Reads `c` numerals in a row off the front of a word; nothing if one of them cannot be
read. -/
def readNumerals : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, w => some ([], w)
  | c + 1, w => (readNumeral 0 w).bind fun p => (readNumerals c p.2).map fun q => (p.1 :: q.1, q.2)

theorem readNumerals_flatMap (l : List ℕ) (w : List Bool) :
    readNumerals l.length (l.flatMap selfDelimitingNat ++ w) = some (l, w) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, readNumerals,
      readNumeral_selfDelimitingNat_append]
    simp [ih]

/-- The code can be read back: its first two numerals are the numbers `n` of vertices and `m` of
edges, and the next `2 * m` numerals are the labels of the ends of the edges, in order; then
the word is at its end. -/
theorem readNumerals_edgeListCode (n : ℕ) (es : List (Sym2 (Fin n))) :
    readNumerals 2 (edgeListCode ⟨n, es⟩) =
        some ([n, es.length], (edgeLabels es).flatMap selfDelimitingNat) ∧
      readNumerals (2 * es.length) ((edgeLabels es).flatMap selfDelimitingNat) =
        some (edgeLabels es, []) := by
  constructor
  · have h := readNumerals_flatMap [n, es.length] ((edgeLabels es).flatMap selfDelimitingNat)
    rw [← List.flatMap_append] at h
    rw [edgeListCode_eq_flatMap]
    exact h
  · have h := readNumerals_flatMap (edgeLabels es) []
    rwa [List.append_nil, length_edgeLabels] at h

/-- If the code of one multigraph begins the code of another, the two are equal: the code
determines the number of vertices, the number of edges and the list of edges in its order,
and shows where it ends. -/
theorem eq_of_edgeListCode_prefix {G G' : Σ n : ℕ, List (Sym2 (Fin n))}
    (h : edgeListCode G <+: edgeListCode G') : G = G' := by
  obtain ⟨n, es⟩ := G
  obtain ⟨n', es'⟩ := G'
  obtain ⟨t, ht⟩ := h
  have h1 := (readNumerals_edgeListCode n' es').1
  rw [← ht, edgeListCode_eq_flatMap] at h1
  have h2 := readNumerals_flatMap [n, es.length] ((edgeLabels es).flatMap selfDelimitingNat ++ t)
  rw [← List.append_assoc, ← List.flatMap_append] at h2
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h2
  rw [h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h1
  obtain ⟨⟨rfl, hm⟩, h3⟩ := h1
  have h4 := readNumerals_flatMap (edgeLabels es) t
  rw [h3, length_edgeLabels, hm, (readNumerals_edgeListCode n es').2] at h4
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  rw [edgeLabels_injective h4.1.symm]

/-- Different multigraphs, as lists of edges, have different codes: nothing is lost. -/
theorem edgeListCode_injective : Function.Injective edgeListCode :=
  fun _ _ h => eq_of_edgeListCode_prefix (h ▸ List.prefix_rfl)

/-- The length of the code: the lengths of the `2 + 2 * m` numerals. -/
theorem length_edgeListCode (n : ℕ) (es : List (Sym2 (Fin n))) :
    (edgeListCode ⟨n, es⟩).length =
      2 * (Nat.log 2 n + 1) + 2 + (2 * (Nat.log 2 es.length + 1) + 2) +
        ((edgeLabels es).map fun k => 2 * (Nat.log 2 k + 1) + 2).sum := by
  rw [edgeListCode_eq_flatMap]
  simp only [List.flatMap_cons, List.length_append, length_selfDelimitingNat, List.length_flatMap]
  omega

/-- The code is short: its length is bounded by a polynomial in the number of vertices plus the
number of edges. -/
theorem length_edgeListCode_le (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    (edgeListCode G).length ≤ 4 * (G.1 + G.2.length + 2) ^ 2 := by
  obtain ⟨n, es⟩ := G
  have key : ∀ l : List (Sym2 (Fin n)),
      ((edgeLabels l).flatMap selfDelimitingNat).length ≤ l.length * (4 * n + 8) := by
    intro l
    induction l with
    | nil => simp [edgeLabels]
    | cons e l ih =>
      obtain ⟨u, v, huv, -, h1, h2⟩ := edgeLabels_cons e l
      rw [huv, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
        List.length_cons]
      have hu := length_selfDelimitingNat_le u
      have hv := length_selfDelimitingNat_le v
      nlinarith
  rw [edgeListCode_eq_flatMap, List.flatMap_cons, List.flatMap_cons, List.length_append,
    List.length_append]
  have h1 := length_selfDelimitingNat_le n
  have h2 := length_selfDelimitingNat_le es.length
  have h3 := key es
  show _ ≤ 4 * (n + es.length + 2) ^ 2
  nlinarith

/-- The code of a multigraph is never empty, and it grows with the list of edges. -/
theorem length_edgeListCode_ge (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    8 + 8 * G.2.length ≤ (edgeListCode G).length := by
  obtain ⟨n, es⟩ := G
  rw [length_edgeListCode]
  have key : ∀ l : List ℕ, 4 * l.length ≤ (l.map fun k => 2 * (Nat.log 2 k + 1) + 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := key (edgeLabels es)
  rw [length_edgeLabels] at this
  show 8 + 8 * es.length ≤ _
  omega

end Graph
