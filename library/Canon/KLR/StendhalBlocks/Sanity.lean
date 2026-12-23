import Canon.KLR.StendhalBlocks
import Canon.Lemmas.KLR.OneStrand
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the black blocks of a Stendhal triple

The ends of the blocks are the numbers `κ m` of black strands on the left of the red strands.
The length and the entries of a block are computed, the blocks put side by side give back the
sequence of the labels, and the block before the first red strand is empty exactly when that
red strand has no black strand on its left, that is, when the triple is not violated. The
blocks are listed for the triples with one red and one black strand, for the triple
`i = (i, j, i)`, `κ = (0, 1)` with two red strands, and for triples without red strands.
-/

namespace KLR.StendhalBlocksSanity

open KLRAlgebra (Seq)

universe u

variable {I : Type u}

/-! ### Where the blocks begin and end -/

section General

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The block `m + 1` begins where the red strand `m` stands: after `κ m` black strands. -/
theorem blockStart_succ (s : StendhalTriple lam ν) (m : Fin l) :
    s.blockStart (m + 1) = s.kappa m :=
  dif_pos m.isLt

/-- The last block ends after all black strands. -/
theorem blockStart_last (s : StendhalTriple lam ν) : s.blockStart (l + 1) = Multiset.card ν :=
  dif_neg (lt_irrefl l)

/-- A block begins after at most all black strands. -/
theorem blockStart_le_card (s : StendhalTriple lam ν) (m : ℕ) :
    s.blockStart m ≤ Multiset.card ν := by
  rcases m with _ | m
  · exact Nat.zero_le _
  · by_cases h : m < l
    · have e : s.blockStart (m + 1) = s.kappa ⟨m, h⟩ := dif_pos h
      rw [e]
      exact Nat.lt_succ_iff.1 (s.kappa ⟨m, h⟩).isLt
    · have e : s.blockStart (m + 1) = Multiset.card ν := dif_neg h
      exact le_of_eq e

/-- A block does not end before it begins. -/
theorem blockStart_le_succ (s : StendhalTriple lam ν) (m : ℕ) :
    s.blockStart m ≤ s.blockStart (m + 1) := by
  rcases m with _ | m
  · exact Nat.zero_le _
  · by_cases h1 : m + 1 < l
    · have h0 : m < l := Nat.lt_of_succ_lt h1
      have e0 : s.blockStart (m + 1) = s.kappa ⟨m, h0⟩ := dif_pos h0
      have e1 : s.blockStart (m + 1 + 1) = s.kappa ⟨m + 1, h1⟩ := dif_pos h1
      rw [e0, e1]
      exact s.kappa.monotone (Fin.mk_le_mk.2 (Nat.le_succ m))
    · have e1 : s.blockStart (m + 1 + 1) = Multiset.card ν := dif_neg h1
      rw [e1]
      exact blockStart_le_card s (m + 1)

/-- The number of labels in a block. -/
theorem length_blackBlock (s : StendhalTriple lam ν) (m : Fin (l + 1)) :
    (s.blackBlock m).length = s.blockStart (m + 1) - s.blockStart m := by
  unfold StendhalTriple.blackBlock
  rw [List.length_drop, List.length_take, List.length_ofFn,
    Nat.min_eq_left (blockStart_le_card s _)]

/-- The `j`-th label of the block `m` is the label of the `j`-th black strand after the
beginning of the block. -/
theorem getElem_blackBlock (s : StendhalTriple lam ν) (m : Fin (l + 1)) (j : ℕ)
    (hj : j < (s.blackBlock m).length) :
    (s.blackBlock m)[j] = s.seq ⟨s.blockStart m + j, by
      have h1 := blockStart_le_card s (m + 1)
      have h2 := length_blackBlock s m
      omega⟩ := by
  simp [StendhalTriple.blackBlock]

end General

/-! ### The blocks cut the sequence into consecutive pieces -/

/-- The pieces of a list between consecutive cuts, put side by side, give the beginning of the
list up to the last cut. -/
theorem flatten_ofFn_take_drop {α : Type u} (L : List α) (b : ℕ → ℕ) (h0 : b 0 = 0)
    (hb : ∀ m, b m ≤ b (m + 1)) (M : ℕ) :
    (List.ofFn fun m : Fin M => (L.take (b (m + 1))).drop (b m)).flatten = L.take (b M) := by
  induction M with
  | zero => rw [List.ofFn_zero, List.flatten_nil, h0, List.take_zero]
  | succ M ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [ih]
    have h : L.take (b M) = (L.take (b (M + 1))).take (b M) := by
      rw [List.take_take, Nat.min_eq_left (hb M)]
    rw [h, List.take_append_drop]

section Flatten

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The black blocks, put side by side from the left, give back the sequence of the labels of
the black strands. -/
theorem flatten_blackBlock (s : StendhalTriple lam ν) :
    (List.ofFn s.blackBlock).flatten = List.ofFn s.seq := by
  have h := flatten_ofFn_take_drop (List.ofFn s.seq) s.blockStart rfl (blockStart_le_succ s)
    (l + 1)
  rw [blockStart_last, List.take_of_length_le (le_of_eq (List.length_ofFn))] at h
  exact h

/-- The lengths of the blocks add up to the number of black strands. -/
theorem sum_length_blackBlock (s : StendhalTriple lam ν) :
    ((List.ofFn s.blackBlock).map List.length).sum = Multiset.card ν := by
  rw [← List.length_flatten, flatten_blackBlock, List.length_ofFn]

end Flatten

/-! ### The first block and violated triples -/

section First

variable {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I}

/-- The block before the first red strand is empty exactly when the first red strand has no
black strand on its left. -/
theorem blackBlock_zero_eq_nil_iff (s : StendhalTriple lam ν) :
    s.blackBlock 0 = [] ↔ (s.kappa 0 : ℕ) = 0 := by
  rw [← List.length_eq_zero_iff, length_blackBlock]
  have e : s.blockStart ((0 : Fin (l + 1 + 1)) + 1) = s.kappa 0 := blockStart_succ s 0
  have e0 : s.blockStart ((0 : Fin (l + 1 + 1)) : ℕ) = 0 := rfl
  rw [e, e0, Nat.sub_zero]

/-- A triple is violated, its leftmost strand being black, exactly when the block before the
first red strand is not empty. -/
theorem isViolated_iff_blackBlock_zero_ne_nil (s : StendhalTriple lam ν) :
    s.IsViolated ↔ s.blackBlock 0 ≠ [] := by
  rw [Ne, blackBlock_zero_eq_nil_iff]
  constructor
  · rintro ⟨a, ha⟩ h0
    exact absurd (ha 0) (by rw [h0]; exact Nat.not_lt_zero _)
  · intro h
    have hpos : 0 < (s.kappa 0 : ℕ) := Nat.pos_of_ne_zero h
    have hν : 0 < Multiset.card ν := lt_of_lt_of_le hpos (Nat.lt_succ_iff.1 (s.kappa 0).isLt)
    exact ⟨⟨0, hν⟩, fun m => lt_of_lt_of_le hpos (s.kappa.monotone (Fin.zero_le m))⟩

end First

/-! ### Examples -/

section Examples

open StendhalTriple (oneRight oneLeft)

/-- Without red strands the only block is the whole sequence of labels. -/
theorem blackBlock_of_no_red {lam : Fin 0 → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple lam ν) : s.blackBlock 0 = List.ofFn s.seq := by
  have h := flatten_blackBlock s
  rwa [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h

/-- One red strand with the black strand on its right: the blocks are `()` and `(i)`. -/
theorem blackBlock_oneRight (lam : Fin 1 → I → ℕ) (i : I) :
    (oneRight lam i).blackBlock 0 = [] ∧ (oneRight lam i).blackBlock 1 = [i] :=
  ⟨rfl, rfl⟩

/-- One red strand with the black strand on its left: the blocks are `(i)` and `()`. -/
theorem blackBlock_oneLeft (lam : Fin 1 → I → ℕ) (i : I) :
    (oneLeft lam i).blackBlock 0 = [i] ∧ (oneLeft lam i).blackBlock 1 = [] :=
  ⟨rfl, rfl⟩

/-- The triple `i = (i, j, i)`, `κ = (0, 1)` for two red strands: the first red strand on the
left of all black strands, the second with one black strand on its left. -/
def sampleTriple (lam : Fin 2 → I → ℕ) (i j : I) : StendhalTriple lam ({i, j, i} : Multiset I) :=
  ⟨⟨![i, j, i], rfl⟩, ⟨![0, 1], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- The blocks of the triple `i = (i, j, i)`, `κ = (0, 1)` are `()`, `(i)` and `(j, i)`. -/
theorem blackBlock_sampleTriple (lam : Fin 2 → I → ℕ) (i j : I) :
    (sampleTriple lam i j).blackBlock 0 = [] ∧ (sampleTriple lam i j).blackBlock 1 = [i] ∧
      (sampleTriple lam i j).blackBlock 2 = [j, i] :=
  ⟨rfl, rfl, rfl⟩

end Examples

end KLR.StendhalBlocksSanity
