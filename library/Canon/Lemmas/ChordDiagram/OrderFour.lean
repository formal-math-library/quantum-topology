/-
The chord diagrams with four chords on one circle and their four-term combinations.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.FourTermSmall
import Mathlib.Tactic

/-!
# Chord diagrams of order four on one circle

There are eighteen chord diagrams with four chords on one circle
(`ChordDiagram.OnCircles.order_eq_four_iff`), the diagrams `ChordDiagram.fourDiagram i`. A word
with four letters, each named twice, is a Gauss code of one of them, and the number of that
diagram is found from the word in which every letter is renamed to the place of its first
occurrence (`ChordDiagram.fourIndex`, `ChordDiagram.OnCircles.mk_eq_fourDiagram`).

Every diagram has a row of six integers, its coordinates `ChordDiagram.fourCoord`. The
alternating sum of the rows of the four diagrams of any four-term combination is zero
(`ChordDiagram.fourTerm_fourCoord`): the four diagrams are given by a word of seven letters in
standard form, in which the moving chord is named once and three chords twice, there are 105 such
words, and the sums are evaluated for each of them (`ChordDiagram.standard_form_four`).
-/

namespace ChordDiagram

/-! ### Words in standard form -/

/-- The word obtained by renaming every letter to the place of its first occurrence. -/
def stdWord (u : List ℕ) : List ℕ :=
  u.map fun a => u.idxOf a

/-- On one circle the concatenation of a family of words is its only word. -/
private theorem flat_one (w : Fin 1 → List ℕ) : flat w = w 0 := by
  simp [flat]

/-- On one circle the standard form of a family is the standard form of its only word. -/
theorem standardize_one (w : Fin 1 → List ℕ) : standardize w = fun _ => stdWord (w 0) := by
  funext c
  rw [standardize_apply, flat_one, Subsingleton.elim c 0]
  rfl

/-- In the standard form of a word every letter is the place of its first occurrence. -/
theorem idxOf_stdWord (u : List ℕ) {a : ℕ} (ha : a ∈ stdWord u) : (stdWord u).idxOf a = a := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact idxOf_map_of_injOn (fun y hy z _ h => (List.idxOf_inj hy).mp h) hx

/-- A word in which every letter is the place of its first occurrence is its own standard
form. -/
theorem stdWord_eq_self {l : List ℕ} (hl : ∀ a ∈ l, l.idxOf a = a) : stdWord l = l := by
  unfold stdWord
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha => hl a ha

/-- In a word in which every letter is the place of its first occurrence, the letter at the
place `j` is at most `j`. -/
theorem getElem_le_of_idxOf_eq {l : List ℕ} (hl : ∀ a ∈ l, l.idxOf a = a) (j : ℕ)
    (hj : j < l.length) : l[j] ≤ j := by
  have h := idxOf_getElem_le l j hj
  rwa [hl _ (List.getElem_mem hj)] at h

/-- In a word in which every letter is the place of its first occurrence, the letter at the
place `j` is the place of its first occurrence among the first `j + 1` letters. -/
theorem idxOf_take_getElem {l : List ℕ} (hl : ∀ a ∈ l, l.idxOf a = a) (j : ℕ)
    (hj : j < l.length) : (l.take (j + 1)).idxOf l[j] = l[j] := by
  have hmem : l[j] ∈ l.take (j + 1) :=
    List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  have h := hl l[j] (List.getElem_mem hj)
  generalize l[j] = a at hmem h ⊢
  rw [← List.take_append_drop (j + 1) l, List.idxOf_append_of_mem hmem] at h
  exact h

/-- Renaming every letter to the place of its first occurrence does not change the diagram. -/
theorem codes_stdWord (u : List ℕ) :
    codes (fun _ : Fin 1 => stdWord u) = codes fun _ : Fin 1 => u := by
  refine codes_map (fun _ => u) (fun a => u.idxOf a) ?_
  intro a ha b _ h
  rw [flat_one] at ha
  exact (List.idxOf_inj ha).mp h

/-- On one circle a family of words is a Gauss code when every letter of its word is named
twice. -/
private theorem isCode_one_iff {w : Fin 1 → List ℕ} :
    IsCode w ↔ ∀ a ∈ w 0, (w 0).count a = 2 := by
  rw [isCode_iff_flat, flat_one]

/-- The standard form of a Gauss code on one circle: every letter is named twice. -/
theorem count_stdWord {w : Fin 1 → List ℕ} (h : IsCode w) {a : ℕ} (ha : a ∈ stdWord (w 0)) :
    (stdWord (w 0)).count a = 2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  unfold stdWord
  rw [count_map_of_injOn fun y hy h' => (List.idxOf_inj hy).mp h']
  exact isCode_one_iff.mp h x hx

/-! ### The eighteen diagrams -/

/-- Gauss codes of the eighteen chord diagrams with four chords on one circle. -/
def fourCode : Fin 18 → List ℕ :=
  ![[0, 0, 1, 1, 2, 2, 3, 3],
    [0, 0, 1, 1, 2, 3, 2, 3],
    [0, 0, 1, 1, 2, 3, 3, 2],
    [0, 0, 1, 2, 1, 3, 2, 3],
    [0, 0, 1, 2, 1, 3, 3, 2],
    [0, 0, 1, 2, 3, 1, 2, 3],
    [0, 0, 1, 2, 3, 1, 3, 2],
    [0, 0, 1, 2, 3, 2, 1, 3],
    [0, 0, 1, 2, 3, 2, 3, 1],
    [0, 0, 1, 2, 3, 3, 1, 2],
    [0, 0, 1, 2, 3, 3, 2, 1],
    [0, 1, 0, 1, 2, 3, 2, 3],
    [0, 1, 0, 2, 1, 3, 2, 3],
    [0, 1, 0, 2, 3, 1, 2, 3],
    [0, 1, 0, 2, 3, 1, 3, 2],
    [0, 1, 2, 0, 3, 1, 2, 3],
    [0, 1, 2, 0, 3, 2, 1, 3],
    [0, 1, 2, 3, 0, 1, 2, 3]]

/-- The eighteen words are Gauss codes. -/
theorem isCode_fourCode : ∀ i, IsCode (fun _ : Fin 1 => fourCode i) := by decide

/-- The eighteen words have eight letters. -/
theorem length_fourCode : ∀ i, (fourCode i).length = 8 := by decide

/-- The eighteen chord diagrams with four chords on one circle, numbered in the lexicographic
order of their least Gauss codes `fourCode`. -/
def fourDiagram (i : Fin 18) : OnCircles 1 :=
  OnCircles.mk (fun _ => fourCode i) (isCode_fourCode i)

/-- Each of the eighteen diagrams has four chords. -/
theorem order_fourDiagram (i : Fin 18) : (fourDiagram i).order = 4 := by
  unfold fourDiagram
  rw [OnCircles.order_mk, Fin.sum_univ_one, length_fourCode]

/-- The 105 words with four letters, each named twice, in which every letter is the place of its
first occurrence, each with the number of its diagram among the eighteen. -/
def fourTable : List (List ℕ × Fin 18) :=
  [([0, 0, 2, 2, 4, 4, 6, 6], 0), ([0, 1, 1, 3, 3, 5, 5, 0], 0), ([0, 0, 2, 2, 4, 5, 4, 5], 1),
    ([0, 0, 2, 3, 2, 3, 6, 6], 1), ([0, 1, 0, 1, 4, 4, 6, 6], 1), ([0, 1, 0, 3, 3, 5, 5, 1], 1),
    ([0, 1, 1, 3, 3, 5, 0, 5], 1), ([0, 1, 1, 3, 4, 3, 4, 0], 1), ([0, 1, 2, 1, 2, 5, 5, 0], 1),
    ([0, 1, 2, 2, 4, 4, 0, 1], 1), ([0, 0, 2, 2, 4, 5, 5, 4], 2), ([0, 0, 2, 3, 3, 2, 6, 6], 2),
    ([0, 0, 2, 3, 3, 5, 5, 2], 2), ([0, 1, 1, 0, 4, 4, 6, 6], 2), ([0, 1, 1, 3, 3, 0, 6, 6], 2),
    ([0, 1, 1, 3, 4, 4, 3, 0], 2), ([0, 1, 2, 2, 1, 5, 5, 0], 2), ([0, 1, 2, 2, 4, 4, 1, 0], 2),
    ([0, 0, 2, 3, 2, 5, 3, 5], 3), ([0, 1, 0, 3, 1, 3, 6, 6], 3), ([0, 1, 0, 3, 3, 5, 1, 5], 3),
    ([0, 1, 1, 3, 4, 3, 0, 4], 3), ([0, 1, 2, 0, 2, 5, 5, 1], 3), ([0, 1, 2, 1, 4, 2, 4, 0], 3),
    ([0, 1, 2, 1, 4, 4, 0, 2], 3), ([0, 1, 2, 2, 4, 0, 4, 1], 3), ([0, 0, 2, 3, 2, 5, 5, 3], 4),
    ([0, 0, 2, 3, 3, 5, 2, 5], 4), ([0, 1, 0, 3, 3, 1, 6, 6], 4), ([0, 1, 1, 3, 0, 3, 6, 6], 4),
    ([0, 1, 1, 3, 4, 4, 0, 3], 4), ([0, 1, 2, 1, 4, 4, 2, 0], 4), ([0, 1, 2, 2, 0, 5, 5, 1], 4),
    ([0, 1, 2, 2, 4, 1, 4, 0], 4), ([0, 0, 2, 3, 4, 2, 3, 4], 5), ([0, 1, 1, 3, 4, 0, 3, 4], 5),
    ([0, 1, 2, 0, 1, 2, 6, 6], 5), ([0, 1, 2, 0, 1, 5, 5, 2], 5), ([0, 1, 2, 0, 4, 4, 1, 2], 5),
    ([0, 1, 2, 2, 4, 0, 1, 4], 5), ([0, 1, 2, 3, 1, 2, 3, 0], 5), ([0, 1, 2, 3, 3, 0, 1, 2], 5),
    ([0, 0, 2, 3, 4, 2, 4, 3], 6), ([0, 1, 0, 3, 4, 4, 1, 3], 6), ([0, 1, 1, 3, 0, 5, 3, 5], 6),
    ([0, 1, 2, 0, 2, 1, 6, 6], 6), ([0, 1, 2, 1, 0, 5, 5, 2], 6), ([0, 1, 2, 2, 4, 1, 0, 4], 6),
    ([0, 1, 2, 3, 1, 3, 2, 0], 6), ([0, 1, 2, 3, 3, 0, 2, 1], 6), ([0, 0, 2, 3, 4, 3, 2, 4], 7),
    ([0, 1, 0, 3, 1, 5, 5, 3], 7), ([0, 1, 1, 3, 4, 0, 4, 3], 7), ([0, 1, 2, 0, 4, 4, 2, 1], 7),
    ([0, 1, 2, 1, 0, 2, 6, 6], 7), ([0, 1, 2, 2, 0, 5, 1, 5], 7), ([0, 1, 2, 3, 2, 1, 3, 0], 7),
    ([0, 1, 2, 3, 3, 1, 0, 2], 7), ([0, 0, 2, 3, 4, 3, 4, 2], 8), ([0, 1, 0, 1, 4, 5, 5, 4], 8),
    ([0, 1, 0, 3, 4, 4, 3, 1], 8), ([0, 1, 1, 0, 4, 5, 4, 5], 8), ([0, 1, 2, 1, 2, 0, 6, 6], 8),
    ([0, 1, 2, 2, 1, 5, 0, 5], 8), ([0, 1, 2, 3, 2, 3, 1, 0], 8), ([0, 1, 2, 3, 3, 2, 0, 1], 8),
    ([0, 0, 2, 3, 4, 4, 2, 3], 9), ([0, 1, 1, 3, 0, 5, 5, 3], 9), ([0, 1, 2, 2, 0, 1, 6, 6], 9),
    ([0, 1, 2, 3, 3, 1, 2, 0], 9), ([0, 0, 2, 3, 4, 4, 3, 2], 10), ([0, 1, 1, 0, 4, 5, 5, 4], 10),
    ([0, 1, 2, 2, 1, 0, 6, 6], 10), ([0, 1, 2, 3, 3, 2, 1, 0], 10), ([0, 1, 0, 1, 4, 5, 4, 5], 11),
    ([0, 1, 0, 3, 4, 3, 4, 1], 11), ([0, 1, 2, 1, 2, 5, 0, 5], 11), ([0, 1, 2, 3, 2, 3, 0, 1], 11),
    ([0, 1, 0, 3, 1, 5, 3, 5], 12), ([0, 1, 0, 3, 4, 3, 1, 4], 12), ([0, 1, 2, 0, 2, 5, 1, 5], 12),
    ([0, 1, 2, 0, 4, 2, 4, 1], 12), ([0, 1, 2, 1, 4, 0, 4, 2], 12), ([0, 1, 2, 1, 4, 2, 0, 4], 12),
    ([0, 1, 2, 3, 1, 3, 0, 2], 12), ([0, 1, 2, 3, 2, 0, 3, 1], 12), ([0, 1, 0, 3, 4, 1, 3, 4], 13),
    ([0, 1, 2, 0, 1, 5, 2, 5], 13), ([0, 1, 2, 0, 4, 1, 4, 2], 13), ([0, 1, 2, 1, 4, 0, 2, 4], 13),
    ([0, 1, 2, 3, 0, 2, 3, 1], 13), ([0, 1, 2, 3, 0, 3, 1, 2], 13), ([0, 1, 2, 3, 1, 2, 0, 3], 13),
    ([0, 1, 2, 3, 2, 0, 1, 3], 13), ([0, 1, 0, 3, 4, 1, 4, 3], 14), ([0, 1, 2, 1, 0, 5, 2, 5], 14),
    ([0, 1, 2, 3, 0, 3, 2, 1], 14), ([0, 1, 2, 3, 2, 1, 0, 3], 14), ([0, 1, 2, 0, 4, 1, 2, 4], 15),
    ([0, 1, 2, 3, 0, 1, 3, 2], 15), ([0, 1, 2, 3, 0, 2, 1, 3], 15), ([0, 1, 2, 3, 1, 0, 2, 3], 15),
    ([0, 1, 2, 0, 4, 2, 1, 4], 16), ([0, 1, 2, 3, 1, 0, 3, 2], 16), ([0, 1, 2, 3, 0, 1, 2, 3], 17)]

/-- The number, among the eighteen diagrams, of the diagram of a word with four letters each
named twice; `none` for any other word. -/
def fourIndex (u : List ℕ) : Option (Fin 18) :=
  (fourTable.find? fun p => p.1 == stdWord u).map Prod.snd

/-- Every word of the table is the standard form of a rotation of the code whose number stands
next to it. -/
theorem fourTable_spec : ∀ p ∈ fourTable, ∃ r ∈ List.range 8,
    p.1 = stdWord ((fourCode p.2).rotate r) := by
  decide +kernel

/-- Every word of the table is a code of the diagram whose number stands next to it. -/
theorem codes_fourTable {p : List ℕ × Fin 18} (hp : p ∈ fourTable) :
    codes (fun _ : Fin 1 => p.1) = codes fun _ : Fin 1 => fourCode p.2 := by
  obtain ⟨r, -, hr⟩ := fourTable_spec p hp
  rw [hr, codes_stdWord]
  exact codes_eq_of_isRotated fun _ => ⟨r, rfl⟩

/-- A Gauss code on one circle whose word has the number `i` is a code of the diagram
`fourDiagram i`. -/
theorem OnCircles.mk_eq_fourDiagram {w : Fin 1 → List ℕ} (h : IsCode w) {i : Fin 18}
    (hi : fourIndex (w 0) = some i) : OnCircles.mk w h = fourDiagram i := by
  unfold fourIndex at hi
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hi
  have hmem := List.mem_of_find?_eq_some hp
  have hstd : p.1 = stdWord (w 0) := by simpa using List.find?_some hp
  apply Subtype.ext
  show codes w = codes fun _ => fourCode p.2
  rw [← codes_fourTable hmem, hstd, codes_stdWord]
  congr 1
  funext c
  rw [Subsingleton.elim c 0]

/-- No two of the eighteen codes have rotations with the same standard form. -/
theorem fourCode_rotate_ne : ∀ i j : Fin 18, ∀ r ∈ List.range 8,
    stdWord (fourCode j) = stdWord ((fourCode i).rotate r) → i = j := by
  decide +kernel

/-- The eighteen diagrams are different from each other. -/
theorem fourDiagram_injective : Function.Injective fourDiagram := by
  intro i j h
  have hc : codes (fun _ : Fin 1 => fourCode i) = codes fun _ : Fin 1 => fourCode j :=
    congrArg Subtype.val h
  have hmem := standardize_mem_codes fun _ : Fin 1 => fourCode j
  rw [← hc] at hmem
  obtain ⟨v, hv, hs⟩ := mem_codes.mp hmem
  obtain ⟨n, hn⟩ := hv 0
  rw [standardize_one, standardize_one] at hs
  have hs' : stdWord (fourCode j) = stdWord (v 0) := congrFun hs 0
  rw [← hn, ← List.rotate_mod, length_fourCode] at hs'
  exact fourCode_rotate_ne i j (n % 8) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hs'

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 1000000 in
/-- Every word of eight letters in standard form in which each letter is named twice has a
number. The letters are chosen one at a time, each being the place of its first occurrence. -/
theorem isSome_fourIndex :
    ∀ x₁ : Fin 2, ([0, ↑x₁] : List ℕ).idxOf (x₁ : ℕ) = x₁ →
    ∀ x₂ : Fin 3, ([0, ↑x₁, ↑x₂] : List ℕ).idxOf (x₂ : ℕ) = x₂ →
    ∀ x₃ : Fin 4, ([0, ↑x₁, ↑x₂, ↑x₃] : List ℕ).idxOf (x₃ : ℕ) = x₃ →
    ∀ x₄ : Fin 5, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄] : List ℕ).idxOf (x₄ : ℕ) = x₄ →
    ∀ x₅ : Fin 6, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅] : List ℕ).idxOf (x₅ : ℕ) = x₅ →
    ∀ x₆ : Fin 7, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).idxOf (x₆ : ℕ) = x₆ →
    ∀ x₇ : Fin 8, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆, ↑x₇] : List ℕ).idxOf (x₇ : ℕ) = x₇ →
    (∀ a ∈ ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆, ↑x₇] : List ℕ),
        ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆, ↑x₇] : List ℕ).count a = 2) →
      (fourIndex ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆, ↑x₇] : List ℕ)).isSome = true := by
  decide +kernel

/-- The chord diagrams with four chords on one circle are the eighteen diagrams
`fourDiagram i`. -/
theorem OnCircles.order_eq_four_iff (D : OnCircles 1) :
    D.order = 4 ↔ ∃ i, D = fourDiagram i := by
  constructor
  · intro hD
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [OnCircles.order_mk, Fin.sum_univ_one] at hD
    have hlen : (w 0).length = 8 := by
      have h := hw.length_flat
      rw [flat_one] at h
      omega
    have hstd : ∀ a ∈ stdWord (w 0), (stdWord (w 0)).idxOf a = a := fun a ha =>
      idxOf_stdWord (w 0) ha
    have hcount : ∀ a ∈ stdWord (w 0), (stdWord (w 0)).count a = 2 := fun a ha =>
      count_stdWord hw ha
    have hlen' : (stdWord (w 0)).length = 8 := by rw [stdWord, List.length_map, hlen]
    have hsome : (fourIndex (w 0)).isSome = true := by
      have hidx : fourIndex (w 0) = fourIndex (stdWord (w 0)) := by
        unfold fourIndex
        rw [stdWord_eq_self hstd]
      rw [hidx]
      generalize stdWord (w 0) = l at hstd hcount hlen'
      rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, _ |
        ⟨x₈, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen' <;>
        try omega
      have hle := getElem_le_of_idxOf_eq hstd
      have h0 : x₀ = 0 := Nat.le_zero.mp (hle 0 (by simp))
      have h1 : x₁ < 2 := Nat.lt_succ_of_le (hle 1 (by simp))
      have h2 : x₂ < 3 := Nat.lt_succ_of_le (hle 2 (by simp))
      have h3 : x₃ < 4 := Nat.lt_succ_of_le (hle 3 (by simp))
      have h4 : x₄ < 5 := Nat.lt_succ_of_le (hle 4 (by simp))
      have h5 : x₅ < 6 := Nat.lt_succ_of_le (hle 5 (by simp))
      have h6 : x₆ < 7 := Nat.lt_succ_of_le (hle 6 (by simp))
      have h7 : x₇ < 8 := Nat.lt_succ_of_le (hle 7 (by simp))
      subst h0
      exact isSome_fourIndex ⟨x₁, h1⟩ (idxOf_take_getElem hstd 1 (by simp))
        ⟨x₂, h2⟩ (idxOf_take_getElem hstd 2 (by simp))
        ⟨x₃, h3⟩ (idxOf_take_getElem hstd 3 (by simp))
        ⟨x₄, h4⟩ (idxOf_take_getElem hstd 4 (by simp))
        ⟨x₅, h5⟩ (idxOf_take_getElem hstd 5 (by simp))
        ⟨x₆, h6⟩ (idxOf_take_getElem hstd 6 (by simp))
        ⟨x₇, h7⟩ (idxOf_take_getElem hstd 7 (by simp)) hcount
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨i, OnCircles.mk_eq_fourDiagram hw hi⟩
  · rintro ⟨i, rfl⟩
    exact order_fourDiagram i

/-! ### Coordinates -/

/-- The coordinates of the eighteen diagrams: the class of `fourDiagram i` in the space of chord
diagrams is the combination, with the coefficients `fourCoord i j`, of the classes of the six
diagrams `fourDiagram (fourBasisIndex j)`. -/
def fourCoord : Fin 18 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, -1, 2, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, -1, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 1, -1, 1, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, -1, 1],
    ![0, 1, -2, 0, 1, 1]]

/-- The numbers of the six diagrams whose classes form a basis. -/
def fourBasisIndex : Fin 6 → Fin 18 :=
  ![0, 1, 3, 12, 13, 15]

/-- The coordinates of the six diagrams of the basis. -/
theorem fourCoord_fourBasisIndex :
    ∀ j j', fourCoord (fourBasisIndex j) j' = if j' = j then 1 else 0 := by
  decide

/-- The four words have numbers, and the alternating sum of the coordinates of their diagrams
vanishes. -/
def fourCheck (u₁ u₂ u₃ u₄ : List ℕ) : Bool :=
  match fourIndex u₁, fourIndex u₂, fourIndex u₃, fourIndex u₄ with
  | some k₁, some k₂, some k₃, some k₄ =>
      decide (∀ j, fourCoord k₁ j - fourCoord k₂ j + fourCoord k₃ j - fourCoord k₄ j = 0)
  | _, _, _, _ => false

/-- If the check succeeds, the four words have numbers, and the alternating sum of the
coordinates of their diagrams vanishes. -/
theorem exists_of_fourCheck {u₁ u₂ u₃ u₄ : List ℕ} (h : fourCheck u₁ u₂ u₃ u₄ = true) :
    ∃ k₁ k₂ k₃ k₄, fourIndex u₁ = some k₁ ∧ fourIndex u₂ = some k₂ ∧ fourIndex u₃ = some k₃ ∧
      fourIndex u₄ = some k₄ ∧
      ∀ j, fourCoord k₁ j - fourCoord k₂ j + fourCoord k₃ j - fourCoord k₄ j = 0 := by
  unfold fourCheck at h
  cases h₁ : fourIndex u₁ <;> cases h₂ : fourIndex u₂ <;> cases h₃ : fourIndex u₃ <;>
    cases h₄ : fourIndex u₄ <;> simp only [h₁, h₂, h₃, h₄] at h <;>
    first
      | exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, of_decide_eq_true h⟩
      | exact absurd h (by simp)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 1000000 in
/-- The four-term combinations of diagrams with four chords on one circle with a given moving
letter `b`: the part of `standard_form_four` for that letter. -/
private theorem standard_form_four_of (b : Fin 7) :
    ∀ x₁ : Fin 2, ([0, ↑x₁] : List ℕ).idxOf (x₁ : ℕ) = x₁ →
    ∀ x₂ : Fin 3, ([0, ↑x₁, ↑x₂] : List ℕ).idxOf (x₂ : ℕ) = x₂ →
    ∀ x₃ : Fin 4, ([0, ↑x₁, ↑x₂, ↑x₃] : List ℕ).idxOf (x₃ : ℕ) = x₃ →
    ∀ x₄ : Fin 5, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄] : List ℕ).idxOf (x₄ : ℕ) = x₄ →
    ∀ x₅ : Fin 6, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅] : List ℕ).idxOf (x₅ : ℕ) = x₅ →
    ∀ x₆ : Fin 7, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).idxOf (x₆ : ℕ) = x₆ →
    (∀ a ∈ (b : ℕ) :: ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ),
      ((b : ℕ) :: ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)).count a = 2) →
    ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ →
      ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)[(i₁ : ℕ)]? =
        ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)[(i₂ : ℕ)]? →
      fourCheck (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx (i₁ : ℕ) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx ((i₁ : ℕ) + 1) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx (i₂ : ℕ) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx ((i₂ : ℕ) + 1) (b : ℕ)) = true := by
  fin_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The four-term combinations of diagrams with four chords on one circle: for every word of
seven letters in standard form, in which the moving letter `b` is named once and three letters
twice, and for any two places `i₁` and `i₂` of one of these, the alternating sum of the
coordinates of the four diagrams vanishes. -/
theorem standard_form_four :
    ∀ x₁ : Fin 2, ([0, ↑x₁] : List ℕ).idxOf (x₁ : ℕ) = x₁ →
    ∀ x₂ : Fin 3, ([0, ↑x₁, ↑x₂] : List ℕ).idxOf (x₂ : ℕ) = x₂ →
    ∀ x₃ : Fin 4, ([0, ↑x₁, ↑x₂, ↑x₃] : List ℕ).idxOf (x₃ : ℕ) = x₃ →
    ∀ x₄ : Fin 5, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄] : List ℕ).idxOf (x₄ : ℕ) = x₄ →
    ∀ x₅ : Fin 6, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅] : List ℕ).idxOf (x₅ : ℕ) = x₅ →
    ∀ x₆ : Fin 7, ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).idxOf (x₆ : ℕ) = x₆ →
    ∀ b : Fin 7, (∀ a ∈ (b : ℕ) :: ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ),
      ((b : ℕ) :: ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)).count a = 2) →
    ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ →
      ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)[(i₁ : ℕ)]? =
        ([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ)[(i₂ : ℕ)]? →
      fourCheck (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx (i₁ : ℕ) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx ((i₁ : ℕ) + 1) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx (i₂ : ℕ) (b : ℕ))
        (([0, ↑x₁, ↑x₂, ↑x₃, ↑x₄, ↑x₅, ↑x₆] : List ℕ).insertIdx ((i₂ : ℕ) + 1) (b : ℕ)) = true :=
  fun x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄ x₅ h₅ x₆ h₆ b =>
    standard_form_four_of b x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄ x₅ h₅ x₆ h₆


/-! ### Four-term combinations on one circle in standard form -/

/-- Putting a letter into a word at any place gives a Gauss code on one circle when every letter
is named twice in the word with the new letter. -/
theorem isCode_insertIdx {l : List ℕ} {b i : ℕ} (hi : i ≤ l.length)
    (h : ∀ x ∈ b :: l, (b :: l).count x = 2) : IsCode fun _ : Fin 1 => l.insertIdx i b := by
  rw [isCode_one_iff]
  intro x hx
  have hp := List.perm_insertIdx b l hi
  rw [hp.count_eq]
  exact h x (hp.mem_iff.mp hx)

/-- If putting a letter into a word gives a Gauss code on one circle, every letter is named twice
in the word with the new letter. -/
theorem count_cons_of_isCode_insertIdx {l : List ℕ} {b i : ℕ} (hi : i ≤ l.length)
    (h : IsCode fun _ : Fin 1 => l.insertIdx i b) : ∀ x ∈ b :: l, (b :: l).count x = 2 := by
  rw [isCode_one_iff] at h
  intro x hx
  have hp := List.perm_insertIdx b l hi
  rw [← hp.count_eq]
  exact h x (hp.mem_iff.mpr hx)

/-- The four diagrams of a four-term combination on one circle are given by a word in which
every letter is the place of its first occurrence. The moving letter `b'` is named once in the
word and every other letter twice, and the fixed letter stands at the two different places `i₁`
and `i₂`. -/
theorem exists_standard_word (w : Fin 1 → List ℕ) (a b : ℕ) (c₁ c₂ : Fin 1) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAt w c₁ (i₁ + 1) b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAt w c₂ (i₂ + 1) b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    ∃ (l : List ℕ) (b' : ℕ) (g₁ : IsCode fun _ : Fin 1 => l.insertIdx i₁ b')
      (g₂ : IsCode fun _ : Fin 1 => l.insertIdx (i₁ + 1) b')
      (g₃ : IsCode fun _ : Fin 1 => l.insertIdx i₂ b')
      (g₄ : IsCode fun _ : Fin 1 => l.insertIdx (i₂ + 1) b'),
      (∀ x ∈ l, l.idxOf x = x) ∧ (∀ x ∈ b' :: l, (b' :: l).count x = 2) ∧ b' < l.length ∧
        i₁ < l.length ∧ i₂ < l.length ∧ i₁ ≠ i₂ ∧ l[i₁]? = l[i₂]? ∧
        OnCircles.mk _ h₁ = OnCircles.mk _ g₁ ∧ OnCircles.mk _ h₂ = OnCircles.mk _ g₂ ∧
        OnCircles.mk _ h₃ = OnCircles.mk _ g₃ ∧ OnCircles.mk _ h₄ = OnCircles.mk _ g₄ := by
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
  have hcount : ∀ x ∈ b :: w 0, (b :: w 0).count x = 2 :=
    count_cons_of_isCode_insertIdx hi₁.le (insertAt_one w 0 i₁ b ▸ h₁)
  have hb : b ∈ w 0 := by
    have h := hcount b List.mem_cons_self
    rw [List.count_cons_self] at h
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨g₁, e₁⟩ := exists_mk_insertAt_eq w 0 i₁ b hb h₁
  obtain ⟨g₂, e₂⟩ := exists_mk_insertAt_eq w 0 (i₁ + 1) b hb h₂
  obtain ⟨g₃, e₃⟩ := exists_mk_insertAt_eq w 0 i₂ b hb h₃
  obtain ⟨g₄, e₄⟩ := exists_mk_insertAt_eq w 0 (i₂ + 1) b hb h₄
  have hinj : ∀ y ∈ b :: w 0, ∀ z, (w 0).idxOf y = (w 0).idxOf z → y = z := by
    intro y hy z h
    have hy' : y ∈ w 0 := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact hy
    exact (List.idxOf_inj hy').mp h
  refine ⟨stdWord (w 0), (w 0).idxOf b, g₁, g₂, g₃, g₄, fun x hx => idxOf_stdWord (w 0) hx, ?_,
    ?_, ?_, ?_, ?_, ?_, e₁, e₂, e₃, e₄⟩
  · intro x hx
    have hmap : (w 0).idxOf b :: stdWord (w 0) = (b :: w 0).map fun y => (w 0).idxOf y := rfl
    rw [hmap] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [count_map_of_injOn (f := fun y => (w 0).idxOf y) (a := y)
      fun z _ h => (hinj y hy z h.symm).symm]
    exact hcount y hy
  · rw [stdWord, List.length_map]
    exact List.idxOf_lt_length_of_mem hb
  · rw [stdWord, List.length_map]
    exact hi₁
  · rw [stdWord, List.length_map]
    exact hi₂
  · intro h
    exact hne (by rw [h])
  · rw [stdWord, List.getElem?_map, List.getElem?_map, ha₁, ha₂]

/-- The four diagrams of a four-term combination on one circle either all have an order other
than four, or are four of the eighteen diagrams, and then the alternating sum of their
coordinates vanishes. -/
theorem fourTerm_fourCoord (w : Fin 1 → List ℕ) (a b : ℕ) (c₁ c₂ : Fin 1) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAt w c₁ (i₁ + 1) b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAt w c₂ (i₂ + 1) b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    ((OnCircles.mk _ h₁).order ≠ 4 ∧ (OnCircles.mk _ h₂).order ≠ 4 ∧
        (OnCircles.mk _ h₃).order ≠ 4 ∧ (OnCircles.mk _ h₄).order ≠ 4) ∨
      ∃ k₁ k₂ k₃ k₄, OnCircles.mk _ h₁ = fourDiagram k₁ ∧ OnCircles.mk _ h₂ = fourDiagram k₂ ∧
        OnCircles.mk _ h₃ = fourDiagram k₃ ∧ OnCircles.mk _ h₄ = fourDiagram k₄ ∧
        ∀ j, fourCoord k₁ j - fourCoord k₂ j + fourCoord k₃ j - fourCoord k₄ j = 0 := by
  obtain ⟨l, b', g₁, g₂, g₃, g₄, hstd, hcount, hb', hi₁, hi₂, hne', ha, e₁, e₂, e₃, e₄⟩ :=
    exists_standard_word w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  rw [e₁, e₂, e₃, e₄]
  by_cases hlen : l.length = 7
  · right
    rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ |
      ⟨x₇, t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
    have hle := getElem_le_of_idxOf_eq hstd
    have h0 : x₀ = 0 := Nat.le_zero.mp (hle 0 (by simp))
    have h1 : x₁ < 2 := Nat.lt_succ_of_le (hle 1 (by simp))
    have h2 : x₂ < 3 := Nat.lt_succ_of_le (hle 2 (by simp))
    have h3 : x₃ < 4 := Nat.lt_succ_of_le (hle 3 (by simp))
    have h4 : x₄ < 5 := Nat.lt_succ_of_le (hle 4 (by simp))
    have h5 : x₅ < 6 := Nat.lt_succ_of_le (hle 5 (by simp))
    have h6 : x₆ < 7 := Nat.lt_succ_of_le (hle 6 (by simp))
    subst h0
    have hcheck := standard_form_four ⟨x₁, h1⟩ (idxOf_take_getElem hstd 1 (by simp))
      ⟨x₂, h2⟩ (idxOf_take_getElem hstd 2 (by simp))
      ⟨x₃, h3⟩ (idxOf_take_getElem hstd 3 (by simp))
      ⟨x₄, h4⟩ (idxOf_take_getElem hstd 4 (by simp))
      ⟨x₅, h5⟩ (idxOf_take_getElem hstd 5 (by simp))
      ⟨x₆, h6⟩ (idxOf_take_getElem hstd 6 (by simp)) ⟨b', hb'⟩ hcount ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      (fun h => hne' (congrArg Fin.val h)) ha
    obtain ⟨k₁, k₂, k₃, k₄, f₁, f₂, f₃, f₄, hk⟩ := exists_of_fourCheck hcheck
    exact ⟨k₁, k₂, k₃, k₄, OnCircles.mk_eq_fourDiagram g₁ f₁, OnCircles.mk_eq_fourDiagram g₂ f₂,
      OnCircles.mk_eq_fourDiagram g₃ f₃, OnCircles.mk_eq_fourDiagram g₄ f₄, hk⟩
  · left
    have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
    rw [OnCircles.order_mk_insertIdx hi₁.le, OnCircles.order_mk_insertIdx hi₁,
      OnCircles.order_mk_insertIdx hi₂.le, OnCircles.order_mk_insertIdx hi₂]
    omega

end ChordDiagram
