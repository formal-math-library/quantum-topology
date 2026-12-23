/-
Letters that many discs of knot diagrams give up or do not bear.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Directions
import Canon.JonesUnknot.Proofs.Halves.Masks
import Canon.JonesUnknot.Proofs.Halves.ShrinkingLetters

/-!
# Letters in columns

For each letter there is a column that tells for many discs, one in each lane, whether the disc
gives up the crossing of the letter to the other disc of a diagram, or whether it is no part of a
least diagram after this letter.  Both are known from the crossings in the order in which they have
been added: a new crossing is given up itself, and another one if the two can change their order.

* `RefinedNotions.JonesUnknot.LetterColumns.Marks`: what the columns tell.
* `RefinedNotions.JonesUnknot.LetterColumns.marks_readWords`: the columns for the discs of many words.
* `RefinedNotions.JonesUnknot.LetterColumns.follows_givenTable`: the letters that a disc gives up.
* `RefinedNotions.JonesUnknot.LetterColumns.follows_shrinkingTable`: the letters that a disc does not
  bear.
-/

namespace RefinedNotions.JonesUnknot

open Disc
open Lanes (item call)

namespace LetterColumns

/-- The number of the letter `l` at a disc with `m` arcs on its rim. -/
def index (m l : ℕ) : ℕ := (if m = 4 then 0 else if m = 6 then 24 else 60) + l

/-- The old letters from which the letters come that a disc gives up after a crossing is added, for
each kind of crossings and for each letter: the number `108` stands for the new crossing. -/
def givenTable : List (List (List ℕ)) :=
  [[[24, 52, 56], [25, 53, 57], [26, 58], [27, 59], [], [], [30], [31], [32, 35], [33, 34], [], [],
    [36, 39, 40], [37, 38, 41], [], [], [], [], [], [108], [], [], [], [], [60, 100, 104],
    [61, 101, 105], [62, 106], [63, 107], [64], [65], [66], [67], [68], [69], [70], [71], [72],
    [73], [74], [75], [76], [77], [78], [79], [80, 83], [81, 82], [], [], [84, 87, 88],
    [85, 86, 89], [], [], [], [], [], [108]],
   [[24, 52, 56], [25, 53, 57], [26, 58], [27, 59], [], [], [30], [31], [32, 35], [33, 34], [], [],
    [36, 39, 40], [37, 38, 41], [], [], [], [], [108], [], [], [], [], [], [60, 100, 104],
    [61, 101, 105], [62, 106], [63, 107], [64], [65], [66], [67], [68], [69], [70], [71], [72],
    [73], [74], [75], [76], [77], [78], [79], [80, 83], [81, 82], [], [], [84, 87, 88],
    [85, 86, 89], [], [], [], [], [108]],
   [[0, 20], [1, 21], [2, 5, 22], [3, 4, 23], [], [], [6, 9], [7, 8], [], [], [], [], [], [], [108],
    [], [], [], [], [], [], [], [], [], [24, 56], [25, 57], [26, 58], [27, 59], [28], [29], [30],
    [31], [32], [33], [34], [35], [36], [37], [38, 41], [39, 40], [], [], [42, 45], [43, 44], [],
    [], [], [], [], [], [108], [], [], [], [], [], [], [], [], [], [60, 104], [61, 105], [62, 106],
    [63, 107], [64], [65], [66], [67], [68], [69], [70], [71], [72], [73], [74], [75], [76], [77],
    [78], [79], [80], [81], [82], [83], [84], [85], [86, 89], [87, 88], [], [], [90, 93], [91, 92],
    [], [], [], [], [], [], [108]],
   [[0, 20], [1, 21], [2, 5, 22], [3, 4, 23], [], [], [6, 9], [7, 8], [], [], [], [], [], [], [],
    [108], [], [], [], [], [], [], [], [], [24, 56], [25, 57], [26, 58], [27, 59], [28], [29], [30],
    [31], [32], [33], [34], [35], [36], [37], [38, 41], [39, 40], [], [], [42, 45], [43, 44], [],
    [], [], [], [], [], [], [108], [], [], [], [], [], [], [], [], [60, 104], [61, 105], [62, 106],
    [63, 107], [64], [65], [66], [67], [68], [69], [70], [71], [72], [73], [74], [75], [76], [77],
    [78], [79], [80], [81], [82], [83], [84], [85], [86, 89], [87, 88], [], [], [90, 93], [91, 92],
    [], [], [], [], [], [], [], [108]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [], [], [12], [13], [], [], [], [], [], [],
    [], [], [], [108], [], [], [], [], [], [], [], [], [], [], [], [], [24], [25], [26], [27], [28],
    [29], [30], [31], [32], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [43], [44],
    [45], [], [], [48], [49], [], [], [], [], [], [], [], [], [], [108]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [], [], [12], [13], [], [], [], [], [], [],
    [], [], [108], [], [], [], [], [], [], [], [], [], [], [], [], [], [24], [25], [26], [27], [28],
    [29], [30], [31], [32], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [43], [44],
    [45], [], [], [48], [49], [], [], [], [], [], [], [], [], [108]]]

/-- The old letters from which the letters come that a disc does not bear after a crossing is added,
for each kind of crossings and for each letter: the number `108` stands for letters that cannot
follow the new crossing. -/
def shrinkingTable : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [42], [43], [44], [45], [46], [47], [48], [49], [50], [51], [], [],
    [54], [55], [], [], [], [], [], [], [], [], [], [], [78], [79], [80], [81], [82], [83], [84],
    [85], [86], [87], [88], [89], [90], [91], [92], [93], [94], [95], [96], [97], [98], [99], [],
    [], [102], [103]],
   [[], [], [], [], [], [], [42], [43], [44], [45], [46], [47], [48], [49], [50], [51], [], [],
    [54], [55], [], [], [], [], [], [], [], [], [], [], [78], [79], [80], [81], [82], [83], [84],
    [85], [86], [87], [88], [89], [90], [91], [92], [93], [94], [95], [96], [97], [98], [99], [],
    [], [102], [103]],
   [[], [], [], [108], [108], [], [], [], [12], [13], [14], [15], [12], [13], [14], [15], [15],
    [14], [18], [19], [19], [18], [], [108], [], [], [], [108], [108], [], [], [], [36], [37], [38],
    [39], [36], [37], [38], [39], [40], [41], [42], [43], [44], [45], [46], [47], [48], [49], [50],
    [51], [51], [50], [54], [55], [55], [54], [], [108], [], [], [], [108], [108], [], [], [], [72],
    [73], [74], [75], [72], [73], [74], [75], [76], [77], [78], [79], [80], [81], [82], [83], [84],
    [85], [86], [87], [88], [89], [90], [91], [92], [93], [94], [95], [96], [97], [98], [99], [99],
    [98], [102], [103], [103], [102], [], [108]],
   [[], [], [108], [], [], [108], [], [], [12], [13], [14], [15], [12], [13], [14], [15], [15],
    [14], [18], [19], [19], [18], [108], [], [], [], [108], [], [], [108], [], [], [36], [37], [38],
    [39], [36], [37], [38], [39], [40], [41], [42], [43], [44], [45], [46], [47], [48], [49], [50],
    [51], [51], [50], [54], [55], [55], [54], [108], [], [], [], [108], [], [], [108], [], [], [72],
    [73], [74], [75], [72], [73], [74], [75], [76], [77], [78], [79], [80], [81], [82], [83], [84],
    [85], [86], [87], [88], [89], [90], [91], [92], [93], [94], [95], [96], [97], [98], [99], [99],
    [98], [102], [103], [103], [102], [108]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [108], [], [108], [108], [], [], [], [108], [108], [7], [], [], [6], [7], [8], [9], [6],
    [7], [8], [9], [], [], [12], [13], [14], [15], [15], [14], [18], [19], [19], [18], [108], [19],
    [], [], [108], [], [108], [108], [], [], [], [108], [108], [31], [], [], [30], [31], [32], [33],
    [30], [31], [32], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [43], [44], [45],
    [46], [47], [48], [49], [50], [51], [51], [50], [54], [55], [55], [54], [108], [55]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [108], [108], [108], [], [], [108], [], [6], [108], [], [], [6], [7], [8], [9], [6],
    [7], [8], [9], [], [], [12], [13], [14], [15], [15], [14], [18], [19], [19], [18], [18], [108],
    [], [], [], [108], [108], [108], [], [], [108], [], [30], [108], [], [], [30], [31], [32], [33],
    [30], [31], [32], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [43], [44], [45],
    [46], [47], [48], [49], [50], [51], [51], [50], [54], [55], [55], [54], [54], [108]]]

/-- The numbers in the table are right. -/
theorem mem_givenTable : ∀ m ∈ [4, 6, 8], ∀ q < 6, m + 4 - 2 * (3 - q / 2) ∈ [4, 6, 8] →
    ∀ l < 6 * (m + 4 - 2 * (3 - q / 2)),
      ∀ k ∈ item [] (item [] givenTable q) (index (m + 4 - 2 * (3 - q / 2)) l),
        l = receivedLetter (m + 4 - 2 * (3 - q / 2)) 0 (letter 0 (3 - q / 2) q) ∨
          ∃ g < 6 * m, k = index m g ∧ (exchangeLetters (m + 4 - 2 * (3 - q / 2))
            (receivedLetter (m + 4 - 2 * (3 - q / 2)) 0 (letter 0 (3 - q / 2) q))
              (turnedLetter m (4 * (3 - q / 2)) g)).any (fun x => x.1 == l) := by
  decide +kernel

/-- The numbers in the table are right. -/
theorem mem_shrinkingTable : ∀ m ∈ [4, 6, 8], ∀ q < 6, m + 4 - 2 * (3 - q / 2) ∈ [4, 6, 8] →
    ∀ l < 6 * (m + 4 - 2 * (3 - q / 2)),
      ∀ k ∈ item [] (item [] shrinkingTable q) (index (m + 4 - 2 * (3 - q / 2)) l),
        AreShrinking m (letter 0 (3 - q / 2) q) l ∨ ∃ g < 6 * m, k = index m g ∧
          (exchangeLetters m (letter 0 (3 - q / 2) q) l).any (fun x => x.1 == g) := by
  decide +kernel

variable {N j : ℕ} {P : Disc → ℕ → Prop} {A : Disc} {s s' : ℕ → ℕ} {T : List (List (List ℕ))}
  {t : ℕ → ℕ}

/-- Each letter whose column has the lane `j` has the property `P` at the disc `A`. -/
def Marks (P : Disc → ℕ → Prop) (A : Disc) (s : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ l < 6 * A.rim.length, (s (index A.rim.length l)).testBit j → P A l

/-- The column with the number `k` after a crossing of the kind `q` is added. -/
def union (N : ℕ) (T : List (List (List ℕ))) (s : ℕ → ℕ) (k q : ℕ) : ℕ :=
  (Directions.sets N 1).total (fun i => bif Nat.beq i 108 then Nat.sub (Nat.shiftLeft 1 N) 1
    else call s i) (item [] (item [] T q) k)

/-- The table `T` tells from which letters the letters with the property `P` come when a crossing is
added, and `t` from which ones they come when the rim is read from the next place. -/
structure Follows (P : Disc → ℕ → Prop) (T : List (List (List ℕ))) (t : ℕ → ℕ) : Prop where
  length_eq : T.length = 6
  rotate {A : Disc} (hA : A.IsGrown 10) (hm : A.rim.length ∈ [4, 6, 8]) :
    ∀ l < 6 * A.rim.length, ∃ g < 6 * A.rim.length,
      t (index A.rim.length l) = index A.rim.length g ∧ (P A g → P (A.rotate 1) l)
  attach {A : Disc} (hA : A.IsGrown 10) (hm : A.rim.length ∈ [4, 6, 8]) :
    ∀ q < 6, A.rim.length + 4 - 2 * (3 - q / 2) ∈ [4, 6, 8] →
      ∀ l < 6 * (A.rim.length + 4 - 2 * (3 - q / 2)),
        ∀ k ∈ item [] (item [] T q) (index (A.rim.length + 4 - 2 * (3 - q / 2)) l),
          P (A.attach (3 - q / 2) (q % 2 == 1)) l ∨ ∃ g < 6 * A.rim.length,
            k = index A.rim.length g ∧ (P A g → P (A.attach (3 - q / 2) (q % 2 == 1)) l)

/-- The numbers of letters. -/
theorem index_lt {m l : ℕ} (hm : m ∈ [4, 6, 8]) (hl : l < 6 * m) : index m l < 108 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold index
  rcases hm with rfl | rfl | rfl <;> simp <;> omega

/-- A lane of a column comes from an old column or from the new crossing. -/
theorem exists_of_testBit_union {k q : ℕ} (h : (union N T s k q).testBit j) :
    ∃ i ∈ item [] (item [] T q) k, i = 108 ∨ (s i).testBit j := by
  have key : ∀ (l : List ℕ) (f : ℕ → ℕ), ((Directions.sets N 1).total f l).testBit j →
      ∃ i ∈ l, (f i).testBit j := by
    intro l f hl
    cases l with
    | nil => simp [Lanes.total, Directions.sets] at hl
    | cons a l =>
      induction l with
      | nil => exact ⟨a, by simp, hl⟩
      | cons c l ih =>
        have h1 : (f c ||| (Directions.sets N 1).total f (a :: l)).testBit j := hl
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact ⟨c, by simp, h1⟩
        · obtain ⟨i, hi, hi'⟩ := ih h1
          exact ⟨i, by
            simp only [List.mem_cons] at hi ⊢
            tauto, hi'⟩
  obtain ⟨i, hi, h1⟩ := key _ _ h
  refine ⟨i, hi, ?_⟩
  by_cases h2 : i = 108
  · exact Or.inl h2
  · rw [Bool.eq_false_iff.2 fun h => h2 (Nat.eq_of_beq_eq_true h), cond_false, Lanes.call_eq] at h1
    exact Or.inr h1

/-- The columns when the rim of the disc is read from the next place. -/
theorem Marks.rotate (h : Marks P A s j) (hT : Follows P T t) (hA : A.IsGrown 10)
    (hm : A.rim.length ∈ [4, 6, 8]) : Marks P (A.rotate 1) (fun k => s (t k)) j := fun l hl h' => by
  rw [show (A.rotate 1).rim.length = A.rim.length from List.length_rotate _ _] at hl h'
  obtain ⟨g, hg, e, hP⟩ := hT.rotate hA hm l hl
  exact hP (h g hg (e ▸ h'))

/-- The columns after a crossing of the kind `q` is added on the first arcs. -/
theorem Marks.attach (h : Marks P A s j) (hT : Follows P T t) (hA : A.IsGrown 10)
    (hm : A.rim.length ∈ [4, 6, 8]) {q : ℕ} (hq : q < 6)
    (hm' : A.rim.length + 4 - 2 * (3 - q / 2) ∈ [4, 6, 8]) :
    Marks P (A.attach (3 - q / 2) (q % 2 == 1)) (union N T s · q) j := fun l hl h' => by
  have hlen : (A.attach (3 - q / 2) (q % 2 == 1)).rim.length =
      A.rim.length + 4 - 2 * (3 - q / 2) := by
    rw [length_rim_attach]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  rw [hlen] at hl h'
  obtain ⟨k, hk, h2⟩ := exists_of_testBit_union h'
  rcases hT.attach hA hm q hq hm' l hl k hk with h3 | ⟨g, hg, rfl, h3⟩
  · exact h3
  · exact h3 (h g hg (h2.resolve_left (index_lt hm hg).ne))

/-- **The columns after a letter is read on each disc.** -/
theorem Marks.step (h : Marks P A s j) (hT : Follows P T t) (hj : j < N) (hA : A.IsGrown 10)
    (hm : A.rim.length ∈ [4, 6, 8]) {i : ℕ} (hi : CanRead A.rim.length i)
    (he : endsAfter A.rim.length i ∈ [4, 6, 8]) {ps qs : List ℕ}
    (hp : Lanes.digit ps j = letterPlace i) (hq : Lanes.digit qs j = letterKind i) :
    Marks P (A.step i) ((Directions.sets N 1).step t (union N T) ps qs s) j := by
  have hlB : (A.rotate (letterPlace i)).rim.length = A.rim.length := List.length_rotate _ _
  have hval : ∀ {a b : ℕ}, (fun k : Fin 1 => a.testBit (k * N + j)) =
      (fun k : Fin 1 => b.testBit (k * N + j)) → a.testBit j = b.testBit j := fun h => by
    simpa using congrFun h 0
  have hends := length_rim_step hi
  have hgrown := hA.step (by simp at hm; omega) (by simp at hm; omega) hi
  rw [step_eq] at hends hgrown ⊢
  refine (Lanes.step_of (L := Directions.sets N 1) (j := j) (K := 108)
    (H := fun A s => A.IsGrown 10 ∧ A.rim.length ∈ [4, 6, 8] ∧ Marks P A s j)
    Directions.selects_sets hj (fun h hs => ⟨h.1, h.2.1, fun l hl h' => h.2.2 l hl
      ((hval (hs _ (index_lt h.2.1 hl))).trans h')⟩) ⟨hA, hm, h⟩ (fun m s h => ?_) hp hq
    fun s s' h hs => ⟨hgrown, hends ▸ he, fun l hl h' => ?_⟩).2.2
  · have h1 : (A.rotate m).rotate 1 = A.rotate (m + 1) :=
      congrArg (fun l => { A with rim := l }) (List.rotate_rotate _ _ _)
    have h2 : ((A.rotate m).rotate 1).rim.length = (A.rotate m).rim.length := List.length_rotate _ _
    exact h1 ▸ ⟨h.1.rotate _, h2 ▸ h.2.1, h.2.2.rotate hT h.1 h.2.1⟩
  · have h1 := (hval (hs _ (index_lt (hends ▸ he) hl))).trans h'
    by_cases hi6 : letterKind i < 6
    · have hlen : endsAfter A.rim.length i =
          (A.rotate (letterPlace i)).rim.length + 4 - 2 * (3 - letterKind i / 2) := by
        rw [hlB]
        unfold endsAfter letterKind at *
        split_ifs at * <;> omega
      rw [show (A.rotate (letterPlace i)).receiveKind (letterKind i) =
        (A.rotate (letterPlace i)).attach (3 - letterKind i / 2) (letterKind i % 2 == 1)
          from if_pos hi6] at hl h1 ⊢
      exact h.2.2.attach hT h.1 h.2.1 hi6 (hlen ▸ he) l hl h1
    · obtain ⟨k, hk, -⟩ := exists_of_testBit_union h1
      rw [Lanes.item_eq (l := T), List.getD_eq_default _ _ (by rw [hT.length_eq]; omega)] at hk
      simp [Lanes.item] at hk

/-- **The columns for all discs** with the numbers in the lanes. -/
theorem marks_readWords (hT : Follows P T t) (hj : j < N) {w : ℕ} {col : ℕ → ℕ} {a : ℕ}
    (hcol : ∀ i < w, (col i).testBit j = a.testBit i) (ha : a < 2 ^ w) (hA : Spells a A)
    (h2 : 256 ≤ a) {n : ℕ} (hn : a < 2 * 256 ^ n) :
    Marks P A ((Directions.sets N 1).readWords w col
      ((Directions.sets N 1).step t (union N T)) (fun _ => 0) n 0) j :=
  Lanes.readWords_of (L := Directions.sets N 1) (H := fun A s => Marks P A s j) (K := 108)
    (M := A.size) Directions.selects_sets hj
    (fun h _ h' hs l hl hl' => h' l hl
      ((by simpa using congrFun (hs _ (index_lt h.isGrown.1 hl)) 0 :
        _ = _).trans hl'))
    (fun h hi he _ h' hp hq => h'.step hT hj h.isGrown.2 h.isGrown.1 hi he hp hq)
    (fun _ _ h => by simp at h) hcol ha hA le_rfl h2 hn

/-- The number of the letter `a`, `b` or `c` further, for discs with four, six or eight arcs on
their rims. -/
def further (a b c k : ℕ) : ℕ :=
  bif k.blt 24 then (k + a) % 24 else
    bif k.blt 60 then 24 + (k - 24 + b) % 36 else 60 + (k - 60 + c) % 48

/-- The letter for a crossing on the first arcs of the rim. -/
theorem attach_eq_act (A : Disc) {q : ℕ} (hq : q < 6) :
    A.attach (3 - q / 2) (q % 2 == 1) = A.act (letter 0 (3 - q / 2) q) := by
  rw [act_letter A (by omega) (by omega), rotate, List.rotate_zero]

/-- **The letters that a disc does not bear.** -/
theorem follows_shrinkingTable :
    Follows (fun A l => (A.act l).Shrinks) shrinkingTable (further 6 6 6) where
  length_eq := rfl
  rotate {A} hA hm l hl := by
    have key : ∀ m ∈ [4, 6, 8], ∀ l < 6 * m, turnedLetter m 4 l < 6 * m ∧
        further 6 6 6 (index m l) = index m (turnedLetter m 4 l) := by decide +kernel
    obtain ⟨h1, h2⟩ := key _ hm l hl
    refine ⟨_, h1, h2, fun h => ?_⟩
    have h3 := turn_act hA.isWellFormed (by simp at hm; omega) (4 * 1) l
    rw [turn_four_mul] at h3
    exact ((shrinks_turn_iff _).2 h).congr (Setoid.symm h3)
  attach {A} hA hm q hq hm' l hl k hk := by
    rw [attach_eq_act A hq]
    rcases mem_shrinkingTable _ hm q hq hm' l hl k hk with h | ⟨g, hg, h, h'⟩
    · exact Or.inl ((isRelation_of_areShrinking h A 10 hA rfl).shrinks le_rfl)
    · refine Or.inr ⟨g, hg, h, fun hP => ?_⟩
      cases hE : exchangeLetters A.rim.length (letter 0 (3 - q / 2) q) l with
      | none => simp [hE] at h'
      | some x =>
        rw [hE, Option.any_some, beq_iff_eq] at h'
        obtain ⟨h1, g', s⟩ := x
        obtain rfl : h1 = g := h'
        have h2 := fits_exchangeLetters hE
        exact ((shrinks_turn_iff s).2 (Shrinks.act hP (hA.isWellFormed.act _)
          (by rw [length_rim_act h2.2.1]; exact h2.2.2.1) g')).congr
            (Setoid.symm (act_act_equiv hA.isWellFormed hE))

/-- **The letters that a disc gives up.** -/
theorem follows_givenTable : Follows Gives givenTable (further 18 30 42) where
  length_eq := rfl
  rotate {A} hA hm l hl := by
    have key : ∀ m ∈ [4, 6, 8], ∀ l < 6 * m, ∃ g < 6 * m,
        further 18 30 42 (index m l) = index m g ∧ turnedLetter m 4 g = l := by decide +kernel
    obtain ⟨g, hg, h1, h2⟩ := key _ hm l hl
    refine ⟨g, hg, h1, fun h => ?_⟩
    have h3 := h.turn (by simp at hm; omega) (4 * 1)
    rwa [turn_four_mul, facing_four_mul, mul_one, h2] at h3
  attach {A} hA hm q hq hm' l hl k hk := by
    have h3 : 3 ≤ A.rim.length := by
      simp at hm
      omega
    have hlen : (A.act (letter 0 (3 - q / 2) q)).rim.length =
        A.rim.length + 4 - 2 * (3 - q / 2) := by
      rw [← attach_eq_act A hq, length_rim_attach]
      omega
    rw [attach_eq_act A hq]
    rcases mem_givenTable _ hm q hq hm' l hl k hk with rfl | ⟨g, hg, h, h'⟩
    · exact Or.inl (hlen ▸ gives_act hA.isWellFormed h3)
    · refine Or.inr ⟨g, hg, h, fun hP => ?_⟩
      have e : 4 * (letter 0 (3 - q / 2) q % 6 / 2 + 1 + letter 0 (3 - q / 2) q / 6) =
          4 * (3 - q / 2) := by
        unfold letter
        omega
      cases hE : exchangeLetters (A.rim.length + 4 - 2 * (3 - q / 2)) (receivedLetter
        (A.rim.length + 4 - 2 * (3 - q / 2)) 0 (letter 0 (3 - q / 2) q))
          (turnedLetter A.rim.length (4 * (3 - q / 2)) g) with
      | none => simp [hE] at h'
      | some x =>
        rw [hE, Option.any_some, beq_iff_eq] at h'
        obtain ⟨h1, g', s⟩ := x
        obtain rfl : h1 = l := h'
        exact hP.act hA.isWellFormed h3 (by rw [hlen, e]; exact hE)

end LetterColumns

end RefinedNotions.JonesUnknot
