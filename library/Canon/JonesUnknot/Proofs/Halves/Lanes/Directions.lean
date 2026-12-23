/-
The negative crossings of many discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Directed
import Canon.JonesUnknot.Proofs.Halves.Lanes.Words

/-!
# Negative crossings of many discs at once

How many crossings of a disc are negative depends on the directions of its strands.  For each of the
patterns of directions that can occur on a rim with four, six or eight places, a set of numbers is
calculated for many discs at once, one in each lane, which contains the numbers of negative
crossings.

* `RefinedNotions.JonesUnknot.Directions.Covers`: a lane contains these sets for a disc.
* `RefinedNotions.JonesUnknot.Directions.Covers.step`: the sets for all discs after a crossing is added
  to each of them.
-/

namespace RefinedNotions.JonesUnknot

open Disc
open Lanes (item call)

namespace Directions

/-- All lists of `n` directions. -/
def directions : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (directions n).flatMap fun l => [false :: l, true :: l]

/-- The patterns of directions on a rim with `m` places, up to reversal: half of the strands arrive,
and one arrives at the first place. -/
def patterns (m : ℕ) : List (List Bool) :=
  ((directions (m - 1)).map (false :: ·)).filter fun l => 2 * l.count true == m

/-- The patterns on a rim with four, six or eight places. -/
def allPatterns : List (List Bool) := patterns 4 ++ patterns 6 ++ patterns 8

/-- The number of a pattern or its reverse. -/
def index (l : List Bool) : ℕ := allPatterns.idxOf (l.map (l.headD false ^^ ·))

/-- The numbers of the patterns after their places are turned by one. -/
def turnTable : List ℕ :=
  [2, 1, 0, 6, 9, 11, 12, 10, 8, 7, 5, 4, 3, 17, 21, 24, 26, 27, 31, 34, 36, 37, 40, 42, 43, 45,
    46, 47, 44, 41, 39, 38, 35, 33, 32, 30, 29, 28, 25, 23, 22, 20, 19, 18, 16, 15, 14, 13]

/-- The old patterns for each new pattern, for a new crossing that meets the disc in three, two or
one arcs, and for a clasp: the number `2 * i + s` stands for the pattern with the number `i`, and
`s = 1` if the directions at the first two darts of the first crossing are different. -/
def patternTable : List (List (List ℕ)) :=
  [[[13, 14], [19, 8], [23, 6], [35, 76], [43, 64], [49, 58], [53, 56], [63, 44], [69, 38],
    [73, 36], [81, 30], [85, 28], [91, 26]],
   [[3], [1], [4], [21], [17], [15], [12], [11], [9], [18], [7], [22], [24], [89], [83], [79], [77],
    [34], [71], [67], [65], [42], [61], [59], [48], [57], [52], [54], [51], [47], [45], [62], [41],
    [39], [68], [37], [72], [74], [33], [31], [80], [29], [84], [86], [27], [90], [92], [94]],
   [[], [], [], [4], [2], [], [1], [0], [], [3], [], [5], [], [24], [22], [20], [], [7], [18], [16],
    [], [9], [14], [], [11], [], [13], [], [12], [10], [], [15], [8], [], [17], [], [19], [], [6],
    [], [21], [], [23], [], [], [25]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [26, 89], [28, 83], [30, 79], [32, 77], [36, 71], [38, 67], [40, 65], [44, 61],
    [46, 59], [50, 57], [56, 51], [58, 47], [60, 45], [64, 41], [66, 39], [70, 37], [76, 33],
    [78, 31], [82, 29], [88, 27]]]

/-- A pattern and its reverse have the same number. -/
theorem index_map (l : List Bool) (e : Bool) : index (l.map (e ^^ ·)) = index l := by
  cases l with
  | nil => rfl
  | cons b l => cases e <;> cases b <;> simp [index, Function.comp_def]

/-- The numbers in the table are right. -/
theorem index_rotate : ∀ P ∈ allPatterns,
    item 0 turnTable (index (P.rotate 1)) = index P ∧ index (P.rotate 1) < turnTable.length := by
  decide +kernel

/-- The numbers in the table are right. -/
theorem mem_patternTable : ∀ P ∈ allPatterns, ∀ t < 3, 4 ≤ P.length + 4 - 2 * (3 - t) →
    P.length + 4 - 2 * (3 - t) ≤ 8 → ∀ u₀ u₁,
      P.take (3 - t) = ([u₀, u₁, !u₀, !u₁].take (3 - t)).reverse.map (!·) →
        index ([u₀, u₁, !u₀, !u₁].drop (3 - t) ++ P.drop (3 - t)) < turnTable.length ∧
          2 * index P + (u₀ ^^ u₁).toNat ∈ item [] (item [] patternTable t)
            (index ([u₀, u₁, !u₀, !u₁].drop (3 - t) ++ P.drop (3 - t))) := by
  decide +kernel

/-- The numbers in the table for clasps are right. -/
theorem mem_claspTable : ∀ P ∈ allPatterns, P.length = 8 → P.getD 1 false = !P.getD 0 false → ∀ a,
    index (a :: (P.drop 2 ++ [!a])) < turnTable.length ∧
      2 * index P + (P.getD 0 false ^^ a).toNat ∈
        item [] (item [] patternTable 3) (index (a :: (P.drop 2 ++ [!a]))) := by
  decide +kernel

/-- The lanes of sets of numbers below `n`: the block `k` tells whether `k` belongs to a set.  The
sum is the union, and the product with `x` adds one to all numbers. -/
def sets (N n : ℕ) : Lanes ℕ where
  width := N
  zero := 0
  add := Nat.lor
  neg := id
  times a := Nat.shiftLeft a N
  select := Lanes.selectBits N n

variable {N n : ℕ}

/-- The sets for the pattern with the number `k` after a letter of the kind `q`. -/
def attachUnion (N : ℕ) (s : ℕ → ℕ) (k q : ℕ) : ℕ :=
  (sets N 0).total (fun t => ((t + q) % 2).rec (call s (t / 2)) fun _ _ =>
    Nat.shiftLeft (call s (t / 2)) (bif q.blt 6 then N else 2 * N))
      (item [] (item [] patternTable (q / 2)) k)

/-- The lane `j` of the state `s` contains, for each pattern of directions on the rim, the numbers
of negative crossings of the disc `A`. -/
def Covers (N : ℕ) (A : Disc) (s : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ u, A.IsDirected u → index (A.rim.map u) < turnTable.length ∧
    (s (index (A.rim.map u))).testBit (A.negative u * N + j)

/-- The numbers below `n` are selected by masks. -/
theorem selects_sets : (sets N n).Selects fun a j (k : Fin n) => a.testBit (k * N + j) := by
  intro m a b j hj
  have hj : j < N := hj
  funext k
  change (Lanes.selectBits N n m a b).testBit _ = _
  rw [Lanes.testBit_selectBits hj k.2]
  split_ifs <;> rfl

variable {A : Disc} {s s' : ℕ → ℕ} {j : ℕ}

/-- There are not more negative crossings than crossings. -/
theorem negative_le (hA : A.IsWellFormed) (u : ℕ → Bool) : A.negative u ≤ A.size := by
  rw [← hA.length_over, ← List.length_zipIdx (l := A.over) (i := 0)]
  exact List.countP_le_length

/-- The patterns with numbers. -/
theorem mem_allPatterns {l : List Bool} (h : index l < turnTable.length) :
    l.map (l.headD false ^^ ·) ∈ allPatterns :=
  List.idxOf_lt_length_iff.1 (h.trans_eq (by decide +kernel))

/-- Only the elements in the lane matter. -/
theorem Covers.congr (h : Covers N A s j) (hA : A.IsWellFormed) (hn : A.size < n)
    (hs : ∀ k < turnTable.length, (fun i : Fin n => (s k).testBit (i * N + j)) =
      fun i : Fin n => (s' k).testBit (i * N + j)) : Covers N A s' j := fun u hu => by
  obtain ⟨h1, h2⟩ := h u hu
  exact ⟨h1, (congrFun (hs _ h1) ⟨_, (negative_le hA u).trans_lt hn⟩).symm.trans h2⟩

/-- The rim of the disc in a lane is read from the next place. -/
theorem Covers.rotate (h : Covers N A s j) :
    Covers N (A.rotate 1) (fun k => s (item 0 turnTable k)) j := fun u hu => by
  obtain ⟨h1, h2⟩ := h u (isDirected_rotate_iff.1 hu)
  obtain ⟨h3, h4⟩ := index_rotate _ (mem_allPatterns h1)
  rw [← List.map_rotate, index_map, ← List.map_rotate] at h3 h4
  rw [index_map] at h3
  refine ⟨h4, ?_⟩
  beta_reduce
  rw [show (A.rotate 1).rim = A.rim.rotate 1 from rfl, h3]
  exact h2

/-- The number `m` of an old set and the negative crossings of a new letter of the kind `q` give a
number of the new set. -/
theorem testBit_attachUnion {k q r i m : ℕ} {b : Bool} (h : (s i).testBit (m * N + j))
    (hr : q / 2 = r) (ht : 2 * i + b.toNat ∈ item [] (item [] patternTable r) k) :
    (attachUnion N s k q).testBit
      ((m + if (!b) == (q % 2 == 1) then if q < 6 then 1 else 2 else 0) * N + j) := by
  have key : ∀ (l : List ℕ) (f : ℕ → ℕ) {t i : ℕ}, t ∈ l → (f t).testBit i →
      ((sets N 0).total f l).testBit i := by
    intro l f t i ht hi
    cases l with
    | nil => simp at ht
    | cons a l =>
      induction l with
      | nil => exact List.mem_singleton.1 ht ▸ hi
      | cons c l ih =>
        refine (Nat.testBit_or (f c) ((sets N 0).total f (a :: l)) i).trans ?_
        by_cases h : t = c
        · rw [← h, hi, Bool.true_or]
        · rw [ih (by simpa [h] using ht), Bool.or_true]
  refine key _ _ (hr ▸ ht) ?_
  have h1 : (2 * i + b.toNat) / 2 = i := by
    have := b.toNat_lt
    omega
  have h2 : (2 * i + b.toNat + q) % 2 = if (!b) == (q % 2 == 1) then 1 else 0 := by
    rw [add_assoc, Nat.mul_add_mod]
    obtain h | h := Nat.mod_two_eq_zero_or_one q <;> cases b <;> simp [Nat.add_mod, h]
  rw [h1, Lanes.call_eq, h2]
  by_cases h3 : ((!b) == (q % 2 == 1)) = true
  · rw [if_pos h3, if_pos h3]
    change (s i <<< _).testBit _
    by_cases h4 : q < 6
    · rw [if_pos h4, Nat.blt_eq.mpr h4, cond_true, Nat.testBit_shiftLeft, add_mul, one_mul,
        show m * N + N + j - N = m * N + j by omega, h, Bool.and_true]
      exact decide_eq_true (by omega)
    · rw [if_neg h4, Bool.eq_false_iff.2 fun h => h4 (Nat.blt_eq.mp h), cond_false,
        Nat.testBit_shiftLeft, add_mul, show m * N + 2 * N + j - 2 * N = m * N + j by omega, h,
        Bool.and_true]
      exact decide_eq_true (by omega)
  · rwa [if_neg h3, if_neg h3]

/-- A crossing of the kind `q` is added to the disc in a lane. -/
theorem Covers.attach (h : Covers N A s j) (hA : A.IsWellFormed) {q : ℕ} (hq : q < 6)
    (hr : 3 - q / 2 ≤ A.rim.length) (h4 : 4 ≤ A.rim.length + 4 - 2 * (3 - q / 2))
    (h8 : A.rim.length + 4 - 2 * (3 - q / 2) ≤ 8) :
    Covers N (A.attach (3 - q / 2) (q % 2 == 1)) (attachUnion N s · q) j := fun u hu => by
  obtain ⟨h1, h2⟩ := h u hu.of_attach
  obtain ⟨e, he⟩ : ∃ e, (A.rim.map u).headD false = e := ⟨_, rfl⟩
  have hP := he ▸ mem_allPatterns h1
  have hu2 := hu.opp A.size (Nat.lt_succ_self _) 0 two_pos
  have hu3 := hu.opp A.size (Nat.lt_succ_self _) 1 one_lt_two
  have ht := hu.rim_attach hr
  rw [add_zero] at hu2
  have hneg := negative_attach (b := q % 2 == 1) (r := 3 - q / 2) (u := u) hA
  obtain ⟨u₀, h0⟩ : ∃ b, u (4 * A.size) = b := ⟨_, rfl⟩
  obtain ⟨u₁, h1'⟩ : ∃ b, u (4 * A.size + 1) = b := ⟨_, rfl⟩
  have hrange : (List.range' (4 * A.size) 4).map u = [u₀, u₁, !u₀, !u₁] := by
    simp [List.range', h0, h1', hu2, hu3, add_assoc]
  have hrim : (A.attach (3 - q / 2) (q % 2 == 1)).rim.map u =
      [u₀, u₁, !u₀, !u₁].drop (3 - q / 2) ++ (A.rim.map u).drop (3 - q / 2) := by
    rw [← hrange, ← List.map_drop, ← List.map_drop, ← List.map_append, List.drop_range']
    simp [Disc.attach]
  have htake : (A.rim.map u).take (3 - q / 2) =
      ([u₀, u₁, !u₀, !u₁].take (3 - q / 2)).reverse.map (!·) := by
    rw [← List.map_take, ht, ← hrange, ← List.map_take, List.take_range'_of_length_ge (by omega),
      ← List.map_reverse, List.map_map]
    rfl
  have hlen : ((A.rim.map u).map (e ^^ ·)).length = A.rim.length := by simp
  have hnot : ([u₀, u₁, !u₀, !u₁].map (e ^^ ·)) = [e ^^ u₀, e ^^ u₁, !(e ^^ u₀), !(e ^^ u₁)] := by
    cases e <;> simp
  obtain ⟨h5, h6⟩ := mem_patternTable _ hP (q / 2) (by omega) (by rw [hlen]; omega)
    (by rw [hlen]; omega) (e ^^ u₀) (e ^^ u₁) (by
      rw [← List.map_take, htake, ← hnot, ← List.map_take, ← List.map_reverse, List.map_map,
        List.map_map]
      congr 1
      funext b
      simp)
  rw [← hnot, ← List.map_drop, ← List.map_drop, ← List.map_append, ← hrim, index_map] at h5 h6
  rw [index_map] at h6
  have h8 := testBit_attachUnion h2 rfl h6
  have h9 : (!((e ^^ u₀) ^^ (e ^^ u₁))) = (u₀ == u₁) := by cases e <;> cases u₀ <;> cases u₁ <;> rfl
  rw [if_pos hq, h9, ← h0, ← h1', ← hneg] at h8
  exact ⟨h5, h8⟩

/-- A clasp is added to the disc in a lane. -/
theorem Covers.clasp (h : Covers N A s j) (hA : A.IsWellFormed) (h8 : A.rim.length = 8) {q : ℕ}
    (hq : q / 2 = 3) : Covers N (((A.attach 1 (q % 2 == 1)).rotate 1).attach 3 (!(q % 2 == 1)))
      (attachUnion N s · q) j := fun u hu => by
  obtain ⟨b, hb⟩ : ∃ b, (q % 2 == 1) = b := ⟨_, rfl⟩
  rw [hb] at hu ⊢
  have hu1 := isDirected_rotate_iff.1 hu.of_attach
  obtain ⟨h1, h2⟩ := h u hu1.of_attach
  obtain ⟨e, he⟩ : ∃ e, (A.rim.map u).headD false = e := ⟨_, rfl⟩
  have hP := he ▸ mem_allPatterns h1
  obtain ⟨x₀, x₁, l, hl⟩ : ∃ x₀ x₁ l, A.rim = x₀ :: x₁ :: l := by
    match hl : A.rim with
    | [] | [_] => simp [hl] at h8
    | x₀ :: x₁ :: l => exact ⟨x₀, x₁, l, rfl⟩
  have hA1 := (hA.attach (r := 1) (by omega) b).rotate 1
  obtain ⟨m, hm⟩ : ∃ m, A.size = m := ⟨_, rfl⟩
  -- the directions at the darts of the two crossings
  have e2 := hu.opp m (by show m < A.size + 2; omega) 0 (by decide)
  have e3 := hu.opp m (by show m < A.size + 2; omega) 1 (by decide)
  have e4 := hu.opp (m + 1) (by show m + 1 < A.size + 2; omega) 0 (by decide)
  have e5 := hu.opp (m + 1) (by show m + 1 < A.size + 2; omega) 1 (by decide)
  have e6 := hu1.rim_attach (by rw [h8]; norm_num)
  have e7 := hu.rim_attach (by
    rw [show (((A.attach 1 b).rotate 1).rim.length = _) from List.length_rotate _ _]
    simp [Disc.attach, h8])
  simp only [Disc.rotate, Disc.attach, hl, List.range', List.rotate_cons_succ, List.rotate_zero,
    List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_zero, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, hm, List.reverse_cons, List.reverse_nil,
    List.cons.injEq, and_true] at e6 e7
  obtain ⟨e7, e8, e9⟩ := e7
  rw [add_zero] at e2 e4
  rw [show 4 * (m + 1) + 1 + 1 = 4 * (m + 1) + 2 by ring, e4, Bool.not_not] at e7
  have e10 : u x₁ = u (4 * m) := by rw [e9, ← e7, e2, Bool.not_not]
  have e11 : u (4 * (m + 1) + 1) = u (4 * m + 1) := by
    rw [← Bool.not_inj_iff, ← e8, ← e3]
  have hrim : (((A.attach 1 b).rotate 1).attach 3 (!b)).rim.map u =
      (!u (4 * m + 1)) :: ((A.rim.map u).drop 2 ++ [!!u (4 * m + 1)]) := by
    simp only [Disc.rotate, Disc.attach, hl, List.range', List.rotate_cons_succ, List.rotate_zero,
      List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, hm, List.map_append]
    rw [show 4 * (m + 1) + 3 = 4 * (m + 1) + 1 + 2 from rfl, e5, e11, Bool.not_not]
  have hneg : (((A.attach 1 b).rotate 1).attach 3 (!b)).negative u = A.negative u +
      if (u (4 * m) == u (4 * m + 1)) == b then 2 else 0 := by
    rw [negative_attach hA1, show ((A.attach 1 b).rotate 1).negative u = (A.attach 1 b).negative u
      from rfl, negative_attach hA, show ((A.attach 1 b).rotate 1).size = m + 1 from hm ▸ rfl, hm,
      e11, ← e10, e9]
    cases b <;> cases u (4 * (m + 1)) <;> cases u (4 * m + 1) <;> simp
  have h3 : ((A.rim.map u).map (e ^^ ·)).getD 0 false = (e ^^ !u (4 * m)) := by simp [hl, e6]
  obtain ⟨h5, h6⟩ := mem_claspTable _ hP (by simp [h8]) (by rw [h3]; simp [hl, e10])
    (e ^^ !u (4 * m + 1))
  have h4 : (e ^^ !u (4 * m + 1)) :: (((A.rim.map u).map (e ^^ ·)).drop 2 ++
      [!(e ^^ !u (4 * m + 1))]) =
        ((((A.attach 1 b).rotate 1).attach 3 (!b)).rim.map u).map (e ^^ ·) := by
    rw [hrim, List.map_cons, List.map_append, List.map_drop]
    simp
  rw [h4, index_map] at h5 h6
  rw [index_map, h3] at h6
  have h7 := testBit_attachUnion h2 hq h6
  have h9 : (!((e ^^ !u (4 * m)) ^^ (e ^^ !u (4 * m + 1)))) = (u (4 * m) == u (4 * m + 1)) := by
    cases e <;> cases u (4 * m) <;> cases u (4 * m + 1) <;> rfl
  rw [h9, hb, if_neg (show ¬ q < 6 by omega), ← hneg] at h7
  exact ⟨h5, h7⟩

/-- **The sets for all discs after a letter is read on each of them.** -/
theorem Covers.step (h : Covers N A s j) (hj : j < N) (hA : A.IsWellFormed) (hn : A.size + 2 < n)
    {i : ℕ} (hi : CanRead A.rim.length i) (he : endsAfter A.rim.length i ∈ [4, 6, 8])
    {ps qs : List ℕ} (hp : Lanes.digit ps j = letterPlace i)
    (hq : Lanes.digit qs j = letterKind i) :
    Covers N (A.step i) ((sets N n).step (item 0 turnTable) (attachUnion N) ps qs s) j := by
  have hl : (A.rotate (letterPlace i)).rim.length = A.rim.length := List.length_rotate _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rw [step_eq]
  refine (Lanes.step_of (L := sets N n) (j := j)
    (H := fun A s => A.IsWellFormed ∧ A.size < n ∧ Covers N A s j) selects_sets hj
    (fun h hs => ⟨h.1, h.2.1, h.2.2.congr h.1 h.2.1 hs⟩) ⟨hA, by omega, h⟩
    (fun m s h => ⟨hA.rotate _, h.2.1, ?_⟩) hp hq fun s s' h hs => ?_).2.2
  · have := h.2.2.rotate
    rwa [show (A.rotate m).rotate 1 = A.rotate (m + 1) from
      congrArg (fun l => { A with rim := l }) (List.rotate_rotate _ _ _)] at this
  · have hA' := hA.rotate (letterPlace i)
    unfold letterKind endsAfter at *
    unfold Disc.receiveKind
    rcases hi with ⟨hi, h3⟩ | ⟨hi, -, h8⟩
    · rw [if_pos hi] at he hs ⊢
      rw [if_pos (by omega)]
      have hn' : A.size + 1 < n := by omega
      have h1 := hA'.attach (r := 3 - (2 * (2 - i % 6 / 2) + i % 2) / 2) (by omega)
        ((2 * (2 - i % 6 / 2) + i % 2) % 2 == 1)
      exact ⟨h1, hn',
        (h.2.2.attach hA' (by omega) (by omega) (by omega) (by omega)).congr h1 hn' hs⟩
    · rw [if_neg (not_lt.2 hi)] at hs ⊢
      rw [if_neg (by omega)]
      have h1 := ((hA'.attach (r := 1) (by norm_num) ((6 + i % 2) % 2 == 1)).rotate 1).attach
        (r := 3) (by norm_num) (!((6 + i % 2) % 2 == 1))
      exact ⟨h1, hn, (h.2.2.clasp hA' (hl.trans h8) (by omega)).congr h1 hn hs⟩

/-- The sets for a single crossing: `a` has the bits of all lanes. -/
theorem covers_single {a : ℕ} (h : a.testBit j) : Covers N (single true)
    (item 0 [a, 0, a <<< N]) j := by
  intro u hu
  have h2 := hu.opp 0 one_pos 0 two_pos
  have h3 := hu.opp 0 one_pos 1 one_lt_two
  obtain ⟨u₀, h0⟩ : ∃ b, u 0 = b := ⟨_, rfl⟩
  obtain ⟨u₁, h1⟩ : ∃ b, u 1 = b := ⟨_, rfl⟩
  simp only [mul_zero, zero_add, h0, h1] at h2 h3
  have hrim : (single true).rim.map u = [u₀, u₁, !u₀, !u₁] := by
    simp [single, h0, h1, h2, h3]
  have key : ∀ u₀ u₁, index [u₀, u₁, !u₀, !u₁] = if u₀ = u₁ then 2 else 0 := by decide +kernel
  rw [hrim, key, negative_single, h0, h1]
  by_cases he : u₀ = u₁
  · simp [he, h, turnTable, Lanes.item_eq]
  · simp [he, h, turnTable, Lanes.item_eq]

/-- **The sets for all discs** with the numbers in the lanes. -/
theorem covers_readWords (hj : j < N) {w : ℕ} {col : ℕ → ℕ} {a b : ℕ} (hb : b.testBit j)
    (hcol : ∀ i < w, (col i).testBit j = a.testBit i) (ha : a < 2 ^ w) (hA : Spells a A)
    (h2 : 256 ≤ a) {k : ℕ} (hk : a < 2 * 256 ^ k) (hn : A.size + 1 < n) :
    Covers N A ((sets N n).readWords w col
      ((sets N n).step (item 0 turnTable) (attachUnion N)) (item 0 [b, 0, b <<< N]) k 0) j := by
  refine Lanes.readWords_of (L := sets N n) (H := fun A s => Covers N A s j) (M := A.size)
    selects_sets hj (fun h hs h' => h'.congr h.isGrown.2.isWellFormed (by omega))
    (fun {c A s i ps qs} h hi he hs h' hp hq => ?_) (covers_single hb) hcol ha hA le_rfl h2 hk
  refine h'.step hj h.isGrown.2.isWellFormed ?_ hi he hp hq
  rw [size_step] at hs
  split_ifs at hs <;> omega

end Directions

end RefinedNotions.JonesUnknot
