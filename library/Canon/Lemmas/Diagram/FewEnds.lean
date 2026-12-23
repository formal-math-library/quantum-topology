/-
Parts of a diagram that have too few ends.
-/
import Canon.Lemmas.Diagram.Between
import Canon.Lemmas.Diagram.HolesAndCurves
import Canon.Lemmas.Diagram.LargestEightEnds
import Mathlib.Data.Nat.Bitwise

/-!
# Parts with too few ends

Some pieces of a sketch, perhaps together with all that lies in one of the holes, may have too few
ends for a part of a diagram that is allowed.  To test this quickly, all known arcs are kept as one
number, in which each of them takes `24` bits.  Then a few operations with numbers tell how many
arcs there are between some pieces.

## Main definitions

* `RefinedNotions.Sketch.arcNumber`: the number of some arcs.
* `RefinedNotions.Sketch.numInside`: how many of the arcs lie between some pieces.
* `RefinedNotions.Sketch.hasFewEnds`: whether some pieces have too few ends.

## Main result

* `RefinedNotions.Sketch.IsDrawn.exists_of_hasFewEnds`: then a part of the diagram has too few ends.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- The number of the known arcs `X` with a new arc between the ends `x` and `y`. -/
def pushArc (X x y : ℕ) : ℕ := Nat.add (Nat.mul X 16777216) (Nat.add 8388608 (joinBits x y))

/-- The number of some arcs.  Each of them takes `24` bits, of which the highest one and those of
its pieces are set. -/
def arcNumber (A : List (ℕ × ℕ)) : ℕ := A.rec 0 fun e _ X => pushArc X e.1 e.2

/-- The sum of the powers of `2 ^ 24` with exponents less than `n`. -/
def ones (n : ℕ) : ℕ := n.rec 0 fun _ o => Nat.succ (Nat.mul o 16777216)

/-- The number of arcs between the pieces with the bits `U`, if `X` is the number of all arcs. -/
def numInside (X U : ℕ) : ℕ :=
  Nat.mod (Nat.div (Nat.land (Nat.sub (Nat.land X (Nat.mul 8388608 (ones 48)))
    (Nat.land X (Nat.mul (Nat.sub 8388607 U) (ones 48)))) (Nat.mul 8388608 (ones 48))) 8388608)
      16777215

theorem land_blocks {a b x y : ℕ} (hx : x < 16777216) (hy : y < 16777216) :
    (a * 16777216 + x) &&& (b * 16777216 + y) = (a &&& b) * 16777216 + (x &&& y) := by
  have h1 := Nat.and_div_two_pow (a := a * 16777216 + x) (b := b * 16777216 + y) (n := 24)
  have h2 := Nat.and_mod_two_pow (a := a * 16777216 + x) (b := b * 16777216 + y) (n := 24)
  rw [show 2 ^ 24 = 16777216 from rfl] at h1 h2
  rw [show (a * 16777216 + x) / 16777216 = a by omega,
    show (b * 16777216 + y) / 16777216 = b by omega] at h1
  rw [show (a * 16777216 + x) % 16777216 = x by omega,
    show (b * 16777216 + y) % 16777216 = y by omega] at h2
  omega

/-- An arc lies between the pieces with the bits `U` if it has no bit outside `U`. -/
theorem land_joinBits {x y U : ℕ} (hx : x / 16 < 23) (hy : y / 16 < 23) (hU : U < 2 ^ 23) :
    joinBits x y &&& (8388607 - U) = 0 ↔
      (U.testBit (x / 16) && U.testBit (y / 16)) = true := by
  have hW : ∀ i < 23, (8388607 - U).testBit i = !U.testBit i := fun i hi => by
    rw [show 8388607 - U = 2 ^ 23 - (U + 1) by omega, Nat.testBit_two_pow_sub_succ hU]
    simp [hi]
  rw [show joinBits x y = 2 ^ (x / 16) ||| 2 ^ (y / 16) from rfl, Bool.and_eq_true]
  constructor
  · intro h
    have h1 := congrArg (fun a => a.testBit (x / 16)) h
    have h2 := congrArg (fun a => a.testBit (y / 16)) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_self, hW _ hx, hW _ hy,
      Nat.zero_testBit, Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_eq_false'] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow,
      Nat.zero_testBit]
    by_cases h3 : x / 16 = i
    · rw [← h3, hW _ hx, h1]
      simp
    · by_cases h4 : y / 16 = i
      · rw [← h4, hW _ hy, h2]
        simp
      · simp [h3, h4]

theorem numInside_eq {A : List (ℕ × ℕ)} {U : ℕ} (hA : A.length ≤ 48)
    (hA' : ∀ e ∈ A, e.1 / 16 < 23 ∧ e.2 / 16 < 23) (hU : U < 2 ^ 23) :
    numInside (arcNumber A) U =
      A.countP fun e => U.testBit (e.1 / 16) && U.testBit (e.2 / 16) := by
  -- the flags of the arcs inside
  have key : ∀ m, A.length ≤ m → ∃ F, F % 16777215 = (A.countP fun e => U.testBit (e.1 / 16) &&
      U.testBit (e.2 / 16)) % 16777215 ∧
      arcNumber A &&& ((8388607 - U) * ones m) ≤ arcNumber A &&& (8388608 * ones m) ∧
        ((arcNumber A &&& (8388608 * ones m)) - (arcNumber A &&& ((8388607 - U) * ones m))) &&&
          (8388608 * ones m) = 8388608 * F := by
    induction A with
    | nil => exact fun m _ => ⟨0, rfl, by simp [arcNumber]⟩
    | cons e A ih =>
      intro m hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by simp at hm; omega)
      obtain ⟨F, hF, h1, h2⟩ := ih (by simp at hA; omega)
        (fun e he => hA' e (List.mem_cons_of_mem _ he)) m (by simpa using hm)
      obtain ⟨he1, he2⟩ := hA' e List.mem_cons_self
      have hb : joinBits e.1 e.2 < 2 ^ 23 := Nat.or_lt_two_pow
        (Nat.pow_lt_pow_right (by norm_num) he1) (Nat.pow_lt_pow_right (by norm_num) he2)
      rw [show ones (m + 1) = ones m * 16777216 + 1 from rfl]
      generalize ones m = o at h1 h2 ⊢
      set b := joinBits e.1 e.2 with hb'
      have hX : arcNumber (e :: A) = arcNumber A * 16777216 + (8388608 + b) := rfl
      have h3 : (8388608 + b) &&& 8388608 = 8388608 := by
        rw [show 8388608 = 2 ^ 23 from rfl, Nat.and_two_pow, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow hb]
        rfl
      have h4 : (8388608 + b) &&& (8388607 - U) = b &&& (8388607 - U) := by
        have h1 := Nat.and_mod_two_pow (a := 8388608 + b) (b := 8388607 - U) (n := 23)
        have h2 : (8388608 + b) &&& (8388607 - U) ≤ 8388607 - U := Nat.and_le_right
        rwa [Nat.mod_eq_of_lt (by omega), show (8388608 + b) % 2 ^ 23 = b by omega,
          Nat.mod_eq_of_lt (by omega)] at h1
      have h5 : b &&& (8388607 - U) ≤ b := Nat.and_le_left
      have h6 : arcNumber (e :: A) &&& (8388608 * (o * 16777216 + 1)) =
          (arcNumber A &&& (8388608 * o)) * 16777216 + 8388608 := by
        rw [hX, show 8388608 * (o * 16777216 + 1) = 8388608 * o * 16777216 + 8388608 by ring,
          land_blocks (by omega) (by omega), h3]
      have h7 : arcNumber (e :: A) &&& ((8388607 - U) * (o * 16777216 + 1)) =
          (arcNumber A &&& ((8388607 - U) * o)) * 16777216 + (b &&& (8388607 - U)) := by
        rw [hX, show (8388607 - U) * (o * 16777216 + 1) =
          (8388607 - U) * o * 16777216 + (8388607 - U) by ring,
          land_blocks (by omega) (by omega), h4]
      refine ⟨F * 16777216 + if b &&& (8388607 - U) = 0 then 1 else 0, ?_, ?_⟩
      · rw [List.countP_cons, if_congr (land_joinBits he1 he2 hU) rfl rfl]
        split_ifs <;> omega
      · rw [h6, h7]
        refine ⟨by omega, ?_⟩
        rw [show (arcNumber A &&& (8388608 * o)) * 16777216 + 8388608 -
          ((arcNumber A &&& ((8388607 - U) * o)) * 16777216 + (b &&& (8388607 - U))) =
          ((arcNumber A &&& (8388608 * o)) - (arcNumber A &&& ((8388607 - U) * o))) * 16777216 +
            (8388608 - (b &&& (8388607 - U))) by omega,
          show 8388608 * (o * 16777216 + 1) = 8388608 * o * 16777216 + 8388608 by ring,
          land_blocks (by omega) (by omega), h2, show 8388608 = 2 ^ 23 from rfl, Nat.and_two_pow]
        split_ifs with h8
        · rw [h8, Nat.sub_zero, Nat.testBit_two_pow_self]
          simp [mul_add, mul_assoc]
        · rw [Nat.testBit_lt_two_pow (by omega)]
          simp [mul_assoc]
  obtain ⟨F, hF, -, h2⟩ := key 48 hA
  have h3 := List.countP_le_length (p := fun e : ℕ × ℕ => U.testBit (e.1 / 16) &&
    U.testBit (e.2 / 16)) (l := A)
  have h4 : numInside (arcNumber A) U = 8388608 * F / 8388608 % 16777215 := by
    rw [← h2, numInside]
    generalize ones 48 = o
    rfl
  rw [h4, Nat.mul_div_cancel_left _ (by norm_num), hF, Nat.mod_eq_of_lt (by omega)]

/-- The number with the arcs from each of the pieces `1`, …, `n` to itself. -/
def singleNumber (n : ℕ) : ℕ :=
  n.rec 0 fun v X => pushArc X (Nat.mul 16 (Nat.succ v)) (Nat.mul 16 (Nat.succ v))

/-- The number of bits of `U`, without the lowest one. -/
def numSingles (U : ℕ) : ℕ := numInside (singleNumber 22) U

/-- The number of ends of some pieces and all that lies in the hole with the ends `l`, if the pieces
have `m` ends and the bits `U`. -/
def endsWith (U m : ℕ) (l : List ℕ) : ℕ :=
  l.rec m fun q _ r =>
    Nat.sub (Nat.succ r) (Nat.land (Nat.shiftRight (Nat.mul 2 U) (Nat.div q 16)) 2)

/-- Whether some pieces have too few ends, perhaps together with all that lies in a hole.  The first
piece has `e` ends and `w` crossings, and the other ones are single crossings.  The number `r` says
which pieces and which hole are meant.  If there are at most `m` ends and at least `c`, but at most
`c + i` crossings, then `R u m c i` tells whether this is not allowed, where `u` is `1` or `0`, with
the first piece or without it. -/
def hasFewEnds (R : ℕ → ℕ → ℕ → ℕ → Bool) (N e w k X : ℕ) (H : List (List ℕ)) (r : ℕ) : Bool :=
  FastDecide.withValue (Nat.mod r (Nat.pow 2 k)) fun U => FastDecide.withValue (numSingles U)
    fun b => (fun u m c => (Nat.div r 8388608).rec (R u m c 0) fun g _ =>
        R u (endsWith U m (FastDecide.get [] H g)) c (Nat.sub (Nat.succ N) (Nat.add w k)))
      (Nat.mod U 2)
      (Nat.sub (Nat.add (Nat.mul 4 b) (Nat.mul e (Nat.mod U 2))) (Nat.mul 2 (numInside X U)))
      (Nat.add b (Nat.mul w (Nat.mod U 2)))

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {U e w j k T : ℕ}

theorem singleNumber_eq (n : ℕ) : singleNumber n =
    arcNumber ((List.range n).reverse.map fun v => (16 * (v + 1), 16 * (v + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    change pushArc (singleNumber n) _ _ = pushArc (arcNumber _) _ _
    rw [ih]
    rfl

theorem total_of_le {f : Piece → ℕ} {l l' : List Piece} (hU : U < 2 ^ l.length) :
    Piece.total f (l ++ l') U = Piece.total f l U := by
  induction l generalizing U with
  | nil =>
    obtain rfl : U = 0 := by simpa using hU
    induction l' with
    | nil => rfl
    | cons p l' ih => simpa [Piece.total] using ih
  | cons p l ih =>
    rw [List.cons_append, Piece.total, Piece.total, ih]
    rw [List.length_cons, pow_succ] at hU
    omega

theorem total_replicate (f : Piece → ℕ) (p : Piece) (n U : ℕ) :
    Piece.total f (List.replicate n p) U =
      f p * (List.range n).countP fun v => U.testBit v := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Piece.total, ih, List.range_succ_eq_map, List.countP_cons,
      List.countP_map]
    simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.testBit_succ, Nat.testBit_zero,
      decide_eq_true_eq]
    split_ifs <;> ring

/-- The number of single crossings among some pieces. -/
theorem total_eq (f : Piece → ℕ) (p q : Piece) (hj : j ≤ 22) (hU : U < 2 ^ (j + 1)) :
    Piece.total f (p :: List.replicate j q) U = f q * numSingles U + f p * (U % 2) := by
  have h1 := total_of_le (f := f) (l := p :: List.replicate j q)
    (l' := List.replicate (22 - j) q) (U := U) (by simpa using hU)
  have hU' : U < 2 ^ 23 := hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [List.cons_append, List.replicate_append_replicate, Nat.add_sub_cancel' hj] at h1
  rw [← h1, Piece.total, total_replicate, numSingles, singleNumber_eq,
    numInside_eq (by simp) (by simp; omega) hU', List.countP_map, List.countP_reverse]
  have h2 : (List.range 22).countP (fun v => (U / 2).testBit v) = (List.range 22).countP
      ((fun e : ℕ × ℕ => U.testBit (e.1 / 16) && U.testBit (e.2 / 16)) ∘
        fun v => (16 * (v + 1), 16 * (v + 1))) := by
    refine List.countP_congr fun v _ => ?_
    simp [Nat.testBit_succ]
  rw [h2]
  rcases Nat.mod_two_eq_zero_or_one U with h | h <;> simp [h]; ring

theorem le_endsWith (U m : ℕ) (l : List ℕ) :
    m + l.length ≤ endsWith U m l + 2 * l.countP fun q => U.testBit (q / 16) := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    have h : endsWith U m (q :: l) =
        endsWith U m l + 1 - ((2 ^ 1 * U) >>> (q / 16) &&& 2 ^ 1) := rfl
    have h1 : ((2 ^ 1 * U) >>> (q / 16)).testBit 1 = U.testBit (q / 16) := by
      rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_mul]
      simp
    rw [h, Nat.and_two_pow, h1, List.countP_cons, List.length_cons]
    cases U.testBit (q / 16) <;> simp <;> omega

/-- **A part that has too few ends.** -/
theorem IsDrawn.exists_of_hasFewEnds (h : s.IsDrawn D V φ) (hD : D.numPieces ≤ 1)
    (hs : s.pieces = ⟨e, w, false⟩ :: List.replicate j ⟨4, 1, true⟩) (he : e ≤ 8)
    (hN : D.numCrossings ≤ 22) {R : ℕ → ℕ → ℕ → ℕ → Bool} {r : ℕ}
    (hr : hasFewEnds R D.numCrossings e w s.pieces.length (arcNumber s.arcs) s.holes r = true) :
    ∃ (Y : Set D.Crossing) (u m c i : ℕ), R u m c i = true ∧ D.numOut Y ≤ m ∧ c ≤ Y.ncard ∧
      Y.ncard ≤ c + i ∧ (u = 0 ∧ Disjoint (V 0) Y ∨ u = 1 ∧ V 0 ⊆ Y) := by
  have hk : s.pieces.length = j + 1 := by rw [hs]; simp
  -- all pieces together
  have hall : ∀ v < s.pieces.length, (2 ^ (j + 1) - 1).testBit v = true := fun v hv => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, ← hk]
    exact hv
  have hlt : ∀ a ∈ s.arcs, a.1 / 16 < s.pieces.length ∧ a.2 / 16 < s.pieces.length := fun a ha =>
    ⟨h.div_lt (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha))),
      h.div_lt (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha)))⟩
  have h1 := h.ncard_unionOf (2 ^ (j + 1) - 1)
  have h2 := h.numOut_le (2 ^ (j + 1) - 1)
  have h3 : s.inner (2 ^ (j + 1) - 1) = s.arcs.length := List.countP_eq_length.2 fun a ha => by
    rw [hall _ (hlt a ha).1, hall _ (hlt a ha).2]
    rfl
  rw [total_eq_sum hall, hs] at h1 h2
  simp only [List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, smul_eq_mul,
    mul_one] at h1 h2
  rw [← hs] at h1 h2
  have h4 := PD.ncard_add_ncard_compl (unionOf s.pieces.length V (2 ^ (j + 1) - 1))
  -- the chosen pieces
  rw [hasFewEnds, FastDecide.withValue_eq, FastDecide.withValue_eq] at hr
  obtain ⟨U, hU⟩ : ∃ U, U = Nat.mod r (Nat.pow 2 s.pieces.length) := ⟨_, rfl⟩
  rw [← hU] at hr
  have hU' : U < 2 ^ (j + 1) := by
    rw [hU, hk]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hin : numInside (arcNumber s.arcs) U = s.inner U := numInside_eq (by omega)
    (fun a ha => by have := hlt a ha; omega)
      (hU'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h5 := h.ncard_unionOf U
  have h6 := total_eq Piece.ends ⟨e, w, false⟩ ⟨4, 1, true⟩ (by omega) hU'
  rw [hs, total_eq _ _ _ (by omega) hU', ← hs] at h5
  rw [← hs] at h6
  rw [hin] at hr
  dsimp only at h5 h6
  have hbox : ∀ C : Set D.Crossing, Disjoint {c | ∃ v < s.pieces.length, c ∈ V v} C →
      U % 2 = 0 ∧ Disjoint (V 0) (unionOf s.pieces.length V U ∪ C) ∨
        U % 2 = 1 ∧ V 0 ⊆ unionOf s.pieces.length V U ∪ C := fun C hC => by
    rcases Nat.mod_two_eq_zero_or_one U with h0 | h0
    · refine Or.inl ⟨h0, Set.disjoint_left.2 fun c hc hc' => ?_⟩
      rcases hc' with ⟨v, hv, hv', hc'⟩ | hc'
      · rw [← h.eq_of_mem 0 (by omega) v hv c hc hc', Nat.testBit_zero, h0] at hv'
        exact absurd hv' (by simp)
      · exact Set.disjoint_left.1 hC ⟨0, by omega, hc⟩ hc'
    · exact Or.inr ⟨h0, fun c hc => Or.inl ⟨0, by omega, by simp [Nat.testBit_zero, h0], hc⟩⟩
  cases h0 : Nat.div r 8388608 with
  | zero =>
    rw [h0] at hr
    have h7 := h.numOut_le U
    have h8 := hbox ∅ (Set.disjoint_empty _)
    rw [Set.union_empty] at h8
    exact ⟨_, _, 4 * numSingles U + e * (U % 2) - 2 * s.inner U, numSingles U + w * (U % 2), 0, hr,
      by omega, by omega, by omega, h8⟩
  | succ g =>
    rw [h0] at hr
    obtain ⟨l, hl⟩ : ∃ l, l = FastDecide.get [] s.holes g := ⟨_, rfl⟩
    obtain ⟨C, hC, hC'⟩ : ∃ C : Set D.Crossing, Disjoint {c | ∃ v < s.pieces.length, c ∈ V v} C ∧
        D.numOut (unionOf s.pieces.length V U ∪ C) + 2 * (s.inner U + l.countP fun q =>
          U.testBit (q / 16)) ≤ Piece.total Piece.ends s.pieces U + l.length := by
      rw [FastDecide.get_eq] at hl
      by_cases hg : g < s.holes.length
      · obtain ⟨C, hC, hC'⟩ := h.exists_hole hD (l := l) (by
          rw [hl, ← List.getElem_eq_getD (h := hg)]
          exact List.getElem_mem hg)
        exact ⟨C, hC, hC' U⟩
      · rw [hl, List.getD_eq_default _ _ (not_lt.1 hg)]
        exact ⟨∅, Set.disjoint_empty _, by simpa using h.numOut_le U⟩
    have hsub : ∀ U, unionOf s.pieces.length V U ⊆ {c | ∃ v < s.pieces.length, c ∈ V v} :=
      fun U c ⟨v, hv, _, hc⟩ => ⟨v, hv, hc⟩
    have h7 := Set.ncard_union_eq (hC.mono_left (hsub U)) (Set.toFinite _) (Set.toFinite _)
    have h8 := Set.ncard_le_ncard (hC.mono_left (hsub (2 ^ (j + 1) - 1))).symm.subset_compl_right
      (Set.toFinite _)
    have h9 := le_endsWith U (4 * numSingles U + e * (U % 2) - 2 * s.inner U) l
    refine ⟨_, _, endsWith U (4 * numSingles U + e * (U % 2) - 2 * s.inner U) l,
      numSingles U + w * (U % 2), D.numCrossings + 1 - (w + s.pieces.length), ?_, by omega,
      by omega, by omega, hbox C hC⟩
    rw [hl]
    exact hr

end Sketch

end RefinedNotions
