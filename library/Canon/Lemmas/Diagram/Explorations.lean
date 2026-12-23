/-
Showing that a part of a diagram has large parts itself.
-/
import Canon.Lemmas.Diagram.Between

/-!
# Explorations

Let a part `S` of a diagram be known, and suppose that not every part outside `S` is allowed: for
its number of ends it must not be too large, say.  To find a contradiction one explores the rest of
the diagram arc by arc.  An open end leads to a new crossing or to another open end round the same
hole, or one asks how many crossings lie in a hole in all.  Each way ends when some pieces, or what
is left of the rest without them, make up a part that is not allowed.  A number describes what is
asked next, and which pieces these are.

## Main definitions

* `RefinedNotions.Sketch.explore`: the exploration described by a number.

## Main results

* `RefinedNotions.Sketch.IsDrawn.false_of_explore`: if an exploration comes to its ends, then there is
  no such diagram.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- All numbers of crossings less than `w` that may lie in a hole, the largest one first. -/
def fillAll (g : ℕ → ℕ → ℕ) (w p : ℕ) : ℕ :=
  w.rec (motive := fun _ => ℕ → ℕ) (fun p => p) (fun w f p => f (g w p)) p

/-- The bits of the arcs that join the ends `l` to the piece `k`, followed by `M`. -/
def joinAll (k : ℕ) (M l : List ℕ) : List ℕ := l.rec M fun x _ r => joinBits x (Nat.mul 16 k) :: r

/-- The pieces with the bits `U`, or what is left of the `N` crossings outside the first piece
without them, make up a part that is not allowed.  The other pieces have the sizes `Z`, the ends of
all pieces are counted by `E`, and `M` are the known arcs. -/
def isExcluded (out : ℕ → ℕ → Bool) (N : ℕ) (E Z M : List ℕ) (U : ℕ) : Bool :=
  FastDecide.withValue U fun U => FastDecide.withValue (openEnds U M (endSum E U))
    (out (bif Nat.beq (Nat.mod U 2) 1 then Nat.sub N (endSum Z (Nat.div U 2)) else
      endSum Z (Nat.div U 2)))

/-- An exploration of the `N` crossings outside the first piece.  The `k` pieces have as many ends
as `E` says, and the other pieces have the sizes `Z`; the known arcs join the pieces with the bits
`M`, and the holes are `H`.  The instructions are the number `p`; what is left of them is given
back, or `0` if they do not fit. -/
def explore (out : ℕ → ℕ → Bool) (N n : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List (List ℕ) → ℕ → ℕ :=
  n.rec (fun _ _ _ _ _ _ => 0) fun _ f k E Z M H p =>
    bif Nat.beq (Nat.mod p 4) 0 then
      bif isExcluded out N E Z M (Nat.mod (Nat.div p 4) 65536) then Nat.div p 262144 else 0
    else bif Nat.beq (Nat.mod p 4) 1 then
      follow 0 (fun x y => f k E Z (joinBits x y :: M))
        (fun x => f (Nat.succ k) (FastDecide.append E [4]) (FastDecide.append Z [1])
          (joinBits x (Nat.mul 16 k) :: M))
        k (Nat.mod (Nat.div p 4) 16) (Nat.mod (Nat.div p 64) 32) H (Nat.div p 2048)
    else (FastDecide.length (FastDecide.get [] H (Nat.mod (Nat.div p 4) 16))).rec 0 fun e _ =>
      bif Nat.ble e 15 then
        fillAll (fun w r => bif out w (Nat.succ e) then r else
          f (Nat.succ k) (FastDecide.append E [Nat.succ e]) (FastDecide.append Z [w])
            (joinAll k M (FastDecide.get [] H (Nat.mod (Nat.div p 4) 16)))
            (FastDecide.erase H (Nat.mod (Nat.div p 4) 16)) r)
          (Nat.sub (Nat.succ N) (FastDecide.sum Z)) (Nat.div p 64)
      else 0

variable {out : ℕ → ℕ → Bool} {N n k p : ℕ} {E Z M : List ℕ} {H : List (List ℕ)}

theorem fillAll_zero {g : ℕ → ℕ → ℕ} (hg : ∀ w, g w 0 = 0) (W : ℕ) : fillAll g W 0 = 0 := by
  induction W with
  | zero => rfl
  | succ W ih =>
    change fillAll g W (g W 0) = 0
    rw [hg, ih]

/-- If the instructions fit for all numbers, then they fit for each of them. -/
theorem exists_of_fillAll {g : ℕ → ℕ → ℕ} (hg : ∀ w, g w 0 = 0) {W w : ℕ} (hw : w < W)
    (h : fillAll g W p ≠ 0) : ∃ p', g w p' ≠ 0 := by
  induction W generalizing p with
  | zero => omega
  | succ W ih =>
    change fillAll g W (g W p) ≠ 0 at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | rfl
    · exact ih hw h
    · exact ⟨p, fun h1 => h (by rw [h1, fillAll_zero hg])⟩

theorem joinAll_eq (A : List (ℕ × ℕ)) {l : List ℕ} (hl : l.length ≤ 16) :
    joinAll k (A.map fun e => joinBits e.1 e.2) l =
      (l.zip (List.range' (16 * k) l.length) ++ A).map fun e => joinBits e.1 e.2 := by
  suffices h : ∀ j, j + l.length ≤ 16 → joinAll k (A.map fun e => joinBits e.1 e.2) l =
      (l.zip (List.range' (16 * k + j) l.length) ++ A).map fun e => joinBits e.1 e.2 from
    h 0 (by omega)
  clear hl
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro j hj
    rw [List.length_cons] at hj
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.cons_append, List.map_cons,
      add_assoc, ← ih (j + 1) (by omega)]
    exact congrArg (fun v => Nat.lor (2 ^ (x / 16)) (2 ^ v) :: joinAll k _ l)
      (show 16 * k / 16 = (16 * k + j) / 16 by omega)

theorem explore_zero : explore out N n k E Z M H 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change (bif isExcluded out N E Z M 0 then 0 else 0) = 0
    exact Bool.cond_self _ _

theorem endSum_map (f : Piece → ℕ) (l : List Piece) (U : ℕ) :
    endSum (l.map f) U = Piece.total f l U := by
  induction l generalizing U with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, endSum_cons, Piece.total, ih]

theorem total_append_two_pow (f : Piece → ℕ) (l : List Piece) (q : Piece) :
    Piece.total f (l ++ [q]) (2 ^ l.length) = f q := by
  induction l with
  | nil => simp [Piece.total]
  | cons a l ih =>
    rw [List.cons_append, Piece.total, List.length_cons, pow_succ, Nat.mul_div_cancel _ two_pos, ih,
      if_neg (by omega), zero_add]

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {S : Set D.Crossing}
  {U : ℕ}

theorem unionOf_two_pow (k : ℕ) (V : ℕ → Set D.Crossing) : unionOf (k + 1) V (2 ^ k) = V k := by
  ext c
  constructor
  · rintro ⟨v, -, hv, hc⟩
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hv
    rwa [hv]
  · exact fun hc => ⟨k, Nat.lt_succ_self k, by simp, hc⟩

/-- No part that is not allowed occurs. -/
theorem IsDrawn.isExcluded_eq_false (h : s.IsDrawn D V φ) (h0 : V 0 = S) (hN : Sᶜ.ncard = N)
    (hout : ∀ X : Set D.Crossing, Disjoint X S → ∀ e, D.numOut X ≤ e → out X.ncard e = false)
    (hZ : s.pieces.map Piece.size = S.ncard :: Z) :
    isExcluded out N (s.pieces.map Piece.ends) Z (s.arcs.map fun e => joinBits e.1 e.2) U =
      false := by
  set X := unionOf s.pieces.length V U with hX
  have hk : 0 < s.pieces.length := by
    rw [← List.length_map (f := Piece.size), hZ]
    simp
  have he : D.numOut X ≤ openEnds U (s.arcs.map fun a => joinBits a.1 a.2)
      (endSum (s.pieces.map Piece.ends) U) := by
    rw [openEnds_eq, endSum_map]
    have h1 : D.numOut X + 2 * s.inner U ≤ _ := h.numOut_le U
    omega
  have hc := h.ncard_unionOf U
  rw [← hX, ← endSum_map, hZ, endSum_cons] at hc
  rw [isExcluded, FastDecide.withValue_eq, FastDecide.withValue_eq]
  rcases Nat.mod_two_eq_zero_or_one U with hU | hU
  · rw [hU, if_neg zero_ne_one, zero_add] at hc
    rw [show Nat.mod U 2 = 0 from hU]
    change out (endSum Z (U / 2)) _ = false
    rw [← hc]
    refine hout X (Set.disjoint_left.2 ?_) _ he
    rintro c ⟨v, hv, hvU, hcv⟩ hcS
    obtain rfl := h.eq_of_mem v hv 0 hk c hcv (h0 ▸ hcS)
    rw [Nat.testBit_zero, decide_eq_true_eq] at hvU
    omega
  · rw [hU, if_pos rfl] at hc
    rw [show Nat.mod U 2 = 1 from hU]
    change out (N - endSum Z (U / 2)) _ = false
    have h1 : S ⊆ X := fun c hc => ⟨0, hk, by rwa [Nat.testBit_zero, decide_eq_true_eq], h0 ▸ hc⟩
    have h2 := hout Xᶜ (Set.disjoint_compl_left_iff_subset.2 h1) _
      ((PD.numOut_compl X).trans_le he)
    have h3 := Set.ncard_add_ncard_compl X
    have h4 := Set.ncard_add_ncard_compl S
    rwa [show Xᶜ.ncard = N - endSum Z (U / 2) by omega] at h2

/-- **If an exploration comes to its ends, then there is no such diagram.** -/
theorem IsDrawn.false_of_explore (hD : D.numPieces ≤ 1) (hN : Sᶜ.ncard = N)
    (hout : ∀ X : Set D.Crossing, Disjoint X S → ∀ e, D.numOut X ≤ e → out X.ncard e = false)
    (h : s.IsDrawn D V φ) (h0 : V 0 = S) (hZ : s.pieces.map Piece.size = S.ncard :: Z)
    (hw : explore out N n s.pieces.length (s.pieces.map Piece.ends) Z
      (s.arcs.map fun e => joinBits e.1 e.2) s.holes p ≠ 0) : False := by
  have hk : 0 < s.pieces.length := by
    rw [← List.length_map (f := Piece.size), hZ]
    simp
  induction n generalizing s V φ Z p with
  | zero => exact hw rfl
  | succ n ih =>
    change (bif Nat.beq (Nat.mod p 4) 0 then bif isExcluded _ _ _ _ _ _ then _ else 0 else
      bif Nat.beq (Nat.mod p 4) 1 then follow _ _ _ _ _ _ _ _ else
        (FastDecide.length _).rec 0 fun e _ => _) ≠ 0 at hw
    cases h1 : Nat.beq (Nat.mod p 4) 0 with
    | true =>
      rw [h1, cond_true, h.isExcluded_eq_false h0 hN hout hZ] at hw
      exact hw rfl
    | false =>
      rw [h1, cond_false] at hw
      cases h2 : Nat.beq (Nat.mod p 4) 1 with
      | true =>
        rw [h2, cond_true] at hw
        rcases h.of_follow (fun _ _ _ => explore_zero) hw with
          ⟨x, y, A, B, H, p', h3, h4⟩ | ⟨x, t, H, V', φ', h3, h4, -, h5⟩
        · exact ih h3 h0 hZ h4 hk
        · refine ih (Z := Z ++ [1]) (p := Nat.div p 2048) h3 ((h4 0 hk).trans h0) ?_ ?_
            (by simp [Sketch.grow])
          · change (s.pieces ++ _).map Piece.size = _
            rw [List.map_append, hZ]
            rfl
          · change explore out N n (s.pieces ++ _).length ((s.pieces ++ _).map _) _ _ _ _ ≠ 0
            rw [FastDecide.append_eq, FastDecide.append_eq] at h5
            rwa [List.map_append, List.length_append]
      | false =>
        rw [h2, cond_false] at hw
        rw [FastDecide.length_eq, FastDecide.get_eq, FastDecide.erase_eq] at hw
        set i := Nat.mod (Nat.div p 4) 16
        set l := s.holes.getD i [] with hl
        cases he : l.length with
        | zero =>
          rw [he] at hw
          exact hw rfl
        | succ e =>
          rw [he] at hw
          change (bif Nat.ble e 15 then fillAll _ _ _ else 0) ≠ 0 at hw
          cases h3 : Nat.ble e 15 with
          | false =>
            rw [h3, cond_false] at hw
            exact hw rfl
          | true =>
            rw [h3, cond_true] at hw
            have he16 : l.length ≤ 16 := he ▸ Nat.succ_le_succ (Nat.ble_eq.mp h3)
            have hi : i < s.holes.length := by
              by_contra hi
              rw [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)] at he
              simp at he
            have h' := h.choose (List.getElem_cons_eraseIdx_perm hi).symm (l' := l) (by
              rw [hl, ← List.getElem_eq_getD (h := hi)])
            obtain ⟨w, V', φ', h4, h5, -⟩ := h'.fill rfl he16 hD fun h6 => by simp [h6] at he
            set q : Piece := ⟨l.length, w, false⟩
            have hZ' : (s.pieces ++ [q]).map Piece.size = S.ncard :: (Z ++ [w]) := by
              rw [List.map_append, hZ]
              rfl
            have hlen : (s.pieces ++ [q]).length = s.pieces.length + 1 := by simp
            have hVk : (V' s.pieces.length).ncard = w := h4.ncard_eq _ q (by simp [Sketch.fill, q])
            have hw1 : w < N + 1 - Z.sum := by
              have h6 := h4.ncard_unionOf (2 ^ (s.pieces ++ [q]).length - 1)
              change _ = Piece.total _ (s.pieces ++ [q]) _ at h6
              rw [total_eq_sum fun v hv => by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hv],
                hZ', List.sum_cons, List.sum_append, List.sum_singleton] at h6
              have h7 := Set.ncard_le_ncard (Set.subset_univ
                (unionOf (s.pieces ++ [q]).length V' (2 ^ (s.pieces ++ [q]).length - 1)))
              have h8 := Set.ncard_add_ncard_compl S
              rw [Set.ncard_univ] at h7
              change (unionOf (s.pieces ++ [q]).length V' _).ncard = _ at h6
              omega
            have hw2 : out w (e + 1) = false := by
              rw [← hVk, ← he]
              refine hout _ (Set.disjoint_left.2 fun c hc hcS => ?_) _ ?_
              · have h6 := h4.eq_of_mem s.pieces.length (by simp [Sketch.fill]) 0
                  (by simp [Sketch.fill]) c hc (by rwa [h5 0 hk, h0])
                omega
              · have h6 := h4.numOut_le (2 ^ s.pieces.length)
                change D.numOut (unionOf (s.pieces ++ [q]).length V' _) + _ ≤
                  Piece.total _ (s.pieces ++ [q]) _ at h6
                rw [total_append_two_pow, hlen, unionOf_two_pow] at h6
                exact (Nat.le_add_right _ _).trans h6
            rw [FastDecide.sum_eq] at hw
            obtain ⟨p', hp'⟩ := exists_of_fillAll (fun w => by
              cases out w (Nat.succ e)
              exacts [explore_zero, rfl]) hw1 hw
            rw [hw2, cond_false, FastDecide.append_eq, FastDecide.append_eq, joinAll_eq _ he16,
              show Nat.succ e = l.length from he.symm] at hp'
            refine ih (Z := Z ++ [w]) (p := p') h4 ((h5 0 hk).trans h0) hZ' ?_ (by
              simp [Sketch.fill])
            change explore out N n (s.pieces ++ [q]).length ((s.pieces ++ [q]).map Piece.ends) _
              (List.map _ (_ ++ s.arcs)) _ _ ≠ 0
            rwa [List.map_append, List.length_append]

end Sketch

end RefinedNotions
