/-
Values of lists of items with the sign of the order of their markers.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Wrap
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Terms
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare
import Canon.Lemmas.ChainFactorization.Cellular.CircleSign
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Mathlib.Tactic.ReduceModChar

/-!
# Values normalised by the parity of the markers

For a function `F` of lists of items with the symmetries of chains of cells, `normalValue F g` is
`F g` with the sign of the parity of the markers of `g`.  It does not see the first slot of a
stable disc and changes sign when two slots change names.  The terms of splitting an item, with
the new disc and node put at the end, and those of inserting an annulus along a circle have in
these values signs that do not depend on the term.

* `ChainFactorization.normalValue`: the normalised values.
* `ChainFactorization.signedSum_splitList_eq`: the splittings of a list.
* `ChainFactorization.glueExponent_eq`: the exponent of inserting an annulus.
-/

universe u v w

namespace ChainFactorization

open CellItem CellList

variable {L : Type u} {W CI OI OO : Type} (K : Type v) [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M]

/-- The sign of a parity. -/
abbrev paritySign (p : ZMod 2) : K := sign K (p.val : ℤ)

variable (d : ℤ)

/-- The value of `F`, with the sign of the order of the markers. -/
def normalValue (F : List (CellItem L W CI OI OO) → M) (g : List (CellItem L W CI OI OO)) : M :=
  paritySign K (markerParity (itemLetters d g)) • F g

/-- The items of a split item in place, the new disc and its node at the end. -/
def splitAtEnd (pre post : List (CellItem L W CI OI OO)) :
    List (CellItem L W CI OI OO) → List (CellItem L W CI OI OO)
  | [] => pre ++ post
  | x :: new => pre ++ x :: post ++ new

open Classical in
/-- The normalised values of the ways to split the item that stands between `pre` and `post`. -/
noncomputable def splitValue (F : List (CellItem L W CI OI OO) → M)
    (pre : List (CellItem L W CI OI OO)) :
    CellItem L W CI OI OO → List (CellItem L W CI OI OO) → M
  | .disc w, post => cutSum (fun P B R => if CutCond (2 ≤ ·) P B R then
      normalValue K d F (splitAtEnd pre post (cutItems disc 0 1 P B R)) else 0) w
  | .annulus c w, post =>
    cutSum (fun P B R => if CutCond (fun _ => True) P B R then
      normalValue K d F (splitAtEnd pre post (cutItems (annulus c) 0 1 P B R)) else 0) w +
    cutSum (fun P B R => if WrapCond P B R then
      normalValue K d F (splitAtEnd pre post (wrapItems c 0 1 P B R)) else 0) w
  | _, _ => 0

/-- The sum of `f` over the items of a list with the items in front and behind. -/
def itemSum (f : List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
    List (CellItem L W CI OI OO) → M) :
    List (CellItem L W CI OI OO) → List (CellItem L W CI OI OO) → M
  | _, [] => 0
  | pre, x :: post => f pre x post + itemSum f (pre ++ [x]) post

/-- The parity relating the exponent of inserting an annulus at the mark `s` to the markers. -/
def glueParity (s : ℕ) (pre g : List (CellItem L W CI OI OO)) : ZMod 2 :=
  ((itemSlots g).length : ℕ) + countBelow s (itemSlots g) + linesDegree (itemLetters d pre)

variable {K d} {F : List (CellItem L W CI OI OO) → M}

/-- The markers of a second list below those of a first, pair by pair. -/
def crossCount (s t : List ℕ) : ZMod 2 := (s.map fun m => countBelow m t).sum

/-- Pairs from a concatenation on the left. -/
theorem crossCount_append_left (s s' t : List ℕ) :
    crossCount (s ++ s') t = crossCount s t + crossCount s' t := by
  simp [crossCount]

/-- Pairs into a concatenation on the right. -/
theorem crossCount_append_right (s t t' : List ℕ) :
    crossCount s (t ++ t') = crossCount s t + crossCount s t' := by
  induction s with
  | nil => simp [crossCount]
  | cons m s ih =>
    simp only [crossCount, List.map_cons, List.sum_cons, countBelow_append] at ih ⊢
    linear_combination ih

/-- The order of the second list does not matter. -/
theorem crossCount_perm_right (s : List ℕ) {t t' : List ℕ} (h : t.Perm t') :
    crossCount s t = crossCount s t' := by
  simp [crossCount, countBelow_perm h]

/-- One marker in front of others that are all above it. -/
theorem crossCount_singleton_left_of_le {m : ℕ} {t : List ℕ} (h : ∀ x ∈ t, m ≤ x) :
    crossCount [m] t = 0 := by
  have : t.countP (fun x => decide (x < m)) = 0 :=
    List.countP_eq_zero.2 fun x hx => by simpa using h x hx
  simp [crossCount, countBelow, this]

/-- One marker behind others that are all above it. -/
theorem crossCount_singleton_right_of_lt {m : ℕ} {s : List ℕ} (h : ∀ x ∈ s, m < x) :
    crossCount s [m] = (s.length : ZMod 2) := by
  induction s with
  | nil => simp [crossCount]
  | cons a s ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [crossCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, show countBelow a [m] = 1 by simp [countBelow, h a List.mem_cons_self]]
    push_cast
    ring

/-- One marker behind a list counts the markers above it. -/
theorem crossCount_singleton_right (t : List ℕ) (a : ℕ) : crossCount t [a] = countAbove a t := by
  induction t with
  | nil => simp [crossCount, countAbove]
  | cons c t ih =>
    simp only [crossCount, List.map_cons, List.sum_cons, countAbove, List.countP_cons] at ih ⊢
    by_cases hac : a < c <;> simp [countBelow, hac] at ih ⊢ <;> linear_combination ih

/-- Of two disjoint lists every pair of markers is counted once. -/
theorem crossCount_add_swap {s t : List ℕ} (h : ∀ x ∈ s, x ∉ t) :
    crossCount s t + crossCount t s = (s.length : ZMod 2) * t.length := by
  induction s with
  | nil =>
    induction t with
    | nil => simp [crossCount]
    | cons b t iht => simp [crossCount, countBelow] at iht ⊢
  | cons a s ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := crossCount_singleton_right t a
    rw [show a :: s = [a] ++ s from rfl, crossCount_append_left, crossCount_append_right,
      ha, show crossCount [a] t = countBelow a t by simp [crossCount], List.length_append]
    have hb := countBelow_add_countAbove (h a List.mem_cons_self)
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linear_combination ih + hb

/-- The parity of two lists of letters one after the other. -/
theorem markerParity_append (X Y : List (ℕ ⊕ ℤ)) :
    markerParity (X ++ Y) = markerParity X + markerParity Y +
      crossCount (markersOf X) (markersOf Y) +
      linesDegree X * ((markersOf Y).length : ℕ) := by
  induction X with
  | nil => simp [markerParity, crossCount, linesDegree, markersOf]
  | cons a X ih =>
    cases a with
    | inl m =>
      rw [List.cons_append, markerParity, markerParity, ih, markersOf_append, List.countP_append,
        show markersOf (Sum.inl m :: X) = m :: markersOf X from rfl, linesDegree]
      simp only [crossCount, List.map_cons, List.sum_cons, countBelow, Nat.cast_add]
      ring
    | inr k =>
      rw [List.cons_append, markerParity, markerParity, ih, markersOf_append,
        show markersOf (Sum.inr k :: X) = markersOf X from rfl, linesDegree, List.length_append]
      push_cast
      ring

private theorem two_zero : (2 : ZMod 2) = 0 := rfl

/-- **Two blocks of letters change places** with the product of their degrees and the product of
their lines. -/
theorem markerParity_swap_blocks (A P Q B : List (ℕ ⊕ ℤ))
    (h : ∀ x ∈ markersOf P, x ∉ markersOf Q) :
    markerParity (A ++ (P ++ (Q ++ B))) = markerParity (A ++ (Q ++ (P ++ B))) +
      (((markersOf P).length + linesDegree P) * ((markersOf Q).length + linesDegree Q) +
        linesDegree P * linesDegree Q) := by
  have e := crossCount_add_swap h
  simp only [markerParity_append, markersOf_append, crossCount_append_right, List.length_append,
    Nat.cast_add]
  linear_combination (norm := (ring_nf; simp [two_zero])) e

/-- Signs of parities multiply. -/
theorem paritySign_add (p q : ZMod 2) :
    paritySign K (p + q) = paritySign K p * paritySign K q := by
  rw [paritySign, paritySign, paritySign, ← sign_add]
  exact sign_congr (by push_cast; simp)

/-- The sign of an exponent is that of its parity. -/
theorem sign_eq_paritySign (a : ℤ) : sign K a = paritySign K (a : ZMod 2) :=
  sign_congr (by push_cast; simp)

/-- A sign of a parity squares to one. -/
theorem paritySign_mul_self (p : ZMod 2) : paritySign K p * paritySign K p = 1 := by
  rw [← paritySign_add, CharTwo.add_self_eq_zero]
  simp [paritySign, sign]

/-- A function is its normalised value with the sign of the markers. -/
theorem paritySign_smul_normalValue (g : List (CellItem L W CI OI OO)) :
    paritySign K (markerParity (itemLetters d g)) • normalValue K d F g = F g := by
  rw [normalValue, smul_smul, paritySign_mul_self, one_smul]

/-- The letters of two lists of items. -/
theorem itemLetters_append (A B : List (CellItem L W CI OI OO)) :
    itemLetters d (A ++ B) = itemLetters d A ++ itemLetters d B :=
  List.flatMap_append

/-- The letters of an item and a list. -/
theorem itemLetters_cons (x : CellItem L W CI OI OO) (B : List (CellItem L W CI OI OO)) :
    itemLetters d (x :: B) = x.letters d ++ itemLetters d B :=
  List.flatMap_cons

/-- The line of an item. -/
theorem linesDegree_letters (x : CellItem L W CI OI OO) :
    linesDegree (x.letters d) = ((x.degree d - x.word.length : ℤ) : ZMod 2) := by
  simp [CellItem.letters, linesDegree, linesDegree_map_inl_fst]

/-- If no slot occurs twice, two neighbouring items share none. -/
theorem disjoint_of_nodup_itemSlots {A B : List (CellItem L W CI OI OO)}
    {x y : CellItem L W CI OI OO} (hn : (itemSlots (A ++ x :: y :: B)).Nodup) :
    ∀ a ∈ markersOf (x.letters d), a ∉ markersOf (y.letters d) := by
  simp only [itemSlots, List.flatMap_append, List.flatMap_cons, List.map_append] at hn
  intro a ha hb
  rw [markersOf_letters] at ha hb
  exact (List.nodup_append.1 (List.nodup_append.1 hn).2.1).2.2 a ha a
    (List.mem_append_left _ hb) rfl

/-- A scalar passes through a sum over cuts. -/
theorem smul_cutSum {E : Type*} (c : K) (G : List E → List E → List E → M) (w : List E) :
    c • cutSum G w = cutSum (fun P B R => c • G P B R) w := by
  simp only [cutSum, smul_wordSum]

/-- A line that counts nothing does not change the parity. -/
theorem markerParity_filter (g : List (CellItem L W CI OI OO))
    (p : CellItem L W CI OI OO → Bool) (hp : ∀ x, p x = false → x.word = [] ∧ x.degree d = 0) :
    markerParity (itemLetters d (g.filter p)) = markerParity (itemLetters d g) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    have hm : markersOf (itemLetters d (g.filter p)) = markersOf (itemLetters d g) := by
      clear ih
      induction g with
      | nil => rfl
      | cons y g ihg =>
        by_cases hy : p y = true
        · rw [List.filter_cons_of_pos hy, itemLetters_cons, itemLetters_cons, markersOf_append,
            markersOf_append, ihg]
        · rw [List.filter_cons_of_neg hy, itemLetters_cons, markersOf_append, markersOf_letters,
            (hp y (by simpa using hy)).1, ihg]
          rfl
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, itemLetters_cons, itemLetters_cons]
      simp only [markerParity_append, hm, ih]
    · obtain ⟨hw, hd⟩ := hp x (by simpa using hx)
      rw [List.filter_cons_of_neg hx, itemLetters_cons, ih]
      simp [CellItem.letters, hw, hd, markerParity]

/-- Exchanging two neighbours. -/
theorem normalValue_exchange (hF : IsLocalInvariant (K := K) d F)
    (A B : List (CellItem L W CI OI OO)) (x y : CellItem L W CI OI OO)
    (hn : (itemSlots (A ++ x :: y :: B)).Nodup) :
    normalValue K d F (A ++ x :: y :: B) =
      sign K ((x.degree d - x.word.length) * (y.degree d - y.word.length)) •
        normalValue K d F (A ++ y :: x :: B) := by
  have e := markerParity_swap_blocks (itemLetters d A) (x.letters d) (y.letters d)
    (itemLetters d B) (disjoint_of_nodup_itemSlots hn)
  simp only [markersOf_letters, List.length_map, linesDegree_letters] at e
  simp only [normalValue, hF.exchange A x y B, smul_smul]
  refine congrArg (· • _) ?_
  rw [itemLetters_append, itemLetters_cons, itemLetters_cons, e, itemLetters_append,
    itemLetters_cons, itemLetters_cons, sign_eq_paritySign, sign_eq_paritySign,
    ← paritySign_add, ← paritySign_add]
  refine congrArg (paritySign K) ?_
  push_cast
  linear_combination (norm := (ring_nf; simp [two_zero]))

/-- Moving an item past a list of items. -/
theorem normalValue_moveRight (hF : IsLocalInvariant (K := K) d F)
    (A B C : List (CellItem L W CI OI OO)) (x : CellItem L W CI OI OO)
    (hn : (itemSlots (A ++ x :: (B ++ C))).Nodup) :
    normalValue K d F (A ++ x :: (B ++ C)) =
      paritySign K (((x.degree d - x.word.length : ℤ) : ZMod 2) *
          linesDegree (itemLetters d B)) • normalValue K d F (A ++ (B ++ x :: C)) := by
  induction B generalizing A with
  | nil => simp [itemLetters, linesDegree, paritySign, sign]
  | cons y B ih =>
    rw [List.cons_append] at hn ⊢
    rw [normalValue_exchange hF A (B ++ C) x y hn]
    have hn' : (itemSlots ((A ++ [y]) ++ x :: (B ++ C))).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hn
      refine (List.Perm.flatMap_right _ ?_).map _
      simpa using (List.Perm.swap y x (B ++ C)).append_left A
    have e := ih (A ++ [y]) hn'
    simp only [List.append_assoc, List.singleton_append] at e
    rw [e, smul_smul, sign_eq_paritySign, ← paritySign_add, List.cons_append, itemLetters_cons,
      linesDegree_append, linesDegree_letters]
    push_cast
    ring_nf

/-- A stable disc turns without sign. -/
theorem normalValue_rotate (hF : IsLocalInvariant (K := K) d F)
    (A B : List (CellItem L W CI OI OO)) (u v : List (ℕ × Option L))
    (hn : (itemSlots (A ++ .disc (u ++ v) :: B)).Nodup) (h3 : 3 ≤ (u ++ v).length) :
    normalValue K d F (A ++ .disc (u ++ v) :: B) =
      normalValue K d F (A ++ .disc (v ++ u) :: B) := by
  induction u generalizing v with
  | nil => simp
  | cons h u ih =>
    have e : normalValue K d F (A ++ .disc (h :: (u ++ v)) :: B) =
        normalValue K d F (A ++ .disc (u ++ v ++ [h]) :: B) := by
      have hh : h.1 ∉ (u ++ v).map Prod.fst := by
        simp only [itemSlots, List.flatMap_append, List.flatMap_cons, List.map_append] at hn
        have := (List.nodup_append.1 (List.nodup_append.1 hn).2.1).1
        simpa [CellItem.word, List.map_append] using this.notMem
      have hm : markersOf ((u ++ v).map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) =
          (u ++ v).map Prod.fst := by
        rw [← markersOf_map_inl ((u ++ v).map Prod.fst), List.map_map]
        rfl
      have e := markerParity_move_one (itemLetters d A) ((u ++ v).map fun z => Sum.inl z.1)
        (Sum.inr ((CellItem.disc (h :: (u ++ v)) : CellItem L W CI OI OO).degree d -
          ((h :: (u ++ v)).length : ℕ)) :: itemLetters d B) (m := h.1) (by rw [hm]; exact hh)
      have hdeg : (CellItem.disc (u ++ v ++ [h]) : CellItem L W CI OI OO).degree d =
          (CellItem.disc (h :: (u ++ v)) : CellItem L W CI OI OO).degree d := by
        simp [CellItem.degree, cellDim, detCount]
        omega
      simp only [List.cons_append, List.length_cons] at h3
      simp only [normalValue, hF.rotate A h (u ++ v) B, smul_smul]
      refine congrArg (· • _) ?_
      rw [itemLetters_append, itemLetters_cons, itemLetters_append, itemLetters_cons,
        CellItem.letters, CellItem.letters, hdeg, sign_eq_paritySign, ← paritySign_add]
      refine congrArg (paritySign K) ?_
      rw [hm] at e
      simp only [CellItem.word, List.map_append, List.map_cons, List.map_nil, List.cons_append,
        List.append_assoc, List.nil_append, List.length_append, List.length_cons,
        List.length_nil, List.length_map, linesDegree_append, linesDegree_map_inl_fst, zero_add,
        ← add_assoc, add_zero] at e ⊢
      rw [e, Nat.cast_sub (R := ℤ) (by simpa using h3)]
      push_cast
      linear_combination (norm := (ring_nf; simp [two_zero]))
    rw [List.cons_append, e, List.append_assoc u v [h], ih (v ++ [h]) ?_ (by simp at h3 ⊢; omega)]
    · simp
    · refine (List.Perm.nodup_iff ?_).1 hn
      simp only [itemSlots, List.flatMap_append, List.flatMap_cons, CellItem.word,
        List.map_append, List.map_cons, List.map_nil]
      refine (List.Perm.append_right _ ?_).append_left _
      rw [← List.append_assoc]
      exact (List.perm_append_singleton _ _).symm

/-- Two stable discs, or two edges, change places. -/
theorem normalValue_swap (hF : IsLocalInvariant (K := K) d F)
    (A B C : List (CellItem L W CI OI OO)) (x y : CellItem L W CI OI OO) {k : ℤ}
    (hx : x.degree d - x.word.length = k) (hy : y.degree d - y.word.length = k)
    (hn : (itemSlots (A ++ x :: B ++ y :: C)).Nodup) :
    normalValue K d F (A ++ x :: B ++ y :: C) =
      sign K k • normalValue K d F (A ++ y :: B ++ x :: C) := by
  have e₁ := normalValue_moveRight hF A B (y :: C) x (by simpa using hn)
  have hn₂ : (itemSlots (A ++ y :: (B ++ x :: C))).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hn
    refine (List.Perm.flatMap_right _ ?_).map _
    rw [List.append_assoc, List.cons_append]
    exact ((List.perm_middle.cons x).trans
      ((List.Perm.swap y x _).trans (List.perm_middle.symm.cons y))).append_left A
  have e₂ := normalValue_moveRight hF A B (x :: C) y (by simpa using hn₂)
  have e₃ := normalValue_exchange hF (A ++ B) C x y (by
    refine (List.Perm.nodup_iff ?_).1 hn
    refine (List.Perm.flatMap_right _ ?_).map _
    rw [List.append_assoc, List.append_assoc, List.cons_append]
    exact List.perm_middle.symm.append_left A)
  simp only [List.append_assoc, List.cons_append] at e₁ e₂ e₃ ⊢
  rw [e₁, e₂, e₃, hx, hy, smul_smul, smul_smul, sign_eq_paritySign, sign_eq_paritySign,
    ← paritySign_add, ← paritySign_add]
  refine congrArg (paritySign K · • _) ?_
  push_cast
  generalize (k : ZMod 2) = p, linesDegree (itemLetters d B) = q
  revert p q
  decide

/-- Reversing an edge. -/
theorem normalValue_reverse (hF : IsLocalInvariant (K := K) d F)
    (A B : List (CellItem L W CI OI OO)) (a b : ℕ) :
    normalValue K d F (A ++ .edge a b :: B) =
      sign K d • normalValue K d F (A ++ .edge b a :: B) := by
  have hl : ∀ a b : ℕ, itemLetters d (A ++ CellItem.edge a b :: B) =
      itemLetters d A ++ Sum.inr (-d) :: itemLetters d B := fun a b => by
    simp [itemLetters, CellItem.letters, CellItem.word, CellItem.degree, cellDim, detCount]
  rw [normalValue, normalValue, hl, hl, hF.reverse A a b B, smul_comm]

/-- Exchanging two of the markers changes the parity. -/
theorem markerParity_map_swap {X : List (ℕ ⊕ ℤ)} (hn : (markersOf X).Nodup) {a b : ℕ}
    (hab : a ≠ b) (ha : a ∈ markersOf X) (hb : b ∈ markersOf X) :
    markerParity (X.map (Sum.map (Equiv.swap a b) id)) = markerParity X + 1 := by
  set f : ℕ → ℕ := ⇑(Equiv.swap a b)
  have hf : Function.Injective f := (Equiv.swap a b).injective
  obtain ⟨N, hN⟩ : ∃ N, (markersOf X).Perm (a :: b :: N) := by
    refine ⟨((markersOf X).erase a).erase b, (List.perm_cons_erase ha).trans ?_⟩
    exact (List.perm_cons_erase ((List.mem_erase_of_ne hab.symm).2 hb)).cons a
  have hd := hN.nodup_iff.1 hn
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  have hNfix : N.map f = N := (List.map_congr_left fun x hx => show f x = id x from
    Equiv.swap_apply_of_ne_of_ne (fun e : x = a => hd.1.2 (e ▸ hx))
      fun e : x = b => hd.2.1 (e ▸ hx)).trans
      (List.map_id N)
  have e := markerParity_map_add hf (X := X) (Y := (a :: b :: N).map Sum.inl)
    (by rw [markersOf_map_inl]; exact hN)
  have hY : ((a :: b :: N).map Sum.inl : List (ℕ ⊕ ℤ)).map (Sum.map f id) =
      (b :: a :: N).map Sum.inl := by
    conv_rhs => rw [← hNfix]
    simp [f, Function.comp_def]
  rw [hY] at e
  simp only [List.map_cons, markerParity, markersOf, List.filterMap_cons, Sum.getLeft?,
    List.countP_cons] at e
  rcases Nat.lt_or_gt_of_ne hab with h | h <;>
  · simp only [h, h.not_gt, decide_true, decide_false, if_true, Bool.false_eq_true, if_false,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero] at e
    linear_combination (norm := (ring_nf; try simp [two_zero])) e

/-- Two slots change names: the sign changes. -/
theorem normalValue_rename (hF : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    {g : List (CellItem L W CI OI OO)} (hn : (itemSlots g).Nodup) {a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ itemSlots g) (hb : b ∈ itemSlots g) :
    normalValue K d F (g.map (mapSlots (Equiv.swap a b))) = -normalValue K d F g := by
  have hmap : itemLetters d (g.map (mapSlots (Equiv.swap a b))) =
      (itemLetters d g).map (Sum.map (Equiv.swap a b) id) := by
    rw [itemLetters, itemLetters, List.flatMap_map, List.map_flatMap]
    refine congrArg (fun G => g.flatMap G) (funext fun x => ?_)
    have hw : (x.mapSlots (Equiv.swap a b)).word = x.word.map (Prod.map (Equiv.swap a b) id) := by
      cases x <;> rfl
    simp [CellItem.letters, hw, CellItem.degree_mapSlots, Function.comp_def]
  have hkey : markerParity (itemLetters d (g.map (mapSlots (Equiv.swap a b)))) =
      markerParity (itemLetters d g) + 1 := by
    rw [hmap]
    rw [← markersOf_itemLetters_eq (d := d)] at hn ha hb
    generalize itemLetters d g = X at hn ha hb
    exact markerParity_map_swap hn hab ha hb
  rw [normalValue, normalValue, hF, hkey, paritySign_add,
    show paritySign K (1 : ZMod 2) = -1 by simp [paritySign, sign, ZMod.val_one]]
  simp

/-- The slots of two lists of items. -/
theorem itemSlots_append_eq (A B : List (CellItem L W CI OI OO)) :
    itemSlots (A ++ B) = itemSlots A ++ itemSlots B := by
  simp [itemSlots]

/-- The parity of the degree of a stable disc. -/
theorem cast_degree_disc {u : List (ℕ × Option L)} (hu : 3 ≤ u.length) :
    ((CellItem.disc u : CellItem L W CI OI OO).degree d : ZMod 2) = u.length + d + 1 := by
  simp only [CellItem.degree, cellDim, detCount, Nat.cast_sub (R := ℤ) hu]
  push_cast
  linear_combination (norm := (ring_nf; reduce_mod_char))

/-- One term of splitting an item, with the new disc and edge put at the end. -/
theorem splitTerm_eq (hF : IsLocalInvariant (K := K) d F)
    (pre post : List (CellItem L W CI OI OO)) (x x' : CellItem L W CI OI OO)
    (u : List (ℕ × Option L)) (e : ℤ) (hn : (itemSlots (pre ++ x :: post)).Nodup)
    (h2 : ∀ a ∈ itemSlots (pre ++ x :: post), 2 ≤ a) (hu : 3 ≤ u.length)
    (hm : (x'.word.map Prod.fst ++ u.map Prod.fst).Perm (0 :: 1 :: x.word.map Prod.fst))
    (hl : ((x'.degree d + (CellItem.disc u : CellItem L W CI OI OO).degree d - d + 1 : ℤ) :
      ZMod 2) = (x.degree d : ℤ))
    (he : (e : ZMod 2) +
        markerParity (itemLetters d [x', .disc u, .edge 0 1]) + markerParity (x.letters d) =
      (x.degree d : ℤ)) :
    sign K (itemsDegree d pre + e) • F (pre ++ [x', .disc u, .edge 0 1] ++ post) =
      paritySign K ((itemsDegree d (pre ++ x :: post) : ZMod 2) +
          markerParity (itemLetters d (pre ++ x :: post))) •
        normalValue K d F (splitAtEnd pre post [x', .disc u, .edge 0 1]) := by
  set D : CellItem L W CI OI OO := .disc u with hD
  set E : CellItem L W CI OI OO := .edge 0 1 with hE
  simp only [itemSlots_append_eq, itemSlots_cons, List.mem_append] at hn h2
  have hperm : (itemSlots (pre ++ x' :: D :: E :: post)).Perm
      (0 :: 1 :: (itemSlots pre ++ (x.word.map Prod.fst ++ itemSlots post))) := by
    simp only [itemSlots_append_eq, itemSlots_cons, show D.word = u from rfl,
      show E.word = [] from rfl, List.map_nil, List.nil_append]
    rw [← List.append_assoc (x'.word.map Prod.fst)]
    refine ((hm.append_right _).append_left _).trans ?_
    rw [List.cons_append, List.cons_append]
    exact List.perm_middle.trans (List.perm_middle.cons 0)
  have hn₁ : (itemSlots (pre ++ x' :: D :: E :: post)).Nodup := by
    refine hperm.nodup_iff.2 ?_
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, hn, and_true, not_or]
    refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro h <;>
      first
        | exact absurd (h2 _ (.inl h)) (by omega)
        | exact absurd (h2 _ (.inr (.inl h))) (by omega)
        | exact absurd (h2 _ (.inr (.inr h))) (by omega)
  have hn₂ : (itemSlots (pre ++ x' :: D :: (post ++ [E]))).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hn₁
    refine (List.Perm.flatMap_right _ ?_).map _
    exact ((List.perm_append_singleton E post).symm.cons D |>.cons x').append_left pre
  have e₁ := normalValue_moveRight hF (pre ++ [x', D]) post [] E (by simpa using hn₁)
  have e₂ := normalValue_moveRight hF (pre ++ [x']) post [E] D (by simpa using hn₂)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e₁ e₂
  simp only [splitAtEnd, List.append_assoc, List.cons_append, List.nil_append]
  rw [← paritySign_smul_normalValue (K := K) (d := d) (F := F) (pre ++ x' :: D :: E :: post), e₁,
    e₂, smul_smul, smul_smul, smul_smul, sign_eq_paritySign, ← paritySign_add, ← paritySign_add,
    ← paritySign_add]
  refine congrArg (paritySign K · • _) ?_
  have hlen := hm.length_eq
  simp only [List.length_append, List.length_map, List.length_cons] at hlen
  have hlen' : (x'.word.length : ZMod 2) + u.length = x.word.length := by
    rw [← Nat.cast_add, hlen]
    push_cast
    linear_combination two_zero
  have hM : markersOf (itemLetters d [x', D, E]) = x'.word.map Prod.fst ++ u.map Prod.fst := by
    simp [markersOf_itemLetters, hD, hE, CellItem.word]
  have hlow : ∀ m, m = 0 ∨ m = 1 → ∀ s, (∀ a ∈ s, 2 ≤ a) → crossCount [m] s = 0 := fun m hm s hs =>
    crossCount_singleton_left_of_le fun a ha => by
      have := hs a ha
      omega
  have hhigh : ∀ m, m = 0 ∨ m = 1 → ∀ s, (∀ a ∈ s, 2 ≤ a) →
      crossCount s [m] = (s.length : ℕ) := fun m hm s hs =>
    crossCount_singleton_right_of_lt fun a ha => by
      have := hs a ha
      omega
  have hc₁ : crossCount (itemSlots pre) (x'.word.map Prod.fst ++ u.map Prod.fst) =
      crossCount (itemSlots pre) (x.word.map Prod.fst) := by
    rw [crossCount_perm_right _ hm,
      show (0 :: 1 :: x.word.map Prod.fst) = [0] ++ ([1] ++ x.word.map Prod.fst) from rfl,
      crossCount_append_right, crossCount_append_right, hhigh 0 (.inl rfl) _ fun a ha =>
        h2 a (.inl ha), hhigh 1 (.inr rfl) _ fun a ha => h2 a (.inl ha)]
    linear_combination (norm := (ring_nf; simp [two_zero]))
  have hc₂ : crossCount (x'.word.map Prod.fst ++ u.map Prod.fst) (itemSlots post) =
      crossCount (x.word.map Prod.fst) (itemSlots post) := by
    rw [show crossCount (x'.word.map Prod.fst ++ u.map Prod.fst) (itemSlots post) =
        crossCount (0 :: 1 :: x.word.map Prod.fst) (itemSlots post) from
      (hm.map fun m => countBelow m (itemSlots post)).sum_eq,
      show (0 :: 1 :: x.word.map Prod.fst) = [0] ++ ([1] ++ x.word.map Prod.fst) from rfl,
      crossCount_append_left, crossCount_append_left, hlow 0 (.inl rfl) _ fun a ha =>
        h2 a (.inr (.inr ha)), hlow 1 (.inr rfl) _ fun a ha => h2 a (.inr (.inr ha))]
    simp
  have hs : itemLetters d (pre ++ x' :: D :: E :: post) =
      itemLetters d pre ++ (itemLetters d [x', D, E] ++ itemLetters d post) := by
    simp [itemLetters]
  have hg : itemLetters d (pre ++ x :: post) =
      itemLetters d pre ++ (x.letters d ++ itemLetters d post) := by
    simp [itemLetters]
  have hDw : D.word = u := rfl
  have hEw : E.word = [] := rfl
  have hEd : E.degree d = -d := by simp [hE, CellItem.degree, cellDim, detCount]
  have hDd : (D.degree d : ZMod 2) = u.length + d + 1 := cast_degree_disc hu
  have hL : linesDegree (itemLetters d [x', D, E]) = linesDegree (x.letters d) + 1 := by
    simp only [itemLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      linesDegree_append, linesDegree_letters, hDw, hEw, hEd, List.length_nil]
    push_cast at hl ⊢
    linear_combination (norm := (ring_nf; reduce_mod_char)) hl + hlen'
  have hkD : ((D.degree d - D.word.length : ℤ) : ZMod 2) +
      ((E.degree d - E.word.length : ℤ) : ZMod 2) = 1 := by
    simp only [hDw, hEw, hEd, List.length_nil]
    push_cast
    linear_combination (norm := (ring_nf; try reduce_mod_char)) hDd
  have hdeg := degree_itemLetters d (pre ++ x :: post)
  have hdpre := degree_itemLetters d pre
  have hdpost := degree_itemLetters d post
  simp only [hs, hg, markerParity_append, markersOf_append, linesDegree_append, hM,
    markersOf_itemLetters_eq, markersOf_letters, List.length_append, List.length_map,
    crossCount_append_right, hL] at hdeg hdpre hdpost ⊢
  rw [crossCount_append_right] at hc₁
  simp only [crossCount_append_left] at hc₂ ⊢
  have hsum : itemsDegree d (pre ++ x :: post) =
      itemsDegree d pre + (x.degree d + itemsDegree d post) := by simp [itemsDegree]
  simp only [hsum, hDw, hEw, hEd, List.length_nil] at hdeg hkD ⊢
  generalize itemsDegree d pre = a at hdpre hdeg ⊢
  generalize itemsDegree d post = b at hdpost hdeg ⊢
  push_cast at hdeg hkD ⊢
  have hxd : (x.word.length : ZMod 2) + linesDegree (x.letters d) = (x.degree d : ℤ) := by
    rw [linesDegree_letters]
    push_cast
    ring
  linear_combination (norm := (ring_nf; reduce_mod_char))
    hdeg + hdpre + hc₁ + hc₂ + he + hxd +
      linesDegree (itemLetters d post) * hkD + linesDegree (itemLetters d pre) * hlen'

/-- The parity of a word of markers and one line behind it. -/
theorem markerParity_word_line (s : List ℕ) (k : ℤ) :
    markerParity (s.map Sum.inl ++ [Sum.inr k]) = markerParity (s.map Sum.inl) := by
  simp [markerParity_append, markerParity, show markersOf [(Sum.inr k : ℕ ⊕ ℤ)] = [] from rfl,
    show markersOf ([] : List (ℕ ⊕ ℤ)) = [] from rfl, crossCount, countBelow]

/-- The parity of two words of markers one after the other. -/
theorem markerParity_words (s t : List ℕ) :
    markerParity ((s ++ t).map Sum.inl) =
      markerParity (s.map Sum.inl) + markerParity (t.map Sum.inl) + crossCount s t := by
  simp [markerParity_append]

/-- The parity of the two words into which a component splits, the line of the first between. -/
theorem markerParity_pair (x' : CellItem L W CI OI OO) (u : List (ℕ × Option L)) :
    markerParity (itemLetters d [x', .disc u, .edge 0 1]) =
      markerParity ((x'.word.map Prod.fst).map Sum.inl) +
        markerParity ((u.map Prod.fst).map Sum.inl) +
        crossCount (x'.word.map Prod.fst) (u.map Prod.fst) +
        ((x'.degree d - x'.word.length : ℤ) : ZMod 2) * (u.length : ℕ) := by
  have hw : ∀ (w : List (ℕ × Option L)), (w.map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) =
      (w.map Prod.fst).map Sum.inl := fun w => by simp
  have hu : (CellItem.disc u : CellItem L W CI OI OO).word = u := rfl
  have he : (CellItem.edge 0 1 : CellItem L W CI OI OO).word = [] := rfl
  simp only [itemLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil, CellItem.letters,
    hu, he, List.map_nil, List.nil_append, hw]
  have hr : ∀ k : ℤ, markersOf [(Sum.inr k : ℕ ⊕ ℤ)] = [] := fun k => rfl
  have hc : ∀ s : List ℕ, crossCount s [] = 0 := fun s => by simp [crossCount, countBelow]
  have hp : ∀ k : ℤ, markerParity [(Sum.inr k : ℕ ⊕ ℤ)] = 0 := fun k => by
    simp [markerParity, markersOf]
  simp only [markerParity_append, markersOf_append, markersOf_map_inl, linesDegree_append,
    linesDegree_map_inl, linesDegree, hr, hc, hp, List.append_nil, List.length_nil,
    List.length_map]
  push_cast
  ring

/-- A term of splitting off a block away from the marked point. -/
theorem cutSplit_eq (hF : IsLocalInvariant (K := K) d F)
    (pre post : List (CellItem L W CI OI OO)) (x : CellItem L W CI OI OO)
    (mk : List (ℕ × Option L) → CellItem L W CI OI OO) (ε : ℤ) (P B R : List (ℕ × Option L))
    (hmk : ∀ v, (mk v).word = v)
    (hdeg : ∀ v : List (ℕ × Option L), v.length = P.length + R.length + 1 →
      ((mk v).degree d : ZMod 2) = v.length + ε + 1)
    (hx : x.word = P ++ (B ++ R)) (hxd : (x.degree d : ZMod 2) = x.word.length + ε + 1)
    (hn : (itemSlots (pre ++ x :: post)).Nodup)
    (h2 : ∀ a ∈ itemSlots (pre ++ x :: post), 2 ≤ a) (hB : 2 ≤ B.length) :
    sign K (itemsDegree d pre + cutExponent ε P B R) • F (pre ++ cutItems mk 0 1 P B R ++ post) =
      paritySign K ((itemsDegree d (pre ++ x :: post) : ZMod 2) +
          markerParity (itemLetters d (pre ++ x :: post))) •
        normalValue K d F (splitAtEnd pre post (cutItems mk 0 1 P B R)) := by
  have h2x : ∀ a ∈ x.word.map Prod.fst, 2 ≤ a := fun a ha => h2 a (by
    rw [itemSlots_append_eq, itemSlots_cons]
    exact List.mem_append_right _ (List.mem_append_left _ ha))
  have hnx : (x.word.map Prod.fst).Nodup := by
    rw [itemSlots_append_eq, itemSlots_cons] at hn
    exact (List.nodup_append.1 (List.nodup_append.1 hn).2.1).1
  simp only [hx, List.map_append, List.mem_append] at h2x hnx
  obtain ⟨-, -, hBR⟩ := List.nodup_append.1 (List.nodup_append.1 hnx).2.1
  refine splitTerm_eq hF pre post x _ _ _ hn h2 (by simp; omega) ?_ ?_ ?_
  · simp only [hmk, hx, List.map_append, List.map_cons, List.map_nil]
    rw [List.append_assoc]
    refine List.perm_middle.trans (List.Perm.cons 0 ?_)
    refine List.Perm.trans ?_ (List.perm_append_singleton _ _)
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine List.Perm.trans ?_ (List.Perm.append_right _ List.perm_append_comm)
    rw [List.append_assoc]
    exact List.Perm.refl _
  · rw [hxd]
    push_cast
    rw [hdeg _ (by simp; omega), cast_degree_disc (by simp; omega), hx]
    simp only [List.length_append, List.length_cons, List.length_nil]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
  · have hxl : markerParity (x.letters d) =
        markerParity (((P ++ (B ++ R)).map Prod.fst).map Sum.inl) := by
      rw [CellItem.letters, ← markerParity_word_line _ (x.degree d - x.word.length), hx]
      simp [Function.comp_def]
    rw [markerParity_pair, hxl, hmk, hxd, hx]
    simp only [List.map_append (f := Prod.fst), List.map_cons (f := Prod.fst),
      List.map_nil (f := Prod.fst)]
    rw [show P.map Prod.fst ++ 0 :: R.map Prod.fst =
      P.map Prod.fst ++ ([0] ++ R.map Prod.fst) from rfl]
    push_cast
    simp only [markerParity_words, crossCount_append_left, crossCount_append_right]
    rw [hdeg _ (by simp; omega)]
    have hs : ∀ m : ℕ, markerParity ([m].map Sum.inl) = 0 := fun m => by
      simp [markerParity, markersOf]
    simp only [hs,
      crossCount_singleton_left_of_le (m := 0) (t := R.map Prod.fst) fun a _ => Nat.zero_le a,
      crossCount_singleton_left_of_le (m := 0) (t := B.map Prod.fst) fun a _ => Nat.zero_le a,
      crossCount_singleton_left_of_le (m := 0) (t := [1]) fun a _ => Nat.zero_le a,
      crossCount_singleton_right_of_lt (m := 0) (s := P.map Prod.fst) fun a ha =>
        Nat.lt_of_lt_of_le Nat.two_pos (h2x a (.inl ha)),
      crossCount_singleton_right_of_lt (m := 1) (s := P.map Prod.fst) fun a ha =>
        h2x a (.inl ha),
      crossCount_singleton_right_of_lt (m := 1) (s := B.map Prod.fst) fun a ha =>
        h2x a (.inr (.inl ha)),
      crossCount_singleton_right_of_lt (m := 1) (s := R.map Prod.fst) fun a ha =>
        h2x a (.inr (.inr ha)),
      List.length_map, List.length_append, List.length_cons, List.length_nil]
    have hc := crossCount_add_swap (s := R.map Prod.fst) (t := B.map Prod.fst)
      fun a ha hb => hBR a hb a ha rfl
    simp only [List.length_map] at hc
    simp only [cutExponent]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char)) hc

/-- A term of splitting off a block around the marked point. -/
theorem wrapSplit_eq (hF : IsLocalInvariant (K := K) d F)
    (pre post : List (CellItem L W CI OI OO)) (c : W) (P M' R : List (ℕ × Option L))
    (hn : (itemSlots (pre ++ .annulus c (P ++ (M' ++ R)) :: post)).Nodup)
    (h2 : ∀ a ∈ itemSlots (pre ++ .annulus c (P ++ (M' ++ R)) :: post), 2 ≤ a)
    (hw : WrapCond P M' R) :
    sign K (itemsDegree d pre + wrapExponent P M' R) • F (pre ++ wrapItems c 0 1 P M' R ++ post) =
      paritySign K ((itemsDegree d (pre ++ .annulus c (P ++ (M' ++ R)) :: post) : ZMod 2) +
          markerParity (itemLetters d (pre ++ .annulus c (P ++ (M' ++ R)) :: post))) •
        normalValue K d F (splitAtEnd pre post (wrapItems c 0 1 P M' R)) := by
  have hx : (CellItem.annulus c (P ++ (M' ++ R)) : CellItem L W CI OI OO).word =
      P ++ (M' ++ R) := rfl
  have h2x : ∀ a ∈ (P ++ (M' ++ R)).map Prod.fst, 2 ≤ a := fun a ha => h2 a (by
    rw [itemSlots_append_eq, itemSlots_cons, hx]
    exact List.mem_append_right _ (List.mem_append_left _ ha))
  have hnx : ((P ++ (M' ++ R)).map Prod.fst).Nodup := by
    rw [itemSlots_append_eq, itemSlots_cons, hx] at hn
    exact (List.nodup_append.1 (List.nodup_append.1 hn).2.1).1
  simp only [List.map_append, List.mem_append] at h2x hnx
  obtain ⟨-, h₂, hPMR⟩ := List.nodup_append.1 hnx
  obtain ⟨hP0, hPR⟩ := hw
  refine splitTerm_eq hF pre post _ _ _ _ hn h2 ?_ ?_ ?_ ?_
  · simp
    omega
  · simp only [CellItem.word, List.map_append, List.map_cons, List.map_nil, List.cons_append]
    refine List.Perm.cons 0 ?_
    rw [← List.append_assoc]
    refine (List.perm_append_singleton 1 _).trans (List.Perm.cons 1 ?_)
    refine List.perm_append_comm.trans ?_
    rw [List.append_assoc]
    refine (List.perm_append_comm (l₁ := R.map Prod.fst)).trans ?_
    rw [List.append_assoc]
  · push_cast
    rw [cast_degree_annulus, cast_degree_annulus, cast_degree_disc (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char))
  · have hxl : markerParity
        ((CellItem.annulus c (P ++ (M' ++ R)) : CellItem L W CI OI OO).letters d) =
        markerParity (((P ++ (M' ++ R)).map Prod.fst).map Sum.inl) := by
      rw [CellItem.letters, hx, ← markerParity_word_line _
        ((CellItem.annulus c (P ++ (M' ++ R)) : CellItem L W CI OI OO).degree d -
          (P ++ (M' ++ R)).length)]
      simp [Function.comp_def]
    rw [markerParity_pair, hxl]
    simp only [CellItem.word, List.map_append (f := Prod.fst), List.map_cons (f := Prod.fst),
      List.map_nil (f := Prod.fst)]
    rw [show (0 :: M'.map Prod.fst) = [0] ++ M'.map Prod.fst from rfl]
    simp only [markerParity_words, crossCount_append_left, crossCount_append_right]
    have hs : ∀ m : ℕ, markerParity ([m].map Sum.inl) = 0 := fun m => by
      simp [markerParity, markersOf]
    simp only [hs,
      crossCount_singleton_left_of_le (m := 0) (t := M'.map Prod.fst) fun a _ => Nat.zero_le a,
      crossCount_singleton_left_of_le (m := 0) (t := R.map Prod.fst) fun a _ => Nat.zero_le a,
      crossCount_singleton_left_of_le (m := 0) (t := P.map Prod.fst) fun a _ => Nat.zero_le a,
      crossCount_singleton_left_of_le (m := 0) (t := [1]) fun a _ => Nat.zero_le a,
      crossCount_singleton_right_of_lt (m := 1) (s := P.map Prod.fst) fun a ha =>
        h2x a (.inl ha),
      crossCount_singleton_right_of_lt (m := 1) (s := M'.map Prod.fst) fun a ha =>
        h2x a (.inr (.inl ha)),
      crossCount_singleton_right_of_lt (m := 1) (s := R.map Prod.fst) fun a ha =>
        h2x a (.inr (.inr ha)),
      List.length_map]
    have hc := crossCount_add_swap (s := P.map Prod.fst) (t := M'.map Prod.fst)
      fun a ha hb => hPMR a ha a (List.mem_append_left _ hb) rfl
    have hc' := crossCount_add_swap (s := P.map Prod.fst) (t := R.map Prod.fst)
      fun a ha hb => hPMR a ha a (List.mem_append_right _ hb) rfl
    simp only [List.length_map] at hc hc'
    simp only [wrapExponent, CellItem.degree, cellDim, detCount, List.length_append,
      List.length_cons, List.length_nil]
    push_cast
    linear_combination (norm := (ring_nf; reduce_mod_char)) hc + hc'

/-- **Splitting a list**: with the new disc and node at the end the sign is that of the degree and
of the markers of the list. -/
theorem signedSum_splitList_eq (hF : IsLocalInvariant (K := K) d F)
    (g : List (CellItem L W CI OI OO)) (hn : (itemSlots g).Nodup)
    (h2 : ∀ a ∈ itemSlots g, 2 ≤ a) :
    signedSum K F (splitList d g) =
      paritySign K ((itemsDegree d g : ZMod 2) + markerParity (itemLetters d g)) •
        itemSum (splitValue K d F) [] g := by
  suffices key : ∀ pre g' : List (CellItem L W CI OI OO), pre ++ g' = g →
      sign K (itemsDegree d pre) • signedSum K (fun t => F (pre ++ t)) (splitList d g') =
        paritySign K ((itemsDegree d g : ZMod 2) + markerParity (itemLetters d g)) •
          itemSum (splitValue K d F) pre g' by
    simpa [itemsDegree, sign] using key [] g rfl
  intro pre g'
  induction g' generalizing pre with
  | nil => simp [splitList, itemSum]
  | cons x post ih =>
    intro hg
    have ih := ih (pre ++ [x]) (by simpa using hg)
    simp only [splitList, signedSum_append, smul_add, itemSum]
    rw [signedSum_map_add (fun t => F (pre ++ t)) (x.degree d) (fun t => x :: t)]
    refine congrArg₂ (· + ·) ?_ ?_
    · subst hg
      rw [show signedSum K (fun t => F (pre ++ t))
          ((x.splitTerms d).map fun t => (t.1, t.2 ++ post)) =
        signedSum K (fun t => F (pre ++ t ++ post)) (x.splitTerms d) by
          simp [signedSum, Function.comp_def]]
      cases x with
      | disc w =>
        rw [CellItem.signedSum_splitTerms_disc, smul_cutSum, splitValue, smul_cutSum]
        refine cutSum_congr fun P B R hwd => ?_
        subst hwd
        split_ifs with hc
        · rw [smul_smul, ← sign_add]
          refine cutSplit_eq hF pre post _ disc d P B R (fun v => rfl) ?_ rfl ?_ hn h2 hc.2.1
          · intro v hv
            have := hc.2.2
            simp only [CellItem.degree, cellDim, detCount,
              Nat.cast_sub (R := ℤ) (show 3 ≤ v.length by omega)]
            push_cast
            linear_combination (norm := (ring_nf; reduce_mod_char))
          · have := hc.2.2
            have := hc.2.1
            simp only [CellItem.degree, cellDim, detCount, CellItem.word,
              Nat.cast_sub (R := ℤ) (show 3 ≤ (P ++ (B ++ R)).length by simp; omega)]
            push_cast
            linear_combination (norm := (ring_nf; reduce_mod_char))
        · rw [smul_zero, smul_zero]
      | annulus c w =>
        rw [CellItem.signedSum_splitTerms_annulus, smul_add, smul_cutSum, smul_cutSum, splitValue,
          smul_add, smul_cutSum, smul_cutSum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine cutSum_congr fun P B R hwd => ?_
          subst hwd
          split_ifs with hc
          · rw [smul_smul, ← sign_add]
            refine cutSplit_eq hF pre post _ (annulus c) 0 P B R (fun v => rfl) ?_ rfl ?_ hn h2
              hc.2.1
            · intro v _
              simp [CellItem.degree, cellDim, detCount, CharTwo.sub_eq_add]
            · simp [CellItem.degree, cellDim, detCount, CellItem.word, CharTwo.sub_eq_add]
          · rw [smul_zero, smul_zero]
        · refine cutSum_congr fun P B R hwd => ?_
          subst hwd
          split_ifs with hc
          · rw [smul_smul, ← sign_add]
            exact wrapSplit_eq hF pre post c P B R hn h2 hc
          · rw [smul_zero, smul_zero]
      | _ => simp [CellItem.splitTerms, splitValue]
    · rw [smul_smul, ← sign_add]
      convert ih using 2
      · simp [itemsDegree]
      · simp [Function.comp_def, List.append_assoc]

/-- **The exponent of inserting an annulus** along a circle, read in the markers. -/
theorem glueExponent_eq {pre post : List (CellItem L W CI OI OO)} {c : W} {first : ℕ × Option L}
    {rest : List (ℕ × Option L)} {s : ℕ} {blocks : List (ℕ × List (ℕ × Option L))}
    (hn : (itemSlots (pre ++ .annulus c (first :: rest) :: post)).Nodup)
    (hs : s ∈ itemSlots (pre ++ post)) (hk : (blocks.map Prod.fst).Nodup)
    (hb : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot (pre ++ post) b.1)
    (hoff : ∀ x ∈ blocks.map Prod.fst, x ∉ (first :: rest).map Prod.fst)
    (hflat : blocks.flatMap Prod.snd = rest) (hsk : s ∈ blocks.map Prod.fst) :
    (((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (((rest.length : ℤ) * ((pre.map (CellItem.degree d)).sum + 1)), pre ++ post)).1 : ℤ) :
          ZMod 2) =
      markerParity (itemLetters d (pre ++ .annulus c (first :: rest) :: post)) +
        markerParity (itemLetters d (insertCircle s first blocks (pre ++ post))) +
        glueParity d s pre (pre ++ .annulus c (first :: rest) :: post) := by
  set m := first.1 with hm
  obtain ⟨hnGp, hdisj, hmR, hmg, hng⟩ : (rest.map Prod.fst ++ itemSlots (pre ++ post)).Nodup ∧
      (∀ a ∈ itemSlots pre, a ∉ rest.map Prod.fst) ∧ m ∉ rest.map Prod.fst ∧
      m ∉ itemSlots (pre ++ post) ∧ (itemSlots (pre ++ post)).Nodup := by
    have hp : (itemSlots (pre ++ CellItem.annulus c (first :: rest) :: post)).Perm
        (m :: (rest.map Prod.fst ++ itemSlots (pre ++ post))) := by
      simp only [itemSlots_append_eq, itemSlots_cons,
        show (CellItem.annulus c (first :: rest) : CellItem L W CI OI OO).word = first :: rest
          from rfl, List.map_cons, List.cons_append]
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    have h := hp.nodup_iff.1 hn
    rw [List.nodup_cons] at h
    simp only [List.mem_append, not_or] at h
    refine ⟨h.2, fun a ha hr => ?_, h.1.1, h.1.2, (List.nodup_append.1 h.2).2.1⟩
    exact (List.nodup_append.1 h.2).2.2 a hr a
      (by rw [itemSlots_append_eq]; exact List.mem_append_left _ ha) rfl
  have hsR : s ∉ rest.map Prod.fst := fun h => (List.nodup_append.1 hnGp).2.2 s h s hs rfl
  have hms : m ≠ s := fun e => hmg (e ▸ hs)
  -- the items with the blocks in their places
  set gf := (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2;
    (acc.1 + r.1, r.2)) (0, pre ++ post)).2 with hgf
  have hsnd : gf = (pre ++ post).map
      (CellItem.modifyWord fun w => w.flatMap fun z => z :: blockAt blocks z.1) :=
    foldr_insertAfter_snd d blocks 0 hk
      (fun x hx hr => hoff x hx (by rw [hflat] at hr; simp [hr])) hng
  have e₁ := cast_foldr_insertAfter d blocks hb (by rw [hflat]; exact hnGp)
  rw [hflat, ← hgf] at e₁
  have hperm : (markersOf (itemLetters d gf)).Perm
      (rest.map Prod.fst ++ itemSlots (pre ++ post)) := by
    have := slots_foldr_insertAfter d blocks 0 hb
    rw [hflat, ← hgf] at this
    rw [markersOf_itemLetters]
    simpa [itemSlots, List.map_flatMap] using this
  -- the glued circle renames one marker of these
  have hins : itemLetters d (insertCircle s first blocks (pre ++ post)) =
      (itemLetters d gf).map (Sum.map (fun x => if x = s then m else x) id) := by
    rw [hsnd, insertCircle, itemLetters, itemLetters, List.flatMap_map, List.flatMap_map,
      List.map_flatMap]
    refine congrArg (fun G => List.flatMap G (pre ++ post)) (funext fun y => ?_)
    have hlen : (y.word.flatMap (expandSlot s first blocks)).length =
        (y.word.flatMap fun z => z :: blockAt blocks z.1).length := by
      simp [expandSlot]
    have hd : (y.modifyWord fun w => w.flatMap (expandSlot s first blocks)).degree d =
        (y.modifyWord fun w => w.flatMap fun z => z :: blockAt blocks z.1).degree d := by
      cases y <;> simp [CellItem.modifyWord, CellItem.degree, cellDim, detCount, expandSlot]
    rw [CellItem.letters, CellItem.letters, hd, word_modifyWord_flatMap, word_modifyWord_flatMap,
      hlen, List.map_append, List.map_cons, List.map_nil, Sum.map_inr, id_eq, List.map_flatMap,
      List.map_map, List.map_flatMap]
    refine congrArg (· ++ _) (congrArg (fun G => List.flatMap G y.word) (funext fun z => ?_))
    simp only [expandSlot, List.map_cons, Function.comp_apply, Sum.map_inl]
    refine congrArg₂ List.cons (congrArg Sum.inl ?_) (List.map_congr_left fun a ha => ?_)
    · unfold cornerRelabel
      cases hl : (cornerLabels first.2 blocks).lookup z.1 with
      | some l => rfl
      | none =>
        by_cases hz : z.1 = s
        · have hlk := List.lookup_eq_none_iff.1 hl
          obtain ⟨q, hq, hqs⟩ := List.mem_map.1
            (show s ∈ (cornerLabels first.2 blocks).map Prod.fst by
              rw [map_fst_cornerLabels]; exact hsk)
          simpa [hz, hqs] using hlk q hq
        · simp [hz]
    · have har : a.1 ∈ rest.map Prod.fst :=
        List.mem_map_of_mem (hflat ▸ mem_flatMap_of_mem_blockAt ha)
      simp only [Function.comp_apply, Sum.map_inl]
      rw [if_neg fun e : a.1 = s => hsR (e ▸ har)]
  obtain ⟨N, hN, -, -, -, hren⟩ := markerParity_map_rename (m := m) (hperm.nodup_iff.2 hnGp)
    (hperm.mem_iff.2 (List.mem_append_right _ hs))
    (fun h => (List.mem_append.1 (hperm.mem_iff.1 h)).elim hmR hmg)
  have hall := hperm.symm.trans hN
  have hbm := countBelow_perm (m := m) hall
  have hbs := countBelow_perm (m := s) hall
  have hone : countBelow m [s] + countBelow s [m] = (1 : ZMod 2) := by
    rcases Nat.lt_or_gt_of_ne hms with hlt | hlt <;> simp [countBelow, hlt, hlt.not_gt]
  have hself : countBelow s [s] = (0 : ZMod 2) := by simp [countBelow]
  have hswap := crossCount_add_swap hdisj
  have hX : crossCount (itemSlots pre) [m] + countBelow m (itemSlots pre) =
      ((itemSlots pre).length : ZMod 2) := by
    rw [crossCount_singleton_right, add_comm, countBelow_add_countAbove fun h =>
      hmg (by rw [itemSlots_append_eq]; exact List.mem_append_left _ h)]
  -- compare the parities
  have hG : itemLetters d (pre ++ CellItem.annulus c (first :: rest) :: post) =
      itemLetters d pre ++ (([m] ++ rest.map Prod.fst).map Sum.inl ++
        ([Sum.inr (-1)] ++ itemLetters d post)) := by
    simp [itemLetters, CellItem.letters, CellItem.word, CellItem.degree, cellDim, detCount, hm,
      Function.comp_def]
  have hdpre : ((pre.map (CellItem.degree d)).sum : ZMod 2) =
      (itemSlots pre).length + linesDegree (itemLetters d pre) := by
    rw [← markersOf_itemLetters_eq (d := d)]
    exact (degree_itemLetters d pre).symm
  rw [foldr_insertAfter_add, hins, hren, hG]
  rw [show (rest.map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) = (rest.map Prod.fst).map Sum.inl by simp,
    itemLetters_append] at e₁
  push_cast at hdpre ⊢
  rw [hdpre, e₁]
  have hone' : markersOf [(Sum.inr (-1) : ℕ ⊕ ℤ)] = [] := rfl
  have hp1 : markerParity [(Sum.inr (-1) : ℕ ⊕ ℤ)] = 0 := by simp [markerParity, markersOf]
  have hm1 : markerParity (Sum.inl m :: ([] : List ℕ).map Sum.inl : List (ℕ ⊕ ℤ)) = 0 := by
    simp [markerParity, markersOf]
  have hl1 : linesDegree [(Sum.inr (-1) : ℕ ⊕ ℤ)] = 1 := by simp [linesDegree, CharTwo.neg_eq]
  have hc0 : ∀ t, crossCount [] t = 0 := fun t => by simp [crossCount]
  rw [show (s :: N) = [s] ++ N from rfl] at hbm hbs
  simp only [itemSlots_append_eq, itemSlots_cons, glueParity,
    show (CellItem.annulus c (first :: rest) : CellItem L W CI OI OO).word = first :: rest
      from rfl, List.map_cons, ← hm,
    show (m :: rest.map Prod.fst) = [m] ++ rest.map Prod.fst from rfl,
    markerParity_append, markerParity_words, markersOf_append, markersOf_map_inl, hone', hp1, hm1,
    hl1, hc0, markersOf_itemLetters_eq, linesDegree_map_inl, crossCount_append_left,
    crossCount_append_right, countBelow_append, List.length_append, List.length_map,
    List.length_singleton, List.nil_append] at hbm hbs hswap ⊢
  simp only [show ∀ t, crossCount [m] t = countBelow m t from fun t => by simp [crossCount]]
    at hX ⊢
  push_cast
  linear_combination (norm := (ring_nf; reduce_mod_char)) hswap + hX + hbm + hbs + hone + hself

end ChainFactorization
