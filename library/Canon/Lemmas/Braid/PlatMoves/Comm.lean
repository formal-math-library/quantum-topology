import Canon.Lemmas.Braid.PlatWalk

/-!
# Two far letters of a braid word commute in its plat closure

Let two neighbouring letters of a braid word on `2n` strands cross disjoint pairs of positions.
Exchanging them moves the two crossings past each other and changes nothing else in the picture
of the plat closure, so the plat closures of the two words are the same diagram, with the two
crossings exchanged.

## Main statement

* `Braid.platClosure_iso_comm`: for letters `(i, a)` and `(j, b)` with `i + 2 ≤ j`, at any place
  of a word, the plat closures of `u ++ (i, a) :: (j, b) :: v` and of
  `u ++ (j, b) :: (i, a) :: v` are isomorphic diagram codes.

The proof follows the strands of both words at once (`Braid.PlatModel.Reach.transfer`): outside
the slab between the lines above and below the two letters the two pictures agree, and a strand
that enters the slab at one of the four positions of the two letters meets, in either word, the
same end of the same crossing, one line higher or lower (`Braid.PlatModel.Comm.shift`).
-/

namespace Braid.PlatModel.Comm

variable {n : ℕ} {w w' : List (Fin (2 * n - 1) × Bool)} {m i j : ℕ}

/-- The positions that the two letters cross. -/
def Four (i j p : ℕ) : Prop :=
  (p = i ∨ p = i + 1) ∨ (p = j ∨ p = j + 1)

/-- The half-edges between the line above the two letters and the line below them, at the
positions that the letters cross. -/
def Slab (m i j : ℕ) : ℕ × ℕ × Bool → Prop
  | (l, p, true) => Four i j p ∧ (l = m ∨ l = m + 1)
  | (l, p, false) => Four i j p ∧ (l = m + 1 ∨ l = m + 2)

/-- Where an end of one of the two crossings goes when the letters are exchanged: the ends of
the upper letter move one line down and those of the lower letter one line up. Every other
half-edge stays. -/
def shift (m i j : ℕ) : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) =>
    if (p = i ∨ p = i + 1) ∧ l = m then (l + 1, p, true)
    else if (p = j ∨ p = j + 1) ∧ l = m + 1 then (l - 1, p, true) else (l, p, true)
  | (l, p, false) =>
    if (p = i ∨ p = i + 1) ∧ l = m + 1 then (l + 1, p, false)
    else if (p = j ∨ p = j + 1) ∧ l = m + 2 then (l - 1, p, false) else (l, p, false)

/-- The words `w` and `w'` have the same letters, except that `w` has a letter crossing the
positions `i`, `i + 1` at level `m` and one crossing `j`, `j + 1` at level `m + 1`, and `w'`
has them in the other order; the two letters are far from each other. -/
def IsSwap (w w' : List (Fin (2 * n - 1) × Bool)) (m i j : ℕ) : Prop :=
  w.length = w'.length ∧ m + 1 < w.length ∧ i + 2 ≤ j ∧
    (∀ p, platTouches w m p = (p == i || p == i + 1)) ∧
    (∀ p, platTouches w (m + 1) p = (p == j || p == j + 1)) ∧
    (∀ p, platTouches w' m p = (p == j || p == j + 1)) ∧
    (∀ p, platTouches w' (m + 1) p = (p == i || p == i + 1)) ∧
    ∀ l p, l ≠ m → l ≠ m + 1 → platTouches w' l p = platTouches w l p

/-- For `p` equal to `i` or `i + 1`, `shift m i j` takes the half-edge below line `m` in position
`p` to the half-edge below line `m + 1` in the same position. -/
theorem shift_true_i {p : ℕ} (hp : p = i ∨ p = i + 1) :
    shift m i j (m, p, true) = (m + 1, p, true) := by
  simp [shift, hp]

/-- For `p` equal to `i` or `i + 1`, `shift m i j` takes the half-edge above line `m + 1` in
position `p` to the half-edge above line `m + 2` in the same position. -/
theorem shift_false_i {p : ℕ} (hp : p = i ∨ p = i + 1) :
    shift m i j (m + 1, p, false) = (m + 2, p, false) := by
  simp [shift, hp]

/-- For `p` equal to `j` or `j + 1`, `shift m i j` takes the half-edge below line `m + 1` in
position `p` to the half-edge below line `m` in the same position. -/
theorem shift_true_j {p : ℕ} (hp : p = j ∨ p = j + 1) :
    shift m i j (m + 1, p, true) = (m, p, true) := by
  simp [shift, hp]

/-- For `p` equal to `j` or `j + 1`, `shift m i j` takes the half-edge above line `m + 2` in
position `p` to the half-edge above line `m + 1` in the same position. -/
theorem shift_false_j {p : ℕ} (hp : p = j ∨ p = j + 1) :
    shift m i j (m + 2, p, false) = (m + 1, p, false) := by
  simp [shift, hp]

/-- `shift m i j` keeps every half-edge below a line other than `m` and `m + 1`. -/
theorem shift_true_other {l p : ℕ} (hl : l ≠ m) (hl' : l ≠ m + 1) :
    shift m i j (l, p, true) = (l, p, true) := by
  simp [shift, hl, hl']

/-- `shift m i j` keeps every half-edge above a line other than `m + 1` and `m + 2`. -/
theorem shift_false_other {l p : ℕ} (hl : l ≠ m + 1) (hl' : l ≠ m + 2) :
    shift m i j (l, p, false) = (l, p, false) := by
  simp [shift, hl, hl']

/-- `shift m i j` keeps every half-edge that is not in the slab. -/
theorem shift_of_not_slab {x : ℕ × ℕ × Bool} (hx : ¬ Slab m i j x) : shift m i j x = x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · have h1 : ¬ ((p = i ∨ p = i + 1) ∧ l = m + 1) := fun h => hx ⟨Or.inl h.1, Or.inl h.2⟩
    have h2 : ¬ ((p = j ∨ p = j + 1) ∧ l = m + 2) := fun h => hx ⟨Or.inr h.1, Or.inr h.2⟩
    simp only [shift, if_neg h1, if_neg h2]
  · have h1 : ¬ ((p = i ∨ p = i + 1) ∧ l = m) := fun h => hx ⟨Or.inl h.1, Or.inl h.2⟩
    have h2 : ¬ ((p = j ∨ p = j + 1) ∧ l = m + 1) := fun h => hx ⟨Or.inr h.1, Or.inr h.2⟩
    simp only [shift, if_neg h1, if_neg h2]

/-- The test whether `p` is `i` or `i + 1` gives `true` when `p` is one of the two. -/
theorem touches_true {i p : ℕ} (hp : p = i ∨ p = i + 1) : (p == i || p == i + 1) = true := by
  simpa using hp

/-- The test whether `p` is `i` or `i + 1` gives `false` when `p` is neither of the two. -/
theorem touches_false {i p : ℕ} (h1 : p ≠ i) (h2 : p ≠ i + 1) :
    (p == i || p == i + 1) = false := by
  simp [h1, h2]

/-- Outside the slab the two words have the same ends of crossings. -/
theorem isDart_eq (h : IsSwap w w' m i j) {x : ℕ × ℕ × Bool} (hx : ¬ Slab m i j x) :
    platIsDart w' x = platIsDart w x := by
  obtain ⟨-, -, -, t0, t1, t0', t1', tother⟩ := h
  obtain ⟨l, p, s⟩ := x
  have hfour : ∀ l', (l' = m ∨ l' = m + 1) → (s = true → l' = l) → (s = false → l' + 1 = l) →
      platTouches w' l' p = platTouches w l' p := by
    intro l' hl' hs hs'
    have hp : ¬ Four i j p := by
      intro hp
      cases s
      · exact hx ⟨hp, by have := hs' rfl; omega⟩
      · exact hx ⟨hp, by have := hs rfl; omega⟩
    have h1 : p ≠ i := fun e => hp (Or.inl (Or.inl e))
    have h2 : p ≠ i + 1 := fun e => hp (Or.inl (Or.inr e))
    have h3 : p ≠ j := fun e => hp (Or.inr (Or.inl e))
    have h4 : p ≠ j + 1 := fun e => hp (Or.inr (Or.inr e))
    rcases hl' with rfl | rfl
    · rw [t0, t0', touches_false h1 h2, touches_false h3 h4]
    · rw [t1, t1', touches_false h1 h2, touches_false h3 h4]
  cases s
  · rw [platIsDart_false, platIsDart_false]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rfl
    · congr 1
      by_cases h1 : l - 1 = m ∨ l - 1 = m + 1
      · exact hfour (l - 1) h1 (fun e => Bool.noConfusion e) (fun _ => by omega)
      · exact tother _ _ (fun e => h1 (Or.inl e)) (fun e => h1 (Or.inr e))
  · rw [platIsDart_true, platIsDart_true]
    by_cases h1 : l = m ∨ l = m + 1
    · exact hfour l h1 (fun _ => rfl) (fun e => Bool.noConfusion e)
    · exact tother _ _ (fun e => h1 (Or.inl e)) (fun e => h1 (Or.inr e))

/-- A strand of `w` that enters the slab from above is matched by a strand of `w'`. -/
theorem entry_top (h : IsSwap w w' m i j) {p : ℕ} (hp : Four i j p) {y : ℕ × ℕ × Bool}
    (hy : Reach w (m, p, true) y) : Reach w' (m, p, true) (shift m i j y) := by
  obtain ⟨hlen, hlt, hfar, t0, t1, t0', t1', -⟩ := h
  rcases hp with hp | hp
  · have d : platIsDart w (m, p, true) = true := by
      rw [platIsDart_true, t0, touches_true hp]
    obtain rfl : y = (m, p, true) := hy.unique (Reach.refl d)
    rw [shift_true_i hp]
    have nd : platIsDart w' (m, p, true) = false := by
      rw [platIsDart_true, t0', touches_false (by omega) (by omega)]
    refine Reach.step nd ?_
    rw [platStep_of_lt w' (by omega)]
    exact Reach.refl (by rw [platIsDart_true, t1', touches_true hp])
  · have nd : platIsDart w (m, p, true) = false := by
      rw [platIsDart_true, t0, touches_false (by omega) (by omega)]
    have hy' := hy.of_step nd
    rw [platStep_of_lt w (by omega)] at hy'
    have d : platIsDart w (m + 1, p, true) = true := by
      rw [platIsDart_true, t1, touches_true hp]
    obtain rfl : y = (m + 1, p, true) := hy'.unique (Reach.refl d)
    rw [shift_true_j hp]
    exact Reach.refl (by rw [platIsDart_true, t0', touches_true hp])

/-- A strand of `w` that enters the slab from below is matched by a strand of `w'`. -/
theorem entry_bot (h : IsSwap w w' m i j) {p : ℕ} (hp : Four i j p) {y : ℕ × ℕ × Bool}
    (hy : Reach w (m + 2, p, false) y) : Reach w' (m + 2, p, false) (shift m i j y) := by
  obtain ⟨hlen, hlt, hfar, t0, t1, t0', t1', -⟩ := h
  rcases hp with hp | hp
  · have nd : platIsDart w (m + 2, p, false) = false := by
      rw [platIsDart_succ_false, t1, touches_false (by omega) (by omega)]
    have hy' := hy.of_step nd
    rw [platStep_succ_false] at hy'
    have d : platIsDart w (m + 1, p, false) = true := by
      rw [platIsDart_succ_false, t0, touches_true hp]
    obtain rfl : y = (m + 1, p, false) := hy'.unique (Reach.refl d)
    rw [shift_false_i hp]
    exact Reach.refl (by rw [platIsDart_succ_false, t1', touches_true hp])
  · have d : platIsDart w (m + 2, p, false) = true := by
      rw [platIsDart_succ_false, t1, touches_true hp]
    obtain rfl : y = (m + 2, p, false) := hy.unique (Reach.refl d)
    rw [shift_false_j hp]
    have nd : platIsDart w' (m + 2, p, false) = false := by
      rw [platIsDart_succ_false, t1', touches_false (by omega) (by omega)]
    refine Reach.step nd ?_
    rw [platStep_succ_false]
    exact Reach.refl (by rw [platIsDart_succ_false, t0', touches_true hp])

/-- A step that enters the slab enters it from above or from below. -/
theorem entry_of_step (hlt : m + 1 < w.length) {x : ℕ × ℕ × Bool} (h0 : ¬ Slab m i j x)
    (h1 : Slab m i j (platStep w x)) :
    ∃ p, Four i j p ∧ (platStep w x = (m, p, true) ∨ platStep w x = (m + 2, p, false)) := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · rw [platStep_false] at h1 ⊢
    split_ifs at h1 ⊢ with hl
    · obtain ⟨hp, hl'⟩ := h1
      refine ⟨p, hp, Or.inr ?_⟩
      have : l - 1 = m + 2 := by
        rcases hl' with e | e
        · exact absurd (show Slab m i j (l, p, false) from ⟨hp, Or.inr (by omega)⟩) h0
        · exact e
      rw [this]
    · obtain ⟨hp, hl'⟩ := h1
      refine ⟨platMate p, hp, Or.inl ?_⟩
      have : l = m := by omega
      rw [this]
  · rw [platStep_true] at h1 ⊢
    split_ifs at h1 ⊢ with hl
    · obtain ⟨hp, hl'⟩ := h1
      refine ⟨p, hp, Or.inl ?_⟩
      have : l + 1 = m := by
        rcases hl' with e | e
        · exact e
        · exact absurd (show Slab m i j (l, p, true) from ⟨hp, Or.inl (by omega)⟩) h0
      rw [this]
    · obtain ⟨hp, hl'⟩ := h1
      refine ⟨platMate p, hp, Or.inr ?_⟩
      have : l = m + 2 := by omega
      rw [this]

/-- **The strands of the two words.** A strand of `w` that starts at a half-edge which is not
on the line between the two letters, and first meets an end of a crossing at `y`, is matched by
the strand of `w'` from the same half-edge, which first meets the end `shift m i j y`. -/
theorem walk (h : IsSwap w w' m i j) {x y : ℕ × ℕ × Bool} (hx : x.1 ≠ m + 1)
    (hy : Reach w x y) : Reach w' x (shift m i j y) := by
  by_cases hS : Slab m i j x
  · obtain ⟨l, p, s⟩ := x
    cases s
    · obtain ⟨hp, hl⟩ := hS
      obtain rfl : l = m + 2 := hl.resolve_left hx
      exact entry_bot h hp hy
    · obtain ⟨hp, hl⟩ := hS
      obtain rfl : l = m := hl.resolve_right hx
      exact entry_top h hp hy
  · obtain ⟨y', h1, h2⟩ := Reach.transfer h.1 (Slab m i j) (fun y y' => y' = shift m i j y)
      (fun x hx => isDart_eq h hx) (fun y hy _ => (shift_of_not_slab hy).symm)
      (fun x₀ y hx₀ _ hS' hr => by
        obtain ⟨p, hp, hq | hq⟩ := entry_of_step h.2.1 hx₀ hS'
        · rw [hq] at hr ⊢
          exact ⟨_, entry_top h hp hr, rfl⟩
        · rw [hq] at hr ⊢
          exact ⟨_, entry_bot h hp hr, rfl⟩) hS hy
    rw [← h2]
    exact h1

/-! ### The ends of the crossings -/

/-- The half-edge that is the end number `k` of a crossing at level `l` whose letter crosses
the positions `q` and `q + 1`. -/
def dartAt (l q : ℕ) (k : ZMod 4) : ℕ × ℕ × Bool :=
  match k.val with
  | 0 => (l + 1, q + 1, false)
  | 1 => (l, q + 1, true)
  | 2 => (l, q, true)
  | _ => (l + 1, q, false)

/-- Every element of `ZMod 4` is `0`, `1`, `2` or `3`. -/
theorem four_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k
  decide

/-- The ends of the two crossings move with their letters, and every other end of a crossing
stays: `l` is the level of a letter of `w` that crosses the positions `q`, `q + 1`, and `l'` its
level in `w'`. -/
theorem shift_dartAt {l l' q : ℕ}
    (hc : (l = m ∧ q = i ∧ l' = m + 1) ∨ (l = m + 1 ∧ q = j ∧ l' = m) ∨
      (l ≠ m ∧ l ≠ m + 1 ∧ l' = l)) (k : ZMod 4) :
    shift m i j (dartAt l q k) = dartAt l' q k := by
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · exact shift_false_i (Or.inr rfl)
    · exact shift_true_i (Or.inr rfl)
    · exact shift_true_i (Or.inl rfl)
    · exact shift_false_i (Or.inl rfl)
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · exact shift_false_j (Or.inr rfl)
    · exact shift_true_j (Or.inr rfl)
    · exact shift_true_j (Or.inl rfl)
    · exact shift_false_j (Or.inl rfl)
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · exact shift_false_other (by omega) (by omega)
    · exact shift_true_other h1 h2
    · exact shift_true_other h1 h2
    · exact shift_false_other (by omega) (by omega)

/-- The strand of `w` that leaves an end of a crossing is matched by the strand of `w'` that
leaves the same end of the same crossing. -/
theorem start (h : IsSwap w w' m i j) {l l' q : ℕ}
    (hc : (l = m ∧ q = i ∧ l' = m + 1) ∨ (l = m + 1 ∧ q = j ∧ l' = m) ∨
      (l ≠ m ∧ l ≠ m + 1 ∧ l' = l)) (k : ZMod 4) {y : ℕ × ℕ × Bool}
    (hy : Reach w (platFlip (dartAt l q k)) y) :
    Reach w' (platFlip (dartAt l' q k)) (shift m i j y) := by
  obtain ⟨hlen, hlt, hfar, t0, t1, t0', t1', -⟩ := id h
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, rfl⟩
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · change Reach w (l + 1, q + 1, true) y at hy
      change Reach w' (l + 1 + 1, q + 1, true) (shift l q j y)
      have nd : platIsDart w (l + 1, q + 1, true) = false := by
        rw [platIsDart_true, t1, touches_false (by omega) (by omega)]
      have hy' := hy.of_step nd
      rw [platStep_of_lt w hlt] at hy'
      exact walk h (Nat.succ_ne_self _) hy'
    · change Reach w (l, q + 1, false) y at hy
      change Reach w' (l + 1, q + 1, false) (shift l q j y)
      have nd : platIsDart w' (l + 1, q + 1, false) = false := by
        rw [platIsDart_succ_false, t0', touches_false (by omega) (by omega)]
      refine Reach.step nd ?_
      rw [platStep_succ_false]
      exact walk h (Nat.succ_ne_self _).symm hy
    · change Reach w (l, q, false) y at hy
      change Reach w' (l + 1, q, false) (shift l q j y)
      have nd : platIsDart w' (l + 1, q, false) = false := by
        rw [platIsDart_succ_false, t0', touches_false (by omega) (by omega)]
      refine Reach.step nd ?_
      rw [platStep_succ_false]
      exact walk h (Nat.succ_ne_self _).symm hy
    · change Reach w (l + 1, q, true) y at hy
      change Reach w' (l + 1 + 1, q, true) (shift l q j y)
      have nd : platIsDart w (l + 1, q, true) = false := by
        rw [platIsDart_true, t1, touches_false (by omega) (by omega)]
      have hy' := hy.of_step nd
      rw [platStep_of_lt w hlt] at hy'
      exact walk h (Nat.succ_ne_self _) hy'
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · change Reach w (l' + 1 + 1, q + 1, true) y at hy
      change Reach w' (l' + 1, q + 1, true) (shift l' i q y)
      have nd : platIsDart w' (l' + 1, q + 1, true) = false := by
        rw [platIsDart_true, t1', touches_false (by omega) (by omega)]
      refine Reach.step nd ?_
      rw [platStep_of_lt w' (by omega)]
      exact walk h (Nat.succ_ne_self _) hy
    · change Reach w (l' + 1, q + 1, false) y at hy
      change Reach w' (l', q + 1, false) (shift l' i q y)
      have nd : platIsDart w (l' + 1, q + 1, false) = false := by
        rw [platIsDart_succ_false, t0, touches_false (by omega) (by omega)]
      have hy' := hy.of_step nd
      rw [platStep_succ_false] at hy'
      exact walk h (Nat.succ_ne_self _).symm hy'
    · change Reach w (l' + 1, q, false) y at hy
      change Reach w' (l', q, false) (shift l' i q y)
      have nd : platIsDart w (l' + 1, q, false) = false := by
        rw [platIsDart_succ_false, t0, touches_false (by omega) (by omega)]
      have hy' := hy.of_step nd
      rw [platStep_succ_false] at hy'
      exact walk h (Nat.succ_ne_self _).symm hy'
    · change Reach w (l' + 1 + 1, q, true) y at hy
      change Reach w' (l' + 1, q, true) (shift l' i q y)
      have nd : platIsDart w' (l' + 1, q, true) = false := by
        rw [platIsDart_true, t1', touches_false (by omega) (by omega)]
      refine Reach.step nd ?_
      rw [platStep_of_lt w' (by omega)]
      exact walk h (Nat.succ_ne_self _) hy
  · rcases four_cases k with rfl | rfl | rfl | rfl
    · exact walk h (show l' + 1 ≠ m + 1 by omega) hy
    · exact walk h h2 hy
    · exact walk h h2 hy
    · exact walk h (show l' + 1 ≠ m + 1 by omega) hy

/-! ### Two far letters at a place of a word -/

section Words

variable (u v : List (Fin (2 * n - 1) × Bool)) (x y : Fin (2 * n - 1) × Bool)

/-- If the letter `y` crosses positions at least two to the right of those of the letter `x`, that
is `x.1 + 2 ≤ y.1`, then the words `u ++ x :: y :: v` and `u ++ y :: x :: v` are in the relation
`IsSwap` at the level `u.length`, for the positions `x.1` and `y.1`. -/
theorem isSwap_append (hfar : x.1.val + 2 ≤ y.1.val) :
    IsSwap (u ++ x :: y :: v) (u ++ y :: x :: v) u.length x.1.val y.1.val := by
  refine ⟨by simp, by simp, hfar, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_,
    fun l p h1 h2 => ?_⟩
  · rw [platTouches_append, if_neg (lt_irrefl _), Nat.sub_self, platTouches_cons_zero]
  · rw [platTouches_append, if_neg (by omega), Nat.add_sub_cancel_left, platTouches_cons_succ,
      platTouches_cons_zero]
  · rw [platTouches_append, if_neg (lt_irrefl _), Nat.sub_self, platTouches_cons_zero]
  · rw [platTouches_append, if_neg (by omega), Nat.add_sub_cancel_left, platTouches_cons_succ,
      platTouches_cons_zero]
  · rw [platTouches_append, platTouches_append]
    split_ifs with hl
    · rfl
    · obtain ⟨t, ht⟩ : ∃ t, l - u.length = t + 1 + 1 := ⟨l - u.length - 2, by omega⟩
      rw [ht, platTouches_cons_succ, platTouches_cons_succ, platTouches_cons_succ,
        platTouches_cons_succ]

/-- The entry of `u ++ x :: y :: v` at a level `l` is the entry of `u ++ y :: x :: v` at the level
obtained from `l` by exchanging the levels `u.length` and `u.length + 1`. -/
theorem getElem?_swap (l : ℕ) :
    (u ++ y :: x :: v)[if l = u.length then u.length + 1 else if l = u.length + 1 then u.length
      else l]? = (u ++ x :: y :: v)[l]? := by
  split_ifs with h1 h2
  · subst h1
    simp
  · subst h2
    simp
  · rcases Nat.lt_or_ge l u.length with hl | hl
    · rw [List.getElem?_append_left hl, List.getElem?_append_left hl]
    · rw [List.getElem?_append_right hl, List.getElem?_append_right hl]
      obtain ⟨t, ht⟩ : ∃ t, l - u.length = t + 1 + 1 := ⟨l - u.length - 2, by omega⟩
      rw [ht]
      simp

/-- The plat closures of a word and of the word with two far neighbouring letters exchanged are
isomorphic diagram codes: the two crossings are exchanged and every end of a crossing keeps its
number. -/
theorem iso_swap (hfar : x.1.val + 2 ≤ y.1.val) :
    (platClosure n (u ++ x :: y :: v)).Iso (platClosure n (u ++ y :: x :: v)) := by
  have hs := isSwap_append u v x y hfar
  have hlen : (u ++ x :: y :: v).length = (u ++ y :: x :: v).length := hs.1
  have hlt : u.length + 1 < (u ++ x :: y :: v).length := hs.2.1
  -- the exchange of the two crossings
  let e : Fin (u ++ x :: y :: v).length ≃ Fin (u ++ y :: x :: v).length :=
    (Equiv.swap (⟨u.length, by omega⟩ : Fin (u ++ x :: y :: v).length) ⟨u.length + 1, hlt⟩).trans
      (finCongr hlen)
  have he : ∀ c : Fin (u ++ x :: y :: v).length, (e c).val =
      if c.val = u.length then u.length + 1 else if c.val = u.length + 1 then u.length
        else c.val := by
    intro c
    change (Equiv.swap (⟨u.length, by omega⟩ : Fin (u ++ x :: y :: v).length)
      ⟨u.length + 1, hlt⟩ c).val = _
    rw [Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  -- the letters go with their crossings
  have hget : ∀ c : Fin (u ++ x :: y :: v).length,
      (u ++ y :: x :: v).get (e c) = (u ++ x :: y :: v).get c := by
    intro c
    have h1 := getElem?_swap u v x y c.val
    rw [← he c, List.getElem?_eq_getElem (e c).isLt, List.getElem?_eq_getElem c.isLt] at h1
    exact Option.some.inj h1
  have hcase : ∀ c : Fin (u ++ x :: y :: v).length,
      (c.val = u.length ∧ ((u ++ x :: y :: v).get c).1.val = x.1.val ∧
          (e c).val = u.length + 1) ∨
        (c.val = u.length + 1 ∧ ((u ++ x :: y :: v).get c).1.val = y.1.val ∧
          (e c).val = u.length) ∨
        (c.val ≠ u.length ∧ c.val ≠ u.length + 1 ∧ (e c).val = c.val) := by
    intro c
    have h0 : (u ++ x :: y :: v)[c.val]? = some ((u ++ x :: y :: v).get c) :=
      List.getElem?_eq_getElem c.isLt
    by_cases h1 : c.val = u.length
    · refine Or.inl ⟨h1, ?_, by rw [he, if_pos h1]⟩
      rw [h1] at h0
      have h2 : (u ++ x :: y :: v)[u.length]? = some x := by simp
      rw [h2] at h0
      rw [← Option.some.inj h0]
    · by_cases h2 : c.val = u.length + 1
      · refine Or.inr (Or.inl ⟨h2, ?_, by rw [he, if_neg h1, if_pos h2]⟩)
        rw [h2] at h0
        have h3 : (u ++ x :: y :: v)[u.length + 1]? = some y := by simp
        rw [h3] at h0
        rw [← Option.some.inj h0]
      · exact Or.inr (Or.inr ⟨h1, h2, by rw [he, if_neg h1, if_neg h2]⟩)
  -- the components without crossings
  have hloops : (platClosure n (u ++ x :: y :: v)).loops =
      (platClosure n (u ++ y :: x :: v)).loops := by
    have hall : ∀ f : Fin (2 * n - 1) × Bool → Bool,
        (u ++ x :: y :: v).all f = (u ++ y :: x :: v).all f := by
      intro f
      simp only [List.all_append, List.all_cons]
      rw [Bool.and_left_comm (f x) (f y)]
    simp only [platClosure, hall]
  -- the arcs
  have hedge : ∀ (c : Fin (u ++ x :: y :: v).length) (k : ZMod 4),
      (platClosure n (u ++ y :: x :: v)).edge (e c, k) =
        (e ((platClosure n (u ++ x :: y :: v)).edge (c, k)).1,
          ((platClosure n (u ++ x :: y :: v)).edge (c, k)).2) := by
    intro c k
    obtain ⟨d₂, hr', hd⟩ : ∃ d₂ : Fin (u ++ x :: y :: v).length × ZMod 4,
        Reach (u ++ x :: y :: v) (platFlip (dartAt c.val ((u ++ x :: y :: v).get c).1.val k))
          (dartAt d₂.1.val ((u ++ x :: y :: v).get d₂.1).1.val d₂.2) ∧
        (platClosure n (u ++ x :: y :: v)).edge (c, k) = d₂ :=
      ⟨(platClosure n (u ++ x :: y :: v)).edge (c, k), reach_edge (u ++ x :: y :: v) (c, k), rfl⟩
    have h1 := start hs (hcase c) k hr'
    rw [shift_dartAt (hcase d₂.1)] at h1
    have h2 : Reach (u ++ y :: x :: v) (platFlip (platDart (u ++ y :: x :: v) (e c, k)))
        (platDart (u ++ y :: x :: v) (e d₂.1, d₂.2)) := by
      change Reach (u ++ y :: x :: v)
        (platFlip (dartAt (e c).val ((u ++ y :: x :: v).get (e c)).1.val k))
        (dartAt (e d₂.1).val ((u ++ y :: x :: v).get (e d₂.1)).1.val d₂.2)
      rw [hget, hget]
      exact h1
    subst hd
    exact edge_eq_of_reach h2
  -- the overcrossing strands
  have hover : ∀ (c : Fin (u ++ x :: y :: v).length) (k : ZMod 4),
      (platClosure n (u ++ y :: x :: v)).isOver (e c, k) =
        (platClosure n (u ++ x :: y :: v)).isOver (c, k) := by
    intro c k
    change (decide (k = 1 ∨ k = 3) == ((u ++ y :: x :: v).get (e c)).2) =
      (decide (k = 1 ∨ k = 3) == ((u ++ x :: y :: v).get c).2)
    rw [hget]
  exact ⟨hloops, e, fun _ => 0, fun c k => by simp only [add_zero]; exact hedge c k,
    fun c k => by simp only [add_zero]; exact hover c k⟩

end Words

end Braid.PlatModel.Comm

namespace Braid

/-- **Far commutation.** Let the letters `(i, a)` and `(j, b)` of a braid word on `2n` strands
stand next to each other, at any place of the word, and let them cross disjoint pairs of
positions, `i + 2 ≤ j`. Exchanging them does not change the plat closure: the diagram codes of
the two words are isomorphic, by the exchange of the two crossings. -/
theorem platClosure_iso_comm {n : ℕ} (u v : List (Fin (2 * n - 1) × Bool))
    (i j : Fin (2 * n - 1)) (a b : Bool) (hij : i.val + 2 ≤ j.val) :
    (platClosure n (u ++ (i, a) :: (j, b) :: v)).Iso
      (platClosure n (u ++ (j, b) :: (i, a) :: v)) :=
  PlatModel.Comm.iso_swap u v (i, a) (j, b) hij

end Braid
