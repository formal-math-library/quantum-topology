/-
The strip of squares of a gadget on a lower circle of a code.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons

/-!
# A strip of squares between two strands of one circle

On a lower circle `c` of a code two strands of the same direction bound a strip of squares, which
ends at both sides in the region of the basepoint.  Numbering the crossings of `c` from the first
point `u₀` of the right strand, the right strand has the crossings `0, …, N` and the left one
`k, …, k + N`, and `i` and `k + i` are the ends of the rung `i`.  The jump of a domain along `c`
changes only at the two points of its generators on `c`, and adding squares of the strip to a
domain moves these points from one strand to the other.

This is the local picture at a crossing in the proof of the exact triangle of a resolution; see
Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 4.

## Main results

* `FloerAnalysis.Gadget.jump_eq`: the jumps of a domain along the circle.
* `FloerAnalysis.Gadget.add_interval_mem`: moving a domain across squares of the strip.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap cornerSum endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ) (o : Fin m × ZMod 4)

/-- The dart along the circle at its crossing with number `i`, counted from the dart `o`. -/
def pos (i : ℕ) : Fin m × ZMod 4 :=
  (codeMap hc).east^[i] o

/-- The crossing with number `i` on the circle. -/
def pt (i : ℕ) : Fin m :=
  (pos hc o i).1

/-- The corner at the crossing `i` that lies `j` quarter turns after the one of its dart. -/
def corner (i : ℕ) (j : ZMod 4) : Fin m × ZMod 4 :=
  (pt hc o i, (pos hc o i).2 + j)

/-- The four corners of the square `i` of the strip, between the rungs `i - 1` and `i`. -/
def square (k i : ℕ) : Finset (Fin m × ZMod 4) :=
  {corner hc o i 2, corner hc o (i - 1) 3, corner hc o (k + (i - 1)) 0, corner hc o (k + i) 1}

/-- A strip of `N` squares on the circle through `o`, which has `L` crossings: the rung `i` joins
the crossings `i` and `k + i`, and beyond the first and the last rung lies the region of the
basepoint. -/
structure IsStrip (P : Finset (Fin m × ZMod 4)) (L k N : ℕ) : Prop where
  /-- The strands lie on a lower circle. -/
  colour : endColour o = false
  /-- After all crossings the circle closes. -/
  period : pos hc o L = o
  /-- The crossings before the circle closes are different. -/
  pt_inj : ∀ i j, i < L → j < L → pt hc o i = pt hc o j → i = j
  /-- There is a square. -/
  one_le : 1 ≤ N
  /-- The right strand ends before the left one begins. -/
  lt_left : N < k
  /-- The left strand ends before the right one begins. -/
  lt_right : k + N < L
  /-- The crossings `i` and `k + i` are joined by an upper arc across the strip. -/
  rung : ∀ i ≤ N, edge (corner hc o (k + i) 1) = corner hc o i 3
  /-- Before the first rung lies the region of the basepoint. -/
  top : corner hc o 0 2 ∈ P
  /-- After the last rung lies the region of the basepoint. -/
  bottom : corner hc o N 3 ∈ P
  /-- The squares avoid the basepoint. -/
  off : ∀ i, 1 ≤ i → i ≤ N → ∀ d ∈ square hc o k i, d ∉ P

/-- The non-negative domains of index one, whose count is the coefficient of the differential. -/
def indexOne (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    Set (Fin m × ZMod 4 → ℤ) :=
  {D | IsDomain edge P D x y ∧ (∀ d, 0 ≤ D d) ∧
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D = 4}

/-- The jump of a function on corners across the arc that ends at the crossing `i`. -/
def jump (D : Fin m × ZMod 4 → ℤ) (i : ℕ) : ℤ :=
  D (corner hc o i 1) - D (corner hc o i 2)

/-- The value in the square `i`, read at the end of its right side. -/
def squareVal (D : Fin m × ZMod 4 → ℤ) (i : ℕ) : ℤ :=
  D (corner hc o i 2)

/-- One at the crossing `a`, zero at the others. -/
def unit (a n : ℕ) : ℤ :=
  if n = a then 1 else 0

/-- The unit between the numbers `lo` and `hi`. -/
def between (lo hi i : ℕ) : ℤ :=
  if lo < i ∧ i ≤ hi then 1 else 0

open scoped Classical in
/-- The function that is one on the squares `lo + 1, …, hi` and zero elsewhere. -/
noncomputable def interval (k lo hi : ℕ) (d : Fin m × ZMod 4) : ℤ :=
  if ∃ i, lo < i ∧ i ≤ hi ∧ d ∈ square hc o k i then 1 else 0

/-! ### The circle -/

theorem pos_succ (i : ℕ) :
    pos hc o (i + 1) = ((edge (pos hc o i)).1, (edge (pos hc o i)).2 + 2) := by
  rw [pos, iterate_succ_apply', CodeDarts.codeMap_east]
  rfl

theorem colour_pos (i : ℕ) : endColour (pos hc o i) = endColour o :=
  (CodeDarts.circ_east_iterate hc o i).2

theorem corner_zero (i : ℕ) : corner hc o i 0 = pos hc o i :=
  Prod.ext rfl (add_zero _)

theorem faceNext_corner_zero (i : ℕ) :
    faceNext edge (corner hc o i 0) = corner hc o (i + 1) 1 := by
  rw [corner_zero]
  refine Prod.ext ?_ ?_
  · simp [faceNext, corner, pt, pos_succ]
  · simp only [faceNext, corner, pos_succ]
    have : ∀ l : ZMod 4, l - 1 = l + 2 + 1 := by decide
    exact this _

theorem faceNext_corner_two (i : ℕ) :
    faceNext edge (corner hc o (i + 1) 2) = corner hc o i 3 := by
  have h : corner hc o (i + 1) 2 = edge (pos hc o i) := by
    refine Prod.ext ?_ ?_
    · simp [corner, pt, pos_succ]
    · simp only [corner, pos_succ]
      have : ∀ l : ZMod 4, l + 2 + 2 = l := by decide
      exact this _
  rw [h, faceNext, hc.edge_edge]
  refine Prod.ext rfl ?_
  have : ∀ l : ZMod 4, l - 1 = l + 3 := by decide
  exact this _

variable {hc o} {L k N : ℕ}

theorem IsStrip.pos_add_period (h : IsStrip hc o P L k N) (i : ℕ) :
    pos hc o (i + L) = pos hc o i := by
  rw [pos, iterate_add_apply]
  exact congrArg _ h.period

theorem IsStrip.pt_mod (h : IsStrip hc o P L k N) (i : ℕ) : pt hc o i = pt hc o (i % L) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i L with hi | hi
    · rw [Nat.mod_eq_of_lt hi]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm L j, pt, h.pos_add_period, Nat.add_mod_right]
      exact ih j (by have := h.lt_right; omega)

theorem IsStrip.pt_eq_iff (h : IsStrip hc o P L k N) {i j : ℕ} (hi : i < L) (hj : j < L) :
    pt hc o i = pt hc o j ↔ i = j :=
  ⟨h.pt_inj i j hi hj, fun e => by rw [e]⟩

theorem IsStrip.pos_pos (h : IsStrip hc o P L k N) : 0 < L := by
  have := h.lt_right
  omega

/-- Every crossing on the circle has a number below `L`. -/
theorem IsStrip.exists_pt_eq (h : IsStrip hc o P L k N) {p : Fin m}
    (hp : circ (p, false) = circ (o.1, false)) : ∃ i, i < L ∧ pt hc o i = p := by
  obtain ⟨n, hn⟩ := hc.exists_iterate o p (by rw [h.colour]; exact hp)
  refine ⟨n % L, Nat.mod_lt _ h.pos_pos, ?_⟩
  rw [← h.pt_mod, pt, pos,
    show ((codeMap hc).east : _ → _) = fun e => ((edge e).1, (edge e).2 + 2) from
      funext (CodeDarts.codeMap_east hc)]
  exact hn

theorem IsStrip.circ_pt (h : IsStrip hc o P L k N) (i : ℕ) :
    circ (pt hc o i, false) = circ (o.1, false) := by
  have e := (CodeDarts.circ_east_iterate hc o i).1
  rwa [h.colour] at e

/-- The two rung ends lie on one upper circle. -/
theorem IsStrip.circ_rung (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N) :
    circ (pt hc o (k + i), true) = circ (pt hc o i, true) := by
  have hcol : endColour (corner hc o (k + i) 1) = true := by
    have e : endColour ((codeMap hc).rot (pos hc o (k + i))) = !endColour (pos hc o (k + i)) :=
      (codeMap hc).colour_rot _
    rw [colour_pos, h.colour] at e
    exact e
  have e := hc.circ_edge (corner hc o (k + i) 1)
  rw [hcol, h.rung i hi] at e
  exact e.symm

variable {D : Fin m × ZMod 4 → ℤ} (hD : ∀ d, D (faceNext edge d) = D d)

include hD in
theorem apply_corner_zero (i : ℕ) : D (corner hc o i 0) = D (corner hc o (i + 1) 1) := by
  rw [← faceNext_corner_zero, hD]

include hD in
theorem apply_corner_three (i : ℕ) : D (corner hc o i 3) = D (corner hc o (i + 1) 2) := by
  rw [← faceNext_corner_two, hD]

include hD in
/-- The quadrant after the end of a rung is the square. -/
theorem IsStrip.apply_left (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N + 1) :
    D (corner hc o (k + i) 1) = squareVal hc o D i := by
  rcases eq_or_lt_of_le hi with rfl | hi
  · rw [squareVal, ← apply_corner_three hD, show k + (N + 1) = k + N + 1 from rfl,
      ← apply_corner_zero hD, ← hD (corner hc o N 3)]
    congr 1
    rw [faceNext, ← h.rung N le_rfl, hc.edge_edge]
    refine Prod.ext rfl ?_
    have : ∀ l : ZMod 4, l + 0 = l + 1 - 1 := by decide
    exact this _
  · rw [← hD (corner hc o (k + i) 1), faceNext, h.rung i (Nat.lt_succ_iff.1 hi)]
    simp only [squareVal, corner]
    congr 2
    have : ∀ l : ZMod 4, l + 3 - 1 = l + 2 := by decide
    exact this _

include hD in
theorem IsStrip.jump_left (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N + 1) :
    jump hc o D (k + i) = squareVal hc o D i - D (corner hc o (k + i) 2) := by
  rw [jump, h.apply_left hD hi]

theorem jump_right (i : ℕ) :
    jump hc o D i = D (corner hc o i 1) - squareVal hc o D i :=
  rfl

theorem IsStrip.jump_period (h : IsStrip hc o P L k N) : jump hc o D L = jump hc o D 0 := by
  simp only [jump, corner, pt, h.period]
  rfl

theorem IsStrip.squareVal_zero (h : IsStrip hc o P L k N) (hP : ∀ d ∈ P, D d = 0) :
    squareVal hc o D 0 = 0 :=
  hP _ h.top

include hD in
theorem IsStrip.squareVal_last (h : IsStrip hc o P L k N) (hP : ∀ d ∈ P, D d = 0) :
    squareVal hc o D (N + 1) = 0 := by
  rw [squareVal, ← apply_corner_three hD]
  exact hP _ h.bottom

include hD in
/-- The sum at a crossing of the right strand. -/
theorem cornerSum_pt (i : ℕ) :
    cornerSum D (pt hc o i) = jump hc o D i + jump hc o D (i + 1) +
      2 * squareVal hc o D i + 2 * squareVal hc o D (i + 1) := by
  have hsum : ∀ (G : ZMod 4 → ℤ) (j : ZMod 4),
      ∑ l, G l = G (j + 0) + G (j + 1) + G (j + 2) + G (j + 3) := by
    intro G j
    rw [← Equiv.sum_comp (Equiv.addLeft j) G]
    exact Fin.sum_univ_four fun l : ZMod 4 => G (j + l)
  rw [cornerSum, ← CodeDarts.sum_zmod_four (fun l => D (pt hc o i, l)),
    hsum (fun l => D (pt hc o i, l)) (pos hc o i).2, jump, jump, squareVal,
    squareVal, ← apply_corner_zero hD, ← apply_corner_three hD]
  simp only [corner]
  ring

include hD in
/-- The sum at a crossing of the left strand. -/
theorem IsStrip.cornerSum_left (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N) :
    cornerSum D (pt hc o (k + i)) = 2 * squareVal hc o D i + 2 * squareVal hc o D (i + 1) -
      jump hc o D (k + i) - jump hc o D (k + i + 1) := by
  have e1 := h.apply_left hD (show i ≤ N + 1 by omega)
  have e2 := h.apply_left hD (show i + 1 ≤ N + 1 by omega)
  rw [cornerSum_pt hD (k + i), jump, jump, show k + i + 1 = k + (i + 1) from rfl]
  simp only [squareVal] at e1 e2 ⊢
  linarith

/-! ### The jumps of a domain -/

variable {x y : Finset (Fin m)}

/-- The crossing `a` is the point on the circle of the generator `x`. -/
def IsAt (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (L : ℕ) (x : Finset (Fin m))
    (a : ℕ) : Prop :=
  a < L ∧ ∀ i < L, pt hc o i ∈ x ↔ i = a

theorem IsAt.unique {a a' : ℕ} (ha : IsAt hc o L x a) (ha' : IsAt hc o L x a') : a = a' :=
  (ha'.2 a ha.1).1 ((ha.2 a ha.1).2 rfl)

/-- A generator has one point on the circle. -/
theorem IsStrip.exists_isAt (h : IsStrip hc o P L k N) (hx : IsGenerator circ x) :
    ∃ a, IsAt hc o L x a := by
  obtain ⟨p, hp⟩ := card_eq_one.1 (hx false (circ (o.1, false)))
  obtain ⟨hpx, hpc⟩ := mem_filter.1 (hp.symm ▸ mem_singleton_self p)
  obtain ⟨a, ha, rfl⟩ := h.exists_pt_eq hpc
  refine ⟨a, ha, fun i hi => ⟨fun hix => ?_, fun e => e ▸ hpx⟩⟩
  have : pt hc o i ∈ ({pt hc o a} : Finset (Fin m)) := hp ▸ mem_filter.2 ⟨hix, h.circ_pt i⟩
  exact h.pt_inj i a hi ha (mem_singleton.1 this)

include hD in
/-- The equation of a domain at a crossing of the circle. -/
theorem IsStrip.jump_sub_jump (h : IsStrip hc o P L k N) (hdom : IsDomain edge P D x y) (i : ℕ) :
    jump hc o D i - jump hc o D (i + 1) =
      (if pt hc o i ∈ y then 1 else 0) - (if pt hc o i ∈ x then 1 else 0) := by
  rw [← hdom.2.2 (pt hc o i), jump, jump, ← apply_corner_zero hD, ← apply_corner_three hD]
  have hj : endColour (pos hc o i) = false := (colour_pos hc o i).trans h.colour
  simp only [endColour, decide_eq_false_iff_not] at hj
  simp only [corner]
  generalize (pos hc o i).2 = j at hj
  have h4 : ∀ j : ZMod 4, ¬ (j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  rcases h4 j hj with rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
      show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl] <;> ring

include hD in
/-- **The jumps along the circle**: they differ from the first one by the arc between the two
points of the generators. -/
theorem IsStrip.jump_eq (h : IsStrip hc o P L k N) (hdom : IsDomain edge P D x y) {a b : ℕ}
    (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ L) :
    jump hc o D i = jump hc o D 1 + (if 1 ≤ a ∧ a < i then 1 else 0) -
      (if 1 ≤ b ∧ b < i then 1 else 0) := by
  induction i, h1 using Nat.le_induction with
  | base => split_ifs <;> omega
  | succ i h1 ih =>
    have e := h.jump_sub_jump hD hdom i
    rw [ih (by omega)] at e
    simp only [ha.2 i (by omega), hb.2 i (by omega)] at e
    split_ifs at e ⊢ <;> omega

/-! ### Moving a domain across squares -/

theorem mem_square_iff {i : ℕ} {d : Fin m × ZMod 4} :
    d ∈ square hc o k i ↔ d = corner hc o i 2 ∨ d = corner hc o (i - 1) 3 ∨
      d = corner hc o (k + (i - 1)) 0 ∨ d = corner hc o (k + i) 1 := by
  simp [square]

include hD in
/-- A function that is constant on regions has one value on a square. -/
theorem IsStrip.apply_square (h : IsStrip hc o P L k N) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ N)
    {d : Fin m × ZMod 4} (hd : d ∈ square hc o k i) : D d = squareVal hc o D i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rcases mem_square_iff.1 hd with rfl | rfl | rfl | rfl
  · rfl
  · exact apply_corner_three hD j
  · rw [Nat.add_sub_cancel, apply_corner_zero hD, show k + j + 1 = k + (j + 1) from rfl]
    exact h.apply_left hD (by omega)
  · exact h.apply_left hD (by omega)

/-- Going round a square. -/
theorem IsStrip.faceNext_square (h : IsStrip hc o P L k N) {i : ℕ} (hi : i + 1 ≤ N) :
    faceNext edge (corner hc o (i + 1) 2) = corner hc o i 3 ∧
      faceNext edge (corner hc o i 3) = corner hc o (k + i) 0 ∧
      faceNext edge (corner hc o (k + i) 0) = corner hc o (k + (i + 1)) 1 ∧
      faceNext edge (corner hc o (k + (i + 1)) 1) = corner hc o (i + 1) 2 := by
  refine ⟨faceNext_corner_two hc o i, ?_, faceNext_corner_zero hc o _, ?_⟩
  · rw [faceNext, ← h.rung i (by omega), hc.edge_edge]
    refine Prod.ext rfl ?_
    have : ∀ l : ZMod 4, l + 1 - 1 = l + 0 := by decide
    exact this _
  · rw [faceNext, h.rung (i + 1) hi]
    refine Prod.ext rfl ?_
    have : ∀ l : ZMod 4, l + 3 - 1 = l + 2 := by decide
    exact this _

theorem IsStrip.mem_square_faceNext (h : IsStrip hc o P L k N) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ N)
    (d : Fin m × ZMod 4) : faceNext edge d ∈ square hc o k i ↔ d ∈ square hc o k i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨e1, e2, e3, e4⟩ := h.faceNext_square hi
  have hinj := faceNext_injective hc.edge_edge
  simp only [mem_square_iff, Nat.add_sub_cancel]
  constructor
  · rintro (e | e | e | e)
    · exact Or.inr (Or.inr (Or.inr (hinj (e.trans e4.symm))))
    · exact Or.inl (hinj (e.trans e1.symm))
    · exact Or.inr (Or.inl (hinj (e.trans e2.symm)))
    · exact Or.inr (Or.inr (Or.inl (hinj (e.trans e3.symm))))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Or.inr (Or.inl e1), Or.inr (Or.inr (Or.inl e2)), Or.inr (Or.inr (Or.inr e3)),
      Or.inl e4]

theorem IsStrip.interval_faceNext (h : IsStrip hc o P L k N) {lo hi : ℕ} (hhi : hi ≤ N)
    (d : Fin m × ZMod 4) :
    interval hc o k lo hi (faceNext edge d) = interval hc o k lo hi d := by
  classical
  refine if_congr (exists_congr fun i => and_congr_right fun h1 => and_congr_right fun h2 => ?_)
    rfl rfl
  exact h.mem_square_faceNext (by omega) (by omega) d

/-- A corner of the strip off both strands is in no square. -/
theorem IsStrip.interval_of_ne (h : IsStrip hc o P L k N) {lo hi : ℕ} (hhi : hi ≤ N) {p : Fin m}
    (hp : ∀ i < L, pt hc o i ≠ p) (j : ZMod 4) : interval hc o k lo hi (p, j) = 0 := by
  refine if_neg ?_
  rintro ⟨i, h1, h2, hd⟩
  have := h.lt_left
  have := h.lt_right
  rcases mem_square_iff.1 hd with e | e | e | e <;>
    exact hp _ (by omega) (congrArg Prod.fst e).symm

theorem IsStrip.corner_inj (h : IsStrip hc o P L k N) {i i' : ℕ} {j j' : ZMod 4} (hi : i < L)
    (hi' : i' < L) : corner hc o i j = corner hc o i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro e
    obtain rfl := h.pt_inj i i' hi hi' (by simpa [corner] using congrArg Prod.fst e)
    exact ⟨rfl, by simpa [corner] using e⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The values of an interval of squares at the crossings of the circle. -/
theorem IsStrip.interval_corner (h : IsStrip hc o P L k N) {lo hi : ℕ} (hhi : hi ≤ N) {n : ℕ}
    (hn : n < L) :
    interval hc o k lo hi (corner hc o n 2) = between lo hi n ∧
      interval hc o k lo hi (corner hc o n 3) = between lo hi (n + 1) ∧
      interval hc o k lo hi (corner hc o n 1) =
        (if k ≤ n then between lo hi (n - k) else 0) ∧
      interval hc o k lo hi (corner hc o n 0) =
        (if k ≤ n then between lo hi (n + 1 - k) else 0) := by
  have := h.lt_left
  have := h.lt_right
  have key : ∀ (i : ℕ) (j : ZMod 4), lo < i → i ≤ hi →
      (corner hc o n j ∈ square hc o k i ↔
        (n = i ∧ j = 2) ∨ (n + 1 = i ∧ j = 3) ∨ (n + 1 = k + i ∧ j = 0) ∨
          (n = k + i ∧ j = 1)) := by
    intro i j h1 h2
    rw [mem_square_iff, h.corner_inj hn (by omega), h.corner_inj hn (by omega),
      h.corner_inj hn (by omega), h.corner_inj hn (by omega)]
    constructor <;> rintro (⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩)
    all_goals
      first
        | exact Or.inl ⟨by omega, rfl⟩
        | exact Or.inr (Or.inl ⟨by omega, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
  classical
  simp only [interval, between, ← ite_and]
  refine ⟨if_congr ⟨?_, ?_⟩ rfl rfl, if_congr ⟨?_, ?_⟩ rfl rfl, if_congr ⟨?_, ?_⟩ rfl rfl,
    if_congr ⟨?_, ?_⟩ rfl rfl⟩
  · rintro ⟨i, h1, h2, hd⟩
    rcases (key i 2 h1 h2).1 hd with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · omega
    all_goals exact absurd e (by decide)
  · rintro ⟨h1, h2⟩
    exact ⟨n, h1, h2, (key n 2 h1 h2).2 (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨i, h1, h2, hd⟩
    rcases (key i 3 h1 h2).1 hd with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e (by decide)
    · omega
    all_goals exact absurd e (by decide)
  · rintro ⟨h1, h2⟩
    exact ⟨n + 1, h1, h2, (key _ 3 h1 h2).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rintro ⟨i, h1, h2, hd⟩
    rcases (key i 1 h1 h2).1 hd with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    iterate 3 exact absurd e (by decide)
    omega
  · rintro ⟨h0, h1, h2⟩
    exact ⟨n - k, h1, h2, (key _ 1 h1 h2).2 (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))⟩
  · rintro ⟨i, h1, h2, hd⟩
    rcases (key i 0 h1 h2).1 hd with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
    iterate 2 exact absurd e (by decide)
    · omega
    · exact absurd e (by decide)
  · rintro ⟨h0, h1, h2⟩
    exact ⟨n + 1 - k, h1, h2,
      (key _ 0 h1 h2).2 (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))⟩

/-- The boundary of an interval of squares along the circle. -/
def endsDefect (k lo hi n : ℕ) : ℤ :=
  unit lo n - unit hi n + unit (k + hi) n - unit (k + lo) n

/-- The sum at a crossing of an interval of squares. -/
def endsSum (k lo hi n : ℕ) : ℤ :=
  between lo hi n + between lo hi (n + 1) +
    (if k ≤ n then between lo hi (n - k) else 0) +
    (if k ≤ n then between lo hi (n + 1 - k) else 0)

theorem IsStrip.cornerSum_interval (h : IsStrip hc o P L k N) {lo hi : ℕ} (hhi : hi ≤ N) {n : ℕ}
    (hn : n < L) : cornerSum (interval hc o k lo hi) (pt hc o n) = endsSum k lo hi n := by
  obtain ⟨e2, e3, e1, e0⟩ := h.interval_corner (lo := lo) hhi hn
  have hface := h.interval_faceNext (lo := lo) hhi
  rw [cornerSum_pt hface, jump, jump, squareVal, squareVal, ← apply_corner_zero hface,
    ← apply_corner_three hface, e0, e1, e2, e3, endsSum]
  ring

/-- The interval changes the equation at the circle by its boundary. -/
theorem IsStrip.interval_defect (h : IsStrip hc o P L k N) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi ≤ N) {n : ℕ} (hn : n < L) :
    jump hc o (interval hc o k lo hi) n - jump hc o (interval hc o k lo hi) (n + 1) =
      endsDefect k lo hi n := by
  have := h.lt_left
  obtain ⟨e2, e3, e1, e0⟩ := h.interval_corner (lo := lo) hhi hn
  have hface := h.interval_faceNext (lo := lo) hhi
  rw [jump, jump, ← apply_corner_zero hface, ← apply_corner_three hface, e0, e1, e2, e3,
    endsDefect]
  simp only [between, unit]
  split_ifs <;> omega

/-- The corners of a square are no corners of bigons. -/
theorem IsStrip.interval_bigon (h : IsStrip hc o P L k N) {lo hi : ℕ} (hhi : hi ≤ N)
    {d : Fin m × ZMod 4} (hd : faceNext edge (faceNext edge d) = d) :
    interval hc o k lo hi d = 0 := by
  refine if_neg ?_
  rintro ⟨i, h1, h2, hmem⟩
  have := h.lt_left
  have := h.lt_right
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  obtain ⟨e1, e2, e3, e4⟩ := h.faceNext_square (show j + 1 ≤ N by omega)
  rcases mem_square_iff.1 hmem with rfl | rfl | rfl | rfl <;>
    (try simp only [Nat.add_sub_cancel] at hd)
  · rw [e1, e2, h.corner_inj (by omega) (by omega)] at hd
    exact absurd hd.2 (by decide)
  · rw [e2, e3, h.corner_inj (by omega) (by omega)] at hd
    exact absurd hd.2 (by decide)
  · rw [e3, e4, h.corner_inj (by omega) (by omega)] at hd
    exact absurd hd.2 (by decide)
  · rw [e4, e1, h.corner_inj (by omega) (by omega)] at hd
    exact absurd hd.2 (by decide)

theorem indexSum_eq (D : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D =
      (∑ d with faceNext edge (faceNext edge d) = d, D d) +
        (∑ p ∈ x, cornerSum D p) + ∑ p ∈ y, cornerSum D p := by
  classical
  have key : ∀ s : Finset (Fin m), ∑ d : Fin m × ZMod 4 with d.1 ∈ s, D d =
      ∑ p ∈ s, cornerSum D p := fun s => by
    rw [show ({d | d.1 ∈ s} : Finset (Fin m × ZMod 4)) = s ×ˢ univ by ext d; simp, sum_product]
    exact sum_congr rfl fun p _ => CodeDarts.sum_zmod_four fun j => D (p, j)
  rw [DartMap.indexSum, ← key x, ← key y]
  congr! 3 <;> ext d <;> simp [CodeDarts.codeMap_next]

/-- The generator with the point of the circle moved from `a` to `a'`. -/
def move (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (x : Finset (Fin m)) (a a' : ℕ) :
    Finset (Fin m) :=
  insert (pt hc o a') (x.erase (pt hc o a))

theorem IsStrip.isAt_move (h : IsStrip hc o P L k N) {a a' : ℕ} (ha : IsAt hc o L x a)
    (ha' : a' < L) : IsAt hc o L (move hc o x a a') a' := by
  refine ⟨ha', fun i hi => ?_⟩
  rw [move, mem_insert, mem_erase, h.pt_eq_iff hi ha', Ne, h.pt_eq_iff hi ha.1, ha.2 i hi]
  tauto

theorem move_move {a a' : ℕ} (ha : IsAt hc o L x a) (ha' : a' < L) :
    move hc o (move hc o x a a') a' a = x := by
  have hxa : pt hc o a ∈ x := (ha.2 a ha.1).2 rfl
  rcases eq_or_ne a a' with rfl | hne
  · simp [move, insert_erase hxa]
  · rw [move, move, erase_insert, insert_erase hxa]
    intro hmem
    exact hne ((ha.2 a' ha').1 (mem_of_mem_erase hmem)).symm

include hD in
/-- **Moving a domain across squares of the strip.**  Adding `s` times an interval of squares to
a domain of index one gives one for the moved generators, when the values stay zero or one, the
boundaries agree and the sums at the four points agree. -/
theorem IsStrip.add_interval_mem (h : IsStrip hc o P L k N) (hDm : D ∈ indexOne hc P x y)
    {a b a' b' lo hi : ℕ} (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) (ha' : a' < L)
    (hb' : b' < L) (hlo : lo ≤ hi) (hhi : hi ≤ N) {s : ℤ}
    (hval : ∀ i, lo < i → i ≤ hi → 0 ≤ squareVal hc o D i + s)
    (hends : ∀ n < L, unit b n - unit a n + s * endsDefect k lo hi n = unit b' n - unit a' n)
    (hsum : cornerSum D (pt hc o a') + cornerSum D (pt hc o b') +
        s * (endsSum k lo hi a' + endsSum k lo hi b') =
      cornerSum D (pt hc o a) + cornerSum D (pt hc o b)) :
    (D + s • interval hc o k lo hi) ∈
      indexOne hc P (move hc o x a a') (move hc o y b b') := by
  classical
  obtain ⟨hdom, hnn, h4⟩ := hDm
  have hface : ∀ d, (interval hc o k lo hi) (faceNext edge d) = (interval hc o k lo hi) d := h.interval_faceNext hhi
  have hoff : ∀ p : Fin m, (∀ i < L, pt hc o i ≠ p) →
      (p ∈ move hc o x a a' ↔ p ∈ x) ∧ (p ∈ move hc o y b b' ↔ p ∈ y) := fun p hp => by
    simp [move, Ne.symm (hp a ha.1), Ne.symm (hp a' ha'), Ne.symm (hp b hb.1),
      Ne.symm (hp b' hb')]
  refine ⟨⟨fun d => ?_, fun d hd => ?_, fun p => ?_⟩, fun d => ?_, ?_⟩
  · simp [hD d, hface d]
  · have : (interval hc o k lo hi) d = 0 := if_neg fun ⟨i, h1, h2, hmem⟩ => h.off i (by omega) (by omega) d hmem hd
    simp [hdom.2.1 d hd, this]
  · have hp := hdom.2.2 p
    by_cases hpc : ∃ n < L, pt hc o n = p
    · obtain ⟨n, hn, rfl⟩ := hpc
      have e1 := h.jump_sub_jump hD hdom n
      have e2 := h.interval_defect hlo hhi hn
      have hx' := (h.isAt_move ha ha').2 n hn
      have hy' := (h.isAt_move hb hb').2 n hn
      have hends' := hends n hn
      have hj : endColour (pos hc o n) = false := (colour_pos hc o n).trans h.colour
      simp only [endColour, decide_eq_false_iff_not] at hj
      rw [jump, jump, ← apply_corner_zero hD, ← apply_corner_three hD] at e1
      rw [jump, jump, ← apply_corner_zero hface, ← apply_corner_three hface] at e2
      simp only [unit] at hends'
      simp only [hx', hy', ha.2 n hn, hb.2 n hn] at hp e1 ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp e1 ⊢
      have h4' : ∀ j : ZMod 4, ¬ (j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
      have key : ∀ G : Fin m × ZMod 4 → ℤ, G (pt hc o n, 1) + G (pt hc o n, 3) -
          G (pt hc o n, 0) - G (pt hc o n, 2) =
          G (corner hc o n 1) - G (corner hc o n 2) -
            (G (corner hc o n 0) - G (corner hc o n 3)) := fun G => by
        simp only [corner]
        generalize (pos hc o n).2 = j at hj
        rcases h4' j hj with rfl | rfl <;>
          simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
            show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
            show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
            show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl] <;> ring
      have kD := key D
      have kI := key (interval hc o k lo hi)
      linear_combination kD + s * kI + e1 + s * e2 + hends'
    · push Not at hpc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h.interval_of_ne hhi hpc, mul_zero, add_zero, (hoff p hpc).1, (hoff p hpc).2]
      exact hp
  · by_cases hd : ∃ i, lo < i ∧ i ≤ hi ∧ d ∈ square hc o k i
    · obtain ⟨i, h1, h2, hmem⟩ := hd
      have e : (interval hc o k lo hi) d = 1 := if_pos ⟨i, h1, h2, hmem⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
        h.apply_square hD (show 1 ≤ i by omega) (show i ≤ N by omega) hmem]
      exact hval i h1 h2
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, interval, if_neg hd, mul_zero,
        add_zero]
      exact hnn d
  · have hbig : ∀ d, faceNext edge (faceNext edge d) = d → (interval hc o k lo hi) d = 0 := fun d hd =>
      h.interval_bigon hhi hd
    have hmoved : ∀ (z : Finset (Fin m)) (c c' : ℕ), IsAt hc o L z c → c' < L →
        ∑ p ∈ move hc o z c c', cornerSum (D + s • (interval hc o k lo hi)) p =
          ∑ p ∈ z, cornerSum D p - cornerSum D (pt hc o c) + cornerSum D (pt hc o c') +
            s * endsSum k lo hi c' := by
      intro z c c' hcz hc'
      have hzc : pt hc o c ∈ z := (hcz.2 c hcz.1).2 rfl
      have hnot : pt hc o c' ∉ z.erase (pt hc o c) := fun hm => by
        obtain rfl := (hcz.2 c' hc').1 (mem_of_mem_erase hm)
        exact notMem_erase _ _ hm
      have hadd : ∀ p, cornerSum (D + s • (interval hc o k lo hi)) p = cornerSum D p + s * cornerSum (interval hc o k lo hi) p := fun p => by
        simp [cornerSum]; ring
      rw [move, sum_insert hnot, hadd, h.cornerSum_interval hhi hc']
      have hrest : ∑ p ∈ z.erase (pt hc o c), cornerSum (D + s • (interval hc o k lo hi)) p =
          ∑ p ∈ z.erase (pt hc o c), cornerSum D p := by
        refine sum_congr rfl fun p hp => ?_
        have hpt : ∀ i < L, pt hc o i ≠ p := fun i hi e => by
          subst e
          obtain rfl := (hcz.2 i hi).1 (mem_of_mem_erase hp)
          exact notMem_erase _ _ hp
        have h0 : cornerSum (interval hc o k lo hi) p = 0 := by
          simp [cornerSum, h.interval_of_ne hhi hpt]
        rw [hadd, h0, mul_zero, add_zero]
      rw [hrest, sum_erase_eq_sub hzc]
      ring
    rw [indexSum_eq] at h4 ⊢
    have hb0 : ∑ d with faceNext edge (faceNext edge d) = d, (D + s • (interval hc o k lo hi)) d =
        ∑ d with faceNext edge (faceNext edge d) = d, D d := by
      refine sum_congr rfl fun d hd => ?_
      simp [hbig d (mem_filter.1 hd).2]
    rw [hb0, hmoved x a a' ha ha', hmoved y b b' hb hb']
    linarith

end FloerAnalysis.Gadget
