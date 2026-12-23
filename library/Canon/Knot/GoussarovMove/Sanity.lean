import Canon.Knot.GoussarovMove
import Canon.Braid.Pure
import Canon.Braid.Stabilisation
import Canon.Knot.FiniteType.Sanity
import Canon.Lemmas.Braid.BoxReplace
import Canon.Lemmas.Braid.Combing.Artin
import Canon.Lemmas.Braid.CommutatorClosure
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.Serpentine
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Knot.Isotopy
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Tests for the moves of Goussarov and Habiro

The words of the Brunnian tangles: their first values, their braids as iterated commutators of
clasps, purity, exponent sum, and their place in the lower central series of the pure braid
group; the tangle `B_1` is the braid of the Borromean rings and is not trivial; deleting any
strand of `B_n` leaves a trivial braid. The replacement of a part of a knot inside a region. A
real instance of the move `M_1`, on the serpentine closures of the word of `B_1` and of the
empty word: the move unknots a non-trivial knot; in it the knot runs down the first strand of the
box, up the second and down the third, and the move takes the reverses of two knots to each
other, but two knots in position are not in position once one of them alone is reversed. The move
`M_n` does not change the Vassiliev invariants of order at most `n`, which is one half of the
theorem of Goussarov and Habiro; hence no chain of moves `M_n` with `n ≥ 2` unknots the trefoil.
-/

namespace Knot

namespace GoussarovMoveSanity

open scoped Manifold commutatorElement

open Braid IsGoussarovMove

/-! ### The words of the Brunnian tangles -/

/-- The word of `B_0` is the clasp of two strands. -/
theorem brunnianWord_zero : brunnianWord 0 = [(0, true), (0, true)] := rfl

/-- The word of `B_1` is the commutator of the two clasps of three strands. -/
theorem brunnianWord_one :
    brunnianWord 1 = [(0, true), (0, true), (1, true), (1, true), (0, false), (0, false),
      (1, false), (1, false)] := rfl

/-- The word of `B_n` has `3 * 2 ^ (n + 1) - 4` letters. -/
theorem length_brunnianWord (n : ℕ) : (brunnianWord n).length + 4 = 3 * 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [brunnianWord, List.length_append, List.length_map, FreeGroup.invRev_length,
      List.length_cons, List.length_nil]
    rw [pow_succ]
    omega

/-- The braid of the word of `B_0` is the square of the generator. -/
theorem mk_brunnianWord_zero :
    BraidGroup.mk (0 + 2) (FreeGroup.mk (brunnianWord 0)) =
      BraidGroup.σ (0 : Fin (0 + 2 - 1)) ^ 2 := by
  have e : FreeGroup.mk (brunnianWord 0) = (FreeGroup.of (0 : Fin (0 + 2 - 1))) ^ 2 := rfl
  rw [e, map_pow, BraidGroup.mk_of]

/-- The tangle `B_0` differs from the trivial tangle `T_0` by a crossing change: when the second
crossing of the clasp is changed, the two crossings cancel and the braid is trivial. -/
theorem mk_crossingChange_brunnianWord_zero :
    brunnianWord 0 = [(0, true), (0, true)] ∧
      BraidGroup.mk (0 + 2) (FreeGroup.mk [((0 : Fin (0 + 2 - 1)), true), (0, false)]) = 1 := by
  refine ⟨rfl, ?_⟩
  have e : FreeGroup.mk [((0 : Fin (0 + 2 - 1)), true), (0, false)] =
      FreeGroup.of (0 : Fin (0 + 2 - 1)) * (FreeGroup.of (0 : Fin (0 + 2 - 1)))⁻¹ := rfl
  rw [e, mul_inv_cancel, map_one]

/-- The braid of the word of `B_{n+1}` is the commutator of the braid of the word of `B_n`, with
one straight strand added on the right, and of the clasp of the last two strands. -/
theorem mk_brunnianWord_succ (n : ℕ) :
    BraidGroup.mk (n + 1 + 2) (FreeGroup.mk (brunnianWord (n + 1))) =
      ⁅BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))),
        BraidGroup.σ (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)) ^ 2⁆ := by
  have hc : BraidGroup.mk (n + 1 + 2) (FreeGroup.mk ((brunnianWord n).map
      fun a => ((⟨a.1.val, by have := a.1.isLt; omega⟩ : Fin (n + 1 + 2 - 1)), a.2))) =
      BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))) := by
    have h : (BraidGroup.mk (n + 1 + 2)).comp (FreeGroup.map
        fun i : Fin (n + 2 - 1) => (⟨i.val, by have := i.isLt; omega⟩ : Fin (n + 1 + 2 - 1))) =
        (BraidGroup.inclSucc (n + 2)).comp (BraidGroup.mk (n + 2)) := by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of,
        BraidGroup.inclSucc_σ]
    have h2 := congrArg (fun φ => φ (FreeGroup.mk (brunnianWord n))) h
    simp only [MonoidHom.comp_apply, FreeGroup.map.mk] at h2
    exact h2
  have ha : FreeGroup.mk ([((⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)), true),
      (⟨n + 1, by omega⟩, true)]) = (FreeGroup.of (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1))) ^ 2 :=
    rfl
  simp only [brunnianWord]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
    ← FreeGroup.inv_mk, map_mul, map_mul, map_mul, map_inv, map_inv, hc, ha, map_pow,
    BraidGroup.mk_of, commutatorElement_def]

/-- The braid of the word of `B_1` is the commutator of the clasps of the first two and of the
last two of three strands. -/
theorem mk_brunnianWord_one :
    BraidGroup.mk (1 + 2) (FreeGroup.mk (brunnianWord 1)) =
      ⁅BraidGroup.σ (0 : Fin (1 + 2 - 1)) ^ 2, BraidGroup.σ (1 : Fin (1 + 2 - 1)) ^ 2⁆ := by
  have h := mk_brunnianWord_succ 0
  rw [mk_brunnianWord_zero, map_pow, BraidGroup.inclSucc_σ] at h
  exact h

/-- The tangle `B_1` is not trivial as a braid: the braid of its word is not the unit of the
braid group on three strands. -/
theorem mk_brunnianWord_one_ne_one :
    BraidGroup.mk (1 + 2) (FreeGroup.mk (brunnianWord 1)) ≠ 1 := by
  rw [mk_brunnianWord_one]
  exact BraidGroup.commutator_σ_sq_ne_one

/-- The tangle `B_1` is the braid `(σ 0 * (σ 1)⁻¹) ^ 3`, the braid whose closure is the link of
the Borromean rings. -/
theorem mk_brunnianWord_one_eq_pow :
    BraidGroup.mk (1 + 2) (FreeGroup.mk (brunnianWord 1)) =
      (BraidGroup.σ (0 : Fin (1 + 2 - 1)) * (BraidGroup.σ (1 : Fin (1 + 2 - 1)))⁻¹) ^ 3 := by
  rw [mk_brunnianWord_one]
  have h : BraidGroup.σ (0 : Fin (1 + 2 - 1)) * BraidGroup.σ (1 : Fin (1 + 2 - 1)) *
      BraidGroup.σ (0 : Fin (1 + 2 - 1)) = BraidGroup.σ (1 : Fin (1 + 2 - 1)) *
      BraidGroup.σ (0 : Fin (1 + 2 - 1)) * BraidGroup.σ (1 : Fin (1 + 2 - 1)) :=
    BraidGroup.σ_braid rfl
  generalize BraidGroup.σ (0 : Fin (1 + 2 - 1)) = a at h ⊢
  generalize BraidGroup.σ (1 : Fin (1 + 2 - 1)) = b at h ⊢
  have h1 : a * b * a⁻¹ = b⁻¹ * a * b := Combing.braid_conj h
  rw [commutatorElement_def, sq, sq, pow_succ, sq]
  calc a * a * (b * b) * (a * a)⁻¹ * (b * b)⁻¹
      = a * (a * b * a⁻¹) * (a * b * a⁻¹) * a⁻¹ * b⁻¹ * b⁻¹ := by group
    _ = a * (b⁻¹ * a * b) * (b⁻¹ * a * b) * a⁻¹ * b⁻¹ * b⁻¹ := by rw [h1]
    _ = a * b⁻¹ * a * (a * b * a⁻¹) * b⁻¹ * b⁻¹ := by group
    _ = a * b⁻¹ * a * (b⁻¹ * a * b) * b⁻¹ * b⁻¹ := by rw [h1]
    _ = a * b⁻¹ * (a * b⁻¹) * (a * b⁻¹) := by group

/-- The braid of the word of `B_n` is pure. -/
theorem mk_brunnianWord_mem (n : ℕ) :
    BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈ PureBraidGroup (n + 2) := by
  induction n with
  | zero =>
    rw [mk_brunnianWord_zero]
    exact PureBraidGroup.σ_sq_mem _
  | succ n ih =>
    rw [mk_brunnianWord_succ, commutatorElement_def]
    have h1 := PureBraidGroup.inclSucc_mem ih
    have h2 := PureBraidGroup.σ_sq_mem (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1))
    exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)

/-- The clasp `B_0` has exponent sum `2`. -/
theorem exponentSum_brunnianWord_zero :
    BraidGroup.exponentSum (0 + 2) (BraidGroup.mk (0 + 2) (FreeGroup.mk (brunnianWord 0))) =
      Multiplicative.ofAdd 2 := by
  rw [mk_brunnianWord_zero]
  simp
  rfl

/-- For `n ≥ 1` the braid of the word of `B_n` is a commutator, of exponent sum `0`. -/
theorem exponentSum_brunnianWord_succ (n : ℕ) :
    BraidGroup.exponentSum (n + 1 + 2)
      (BraidGroup.mk (n + 1 + 2) (FreeGroup.mk (brunnianWord (n + 1)))) = 1 := by
  rw [mk_brunnianWord_succ, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)

/-- The terms of the lower central series grow with the subgroup. -/
theorem lowerCentralSeries_mono {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) (n : ℕ) :
    H.lowerCentralSeries n ≤ K.lowerCentralSeries n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.commutator_mono ih h

/-- The braid of the word of `B_n` is an `n`-fold commutator of pure braids: it lies in the term
`γ_{n+1}` of the lower central series of the pure braid group on `n + 2` strands. -/
theorem mk_brunnianWord_mem_lowerCentralSeries (n : ℕ) :
    BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈
      (PureBraidGroup (n + 2)).lowerCentralSeries n := by
  induction n with
  | zero => exact mk_brunnianWord_mem 0
  | succ n ih =>
    rw [mk_brunnianWord_succ, Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_mem_commutator ?_ (PureBraidGroup.σ_sq_mem _)
    have h1 : BraidGroup.inclSucc (n + 2) (BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n))) ∈
        ((PureBraidGroup (n + 2)).lowerCentralSeries n).map (BraidGroup.inclSucc (n + 2)) :=
      Subgroup.mem_map_of_mem _ ih
    rw [Subgroup.map_lowerCentralSeries] at h1
    have h2 : (PureBraidGroup (n + 2)).map (BraidGroup.inclSucc (n + 2)) ≤
        PureBraidGroup (n + 1 + 2) := by
      rintro _ ⟨β, hβ, rfl⟩
      exact PureBraidGroup.inclSucc_mem hβ
    exact lowerCentralSeries_mono h2 n h1

/-! ### The tangles `B_n` are Brunnian -/

/-- The position of a strand below the crossing `σ i`: the strands at the positions `i` and
`i + 1` change places, the others stay. -/
def move (p i : ℕ) : ℕ :=
  if p = i then i + 1 else if p = i + 1 then i else p

/-- The position at the bottom of a braid word, with letters numbered by natural numbers, of the
strand that is at the position `p` at the top. -/
def endPosition (p : ℕ) (w : List (ℕ × Bool)) : ℕ :=
  w.foldl (fun q a => move q a.1) p

/-- The word obtained from a braid word, with letters numbered by natural numbers, by deleting
the strand that is at the position `p` at the top. A crossing of this strand with a neighbour is
dropped, and the strand moves to the position of the neighbour; every other crossing is kept, with
its number lowered by one when it lies on the right of the strand. -/
def deleteStrand : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | _, [] => []
  | p, (i, b) :: w =>
    if p = i ∨ p = i + 1 then deleteStrand (move p i) w
    else (if i < p then i else i - 1, b) :: deleteStrand p w

/-- A braid word with its letters numbered by natural numbers. -/
def natWord {m : ℕ} (w : List (Fin m × Bool)) : List (ℕ × Bool) :=
  w.map fun a => (a.1.val, a.2)

/-- In the word `σ 0 * σ 1` on three strands the first strand crosses the two others, which do not
cross each other; the two other strands each cross one strand besides the first. -/
theorem deleteStrand_example :
    deleteStrand 0 [(0, true), (1, true)] = [] ∧
      deleteStrand 1 [(0, true), (1, true)] = [(0, true)] ∧
      deleteStrand 2 [(0, true), (1, true)] = [(0, true)] := by
  decide

/-- A crossing takes a strand away and the same crossing takes it back. -/
theorem move_move (p i : ℕ) : move (move p i) i = p := by
  unfold move
  split_ifs <;> omega

/-- The braid of a word numbered by natural numbers is the braid of the word. -/
theorem lift_gen_natWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    FreeGroup.lift (Combing.gen m) (FreeGroup.mk (natWord w)) =
      BraidGroup.mk m (FreeGroup.mk w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e1 : FreeGroup.mk (natWord (a :: w)) =
        FreeGroup.mk [(a.1.val, a.2)] * FreeGroup.mk (natWord w) := rfl
    have e2 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    rw [e1, e2, map_mul, map_mul, ih]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · have e3 : FreeGroup.mk [(i.val, false)] = (FreeGroup.of i.val)⁻¹ := rfl
      have e4 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [e3, e4, map_inv, map_inv, FreeGroup.lift_apply_of, BraidGroup.mk_of, Combing.gen_val]
    · have e3 : FreeGroup.mk [(i.val, true)] = FreeGroup.of i.val := rfl
      have e4 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [e3, e4, FreeGroup.lift_apply_of, BraidGroup.mk_of, Combing.gen_val]

/-- The position of a strand at the bottom of a product of two words. -/
theorem endPosition_append (p : ℕ) (u v : List (ℕ × Bool)) :
    endPosition p (u ++ v) = endPosition (endPosition p u) v :=
  List.foldl_append

/-- Deleting a strand from a product of two words: in the second word the strand is deleted at
the position at which it leaves the first word. -/
theorem deleteStrand_append (p : ℕ) (u v : List (ℕ × Bool)) :
    deleteStrand p (u ++ v) = deleteStrand p u ++ deleteStrand (endPosition p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    by_cases h : p = i ∨ p = i + 1
    · simp only [List.cons_append, deleteStrand, if_pos h]
      rw [ih]
      rfl
    · simp only [List.cons_append, deleteStrand, if_neg h]
      rw [ih]
      have e : move p i = p := by
        unfold move
        split_ifs <;> omega
      have e' : endPosition p ((i, b) :: u) = endPosition p u := by
        show endPosition (move p i) u = _
        rw [e]
      rw [e']

/-- The inverse of a word takes every strand back to the position at which it started. -/
theorem endPosition_invRev (p : ℕ) (u : List (ℕ × Bool)) :
    endPosition (endPosition p u) (FreeGroup.invRev u) = p := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [FreeGroup.invRev_cons, endPosition_append]
    show endPosition (endPosition (endPosition (move p a.1) u) (FreeGroup.invRev u)) _ = p
    rw [ih]
    exact move_move p a.1

/-- Deleting a strand from the inverse of a word gives the inverse of the word with this strand
deleted. -/
theorem deleteStrand_invRev (p : ℕ) (u : List (ℕ × Bool)) :
    deleteStrand (endPosition p u) (FreeGroup.invRev u) = FreeGroup.invRev (deleteStrand p u) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    rw [FreeGroup.invRev_cons, deleteStrand_append]
    have e1 : endPosition p ((i, b) :: u) = endPosition (move p i) u := rfl
    rw [e1, ih, endPosition_invRev]
    by_cases h : p = i ∨ p = i + 1
    · have h' : move p i = i ∨ move p i = i + 1 := by
        unfold move
        split_ifs <;> omega
      have e2 : deleteStrand (move p i) (FreeGroup.invRev [(i, b)]) = [] := by
        show deleteStrand (move p i) [(i, !b)] = []
        simp only [deleteStrand, if_pos h']
      have e3 : deleteStrand p ((i, b) :: u) = deleteStrand (move p i) u := by
        simp only [deleteStrand, if_pos h]
      rw [e2, e3, List.append_nil]
    · have e : move p i = p := by
        unfold move
        split_ifs <;> omega
      have e2 : deleteStrand p (FreeGroup.invRev [(i, b)]) =
          [(if i < p then i else i - 1, !b)] := by
        show deleteStrand p [(i, !b)] = _
        simp only [deleteStrand, if_neg h]
      have e3 : deleteStrand p ((i, b) :: u) =
          (if i < p then i else i - 1, b) :: deleteStrand p u := by
        simp only [deleteStrand, if_neg h]
      rw [e, e2, e3, FreeGroup.invRev_cons]
      rfl

/-- Every letter of a word with a strand deleted comes from a letter of the word, with the same
number or with its number lowered by one. -/
theorem exists_le_of_mem_deleteStrand {p : ℕ} {w : List (ℕ × Bool)} {a : ℕ × Bool}
    (h : a ∈ deleteStrand p w) : ∃ a' ∈ w, a.1 ≤ a'.1 := by
  induction w generalizing p with
  | nil => simp [deleteStrand] at h
  | cons c w ih =>
    obtain ⟨i, b⟩ := c
    by_cases hp : p = i ∨ p = i + 1
    · simp only [deleteStrand, if_pos hp] at h
      obtain ⟨a', ha', hle⟩ := ih h
      exact ⟨a', List.mem_cons_of_mem _ ha', hle⟩
    · simp only [deleteStrand, if_neg hp] at h
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨(i, b), List.mem_cons_self, ?_⟩
        show (if i < p then i else i - 1) ≤ i
        split_ifs <;> omega
      · obtain ⟨a', ha', hle⟩ := ih h
        exact ⟨a', List.mem_cons_of_mem _ ha', hle⟩

/-- Deleting a strand from a clasp: the clasp disappears when the strand is one of its two
strands, and is kept otherwise. -/
theorem deleteStrand_clasp (p k : ℕ) (b : Bool) :
    deleteStrand p [(k, b), (k, b)] =
      if p = k ∨ p = k + 1 then []
      else [(if k < p then k else k - 1, b), (if k < p then k else k - 1, b)] := by
  by_cases h : p = k ∨ p = k + 1
  · have h' : move p k = k ∨ move p k = k + 1 := by
      unfold move
      split_ifs <;> omega
    simp only [deleteStrand, if_pos h, if_pos h']
  · simp only [deleteStrand, if_neg h]

/-- The braid on one more strand of a word whose letters are generators of the smaller braid
group is the braid of the word with a straight strand added. -/
theorem lift_gen_succ {m : ℕ} {w : List (ℕ × Bool)} (h : ∀ a ∈ w, a.1 < m - 1) :
    FreeGroup.lift (Combing.gen (m + 1)) (FreeGroup.mk w) =
      BraidGroup.inclSucc m (FreeGroup.lift (Combing.gen m) (FreeGroup.mk w)) := by
  induction w with
  | nil =>
    have e : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
    rw [e, map_one, map_one, map_one]
  | cons a w ih =>
    have e1 : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := rfl
    rw [e1, map_mul, map_mul, map_mul, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    congr 1
    have ha := h a List.mem_cons_self
    obtain ⟨i, b⟩ := a
    cases b
    · have e3 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [e3, map_inv, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        Combing.inclSucc_gen ha]
    · have e3 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [e3, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, Combing.inclSucc_gen ha]

/-- The word of `B_{n+1}`, numbered by natural numbers, is the commutator of the word of `B_n`
and of the clasp of the last two strands. -/
theorem natWord_brunnianWord_succ (n : ℕ) :
    natWord (brunnianWord (n + 1)) =
      natWord (brunnianWord n) ++ [(n + 1, true), (n + 1, true)] ++
        FreeGroup.invRev (natWord (brunnianWord n)) ++
        FreeGroup.invRev [(n + 1, true), (n + 1, true)] := by
  simp only [brunnianWord, natWord, FreeGroup.invRev, List.map_append, List.map_reverse,
    List.map_map]
  rfl

/-- The words of the tangles `B_n` do not permute the strands: every strand ends at the position
at which it starts. -/
theorem endPosition_brunnianWord (n p : ℕ) : endPosition p (natWord (brunnianWord n)) = p := by
  induction n generalizing p with
  | zero => exact move_move p 0
  | succ n ih =>
    rw [natWord_brunnianWord_succ, endPosition_append, endPosition_append, endPosition_append, ih]
    have hA : endPosition p [(n + 1, true), (n + 1, true)] = p := move_move p (n + 1)
    have h1 := endPosition_invRev p (natWord (brunnianWord n))
    rw [ih] at h1
    rw [hA, h1]
    exact move_move p (n + 1)

/-- When the first or the last strand of `B_1` is deleted, what is left of the commutator of the
two clasps is a clasp of two strands followed by its inverse; when the middle strand is deleted,
nothing is left. -/
theorem deleteStrand_brunnianWord_one :
    deleteStrand 0 (natWord (brunnianWord 1)) = [(0, true), (0, true), (0, false), (0, false)] ∧
      deleteStrand 1 (natWord (brunnianWord 1)) = [] ∧
      deleteStrand 2 (natWord (brunnianWord 1)) =
        [(0, true), (0, true), (0, false), (0, false)] := by
  decide

/-- The tangles `B_n` are Brunnian. When any one of the `n + 2` strands of `B_n` is deleted, the
word that is left is a word in the generators of the braid group on `n + 1` strands, and its
braid is trivial. -/
theorem lift_gen_deleteStrand_brunnianWord (n p : ℕ) (hp : p ≤ n + 1) :
    (∀ a ∈ deleteStrand p (natWord (brunnianWord n)), a.1 < n) ∧
      FreeGroup.lift (Combing.gen (n + 1))
        (FreeGroup.mk (deleteStrand p (natWord (brunnianWord n)))) = 1 := by
  induction n generalizing p with
  | zero =>
    have e : deleteStrand p (natWord (brunnianWord 0)) = [] := by
      show deleteStrand p [(0, true), (0, true)] = []
      rw [deleteStrand_clasp, if_pos (by omega)]
    rw [e]
    exact ⟨fun a ha => absurd ha List.not_mem_nil, rfl⟩
  | succ n ih =>
    have hW := endPosition_brunnianWord n p
    have hA : endPosition p [(n + 1, true), (n + 1, true)] = p := move_move p (n + 1)
    have e : deleteStrand p (natWord (brunnianWord (n + 1))) =
        deleteStrand p (natWord (brunnianWord n)) ++
          deleteStrand p [(n + 1, true), (n + 1, true)] ++
          FreeGroup.invRev (deleteStrand p (natWord (brunnianWord n))) ++
          FreeGroup.invRev (deleteStrand p [(n + 1, true), (n + 1, true)]) := by
      have h1 := deleteStrand_invRev p (natWord (brunnianWord n))
      have h2 := deleteStrand_invRev p [(n + 1, true), (n + 1, true)]
      have h3 := endPosition_invRev p (natWord (brunnianWord n))
      rw [hW] at h1 h3
      rw [hA] at h2
      rw [natWord_brunnianWord_succ]
      simp only [deleteStrand_append, endPosition_append, hW, hA, h3, h1, h2]
    have hmem : ∀ {L : List (ℕ × Bool)} {a : ℕ × Bool}, a ∈ FreeGroup.invRev L →
        ∃ a' ∈ L, a.1 = a'.1 := by
      intro L a ha
      simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact ⟨a', ha', rfl⟩
    have hmul : ∀ u v : List (ℕ × Bool),
        FreeGroup.lift (Combing.gen (n + 1 + 1)) (FreeGroup.mk (u ++ v)) =
          FreeGroup.lift (Combing.gen (n + 1 + 1)) (FreeGroup.mk u) *
            FreeGroup.lift (Combing.gen (n + 1 + 1)) (FreeGroup.mk v) := by
      intro u v
      rw [← FreeGroup.mul_mk, map_mul]
    have hinv : ∀ u : List (ℕ × Bool),
        FreeGroup.lift (Combing.gen (n + 1 + 1)) (FreeGroup.mk (FreeGroup.invRev u)) =
          (FreeGroup.lift (Combing.gen (n + 1 + 1)) (FreeGroup.mk u))⁻¹ := by
      intro u
      rw [← FreeGroup.inv_mk, map_inv]
    rw [e, hmul, hmul, hmul, hinv, hinv]
    rcases Nat.lt_or_ge p (n + 2) with hlt | hge
    · -- the deleted strand is a strand of `B_n`
      obtain ⟨ihl, ihb⟩ := ih p (by omega)
      have hD : FreeGroup.lift (Combing.gen (n + 1 + 1))
          (FreeGroup.mk (deleteStrand p (natWord (brunnianWord n)))) = 1 := by
        rw [lift_gen_succ (m := n + 1) (fun a ha => by have := ihl a ha; omega), ihb, map_one]
      have hAl : ∀ a ∈ deleteStrand p [(n + 1, true), (n + 1, true)], a.1 < n + 1 := by
        intro a ha
        rw [deleteStrand_clasp] at ha
        split_ifs at ha with h1 h2
        · exact absurd ha List.not_mem_nil
        · omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
          rw [ha]
          show n + 1 - 1 < n + 1
          omega
      refine ⟨fun a ha => ?_, ?_⟩
      · simp only [List.mem_append] at ha
        rcases ha with ((ha | ha) | ha) | ha
        · have := ihl a ha
          omega
        · exact hAl a ha
        · obtain ⟨a', ha', h1⟩ := hmem ha
          have := ihl a' ha'
          omega
        · obtain ⟨a', ha', h1⟩ := hmem ha
          have := hAl a' ha'
          omega
      · rw [hD]
        group
    · -- the deleted strand is the last strand, a strand of the clasp
      have hp' : p = n + 2 := by omega
      have hA' : deleteStrand p [(n + 1, true), (n + 1, true)] = [] := by
        rw [deleteStrand_clasp, if_pos (Or.inr hp')]
      have hDl : ∀ a ∈ deleteStrand p (natWord (brunnianWord n)), a.1 < n + 1 := by
        intro a ha
        obtain ⟨a', ha', hle⟩ := exists_le_of_mem_deleteStrand ha
        simp only [natWord, List.mem_map] at ha'
        obtain ⟨c, -, rfl⟩ := ha'
        have := c.1.isLt
        show a.1 < n + 1
        have h2 : c.1.val < n + 2 - 1 := c.1.isLt
        omega
      rw [hA']
      refine ⟨fun a ha => ?_, ?_⟩
      · simp only [List.mem_append, List.append_nil, FreeGroup.invRev_empty] at ha
        rcases ha with ha | ha
        · exact hDl a ha
        · obtain ⟨a', ha', h1⟩ := hmem ha
          have := hDl a' ha'
          omega
      · have e1 : FreeGroup.mk ([] : List (ℕ × Bool)) = 1 := rfl
        rw [e1, map_one]
        group

/-! ### Replacements -/

/-- A knot is itself with its part inside a region replaced by the same part. -/
theorem isReplacement_self {B T : Set (EuclideanSpace ℝ (Fin 3))}
    {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : k.carrier ∩ B = T) : IsReplacement B T T k k :=
  ⟨h, h, fun _ _ => rfl⟩

/-- Replacing in the other direction. -/
theorem isReplacement_symm {B T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsReplacement B T₁ T₂ k₁ k₂) : IsReplacement B T₂ T₁ k₂ k₁ :=
  ⟨h.2.1, h.1, fun t ht => (h.2.2 t ht.symm).symm⟩

/-- A replacement inside a region does not change the knot outside the region. -/
theorem carrier_diff_eq {B T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsReplacement B T₁ T₂ k₁ k₂) : k₁.carrier \ B = k₂.carrier \ B := by
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨hp, hB⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have e := h.2.2 t (Or.inl hB)
    rw [e] at hB ⊢
    exact ⟨Link.mem_carrier.2 ⟨0, t, rfl⟩, hB⟩
  · rintro ⟨hp, hB⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have e := h.2.2 t (Or.inr hB)
    rw [← e] at hB ⊢
    exact ⟨Link.mem_carrier.2 ⟨0, t, rfl⟩, hB⟩

/-- The part that is put in lies on the first knot, the part that is taken out on the second. -/
theorem subset_carrier_of_isReplacement {B T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsReplacement B T₁ T₂ k₁ k₂) : T₁ ⊆ k₁.carrier ∧ T₂ ⊆ k₂.carrier :=
  ⟨h.1 ▸ Set.inter_subset_left, h.2.1 ▸ Set.inter_subset_left⟩

/-! ### The moves -/

/-- The move `M_n` only depends on the isotopy classes of the two knots. -/
theorem isGoussarovMove_of_isotopic {n : ℕ}
    {K₁ K₂ K₁' K₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovMove n K₁ K₂) (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') :
    IsGoussarovMove n K₁' K₂' := by
  obtain ⟨k₁, k₂, e₁, e₂, hpos⟩ := h
  exact ⟨k₁, k₂, e₁.trans h₁, e₂.trans h₂, hpos⟩

/-- Knots in position for the move `M_n` are related by the move. -/
theorem isGoussarovMove_of_inPosition {n : ℕ}
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition n k₁ k₂) : IsGoussarovMove n k₁ k₂ :=
  ⟨k₁, k₂, Link.IsotopicB.refl k₁, Link.IsotopicB.refl k₂, h⟩

/-- The first knot of a move `M_n` is isotopic to a knot that contains the tangle `B_n`, and the
second to a knot that contains the trivial tangle. -/
theorem exists_subset_carrier {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovMove n K₁ K₂) :
    (∃ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k₁.IsotopicB K₁ ∧ geometricBraid (brunnianWord n) ⊆ k₁.carrier) ∧
    ∃ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k₂.IsotopicB K₂ ∧ geometricBraid ([] : List (Fin (n + 2 - 1) × Bool)) ⊆ k₂.carrier := by
  obtain ⟨k₁, k₂, e₁, e₂, hpos⟩ := h
  exact ⟨⟨k₁, e₁, (subset_carrier_of_isReplacement hpos).1⟩,
    ⟨k₂, e₂, (subset_carrier_of_isReplacement hpos).2⟩⟩

/-- The move `M_n` takes the reverse of `K₁` to the reverse of `K₂` whenever it takes `K₁` to
`K₂`: reversed knots in position are in position. -/
theorem isGoussarovMove_reverse {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovMove n K₁ K₂) : IsGoussarovMove n K₁.reverse K₂.reverse := by
  obtain ⟨k₁, k₂, e₁, e₂, h1, h2, h3⟩ := h
  exact ⟨k₁.reverse, k₂.reverse, e₁.reverse, e₂.reverse, by rw [Link.carrier_reverse]; exact h1,
    by rw [Link.carrier_reverse]; exact h2, fun t ht => h3 (-t) ht⟩

/-- The replacement respects the directions of the two knots: knots in position for a move are not
in position any more once the second one is reversed. -/
theorem not_inPosition_reverse {n : ℕ}
    {k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition n k₁ k₂) : ¬ InPosition n k₁ k₂.reverse := by
  intro h'
  have hopen : IsOpen {s : ℝ | k₂ 0 s ∉ braidBox (n + 2)} :=
    (Traversal.isClosed_braidBox (n + 2)).isOpen_compl.preimage (k₂.contDiff 0).continuous
  obtain ⟨s, hs, hm⟩ := ((Set.countable_range fun m : ℤ => m * Real.pi).dense_compl
    ℝ).inter_open_nonempty _ hopen (BoxTraversal.exists_notMem_box h.2.1)
  have e : k₁ 0 s = k₂ 0 s := h.2.2 s (Or.inr hs)
  have e' : k₁ 0 s = k₂ 0 (-s) := h'.2.2 s (Or.inl (e ▸ hs))
  obtain ⟨-, m, hm'⟩ := k₂.injective (e.symm.trans e')
  exact hm ⟨m, by linarith⟩

/-! ### The Borromean move on the serpentine closures -/

/-- The word of `B_1` does not permute the strands. -/
theorem strandPerm_brunnianWord_one : strandPerm (brunnianWord 1) = 1 :=
  Serpentine.strandPerm_eq_one_of_mem (mk_brunnianWord_mem 1)

/-- A real instance of the move `M_1`: the serpentine closure of the word of `B_1`, a knot that
contains the tangle `B_1` in the box of the braids on three strands, and the serpentine closure of
the empty word, the same knot with three vertical segments in the box, are in position for the
move. -/
theorem inPosition_serpentine (h : strandPerm (brunnianWord 1) = 1) :
    InPosition 1 (Serpentine.serpentine (brunnianWord 1) h)
      (Serpentine.serpentine [] strandPerm_nil) :=
  ⟨Serpentine.serpentine_carrier_inter_braidBox _ _,
    Serpentine.serpentine_carrier_inter_braidBox _ _,
    fun _ ht => Serpentine.curve_eq_of_notMem h ht⟩

/-- In this instance of the move `M_1` the knot does not run through the three strands of the box
in one direction. Outside the box it runs from the bottom of the first strand to the bottom of the
second, from the top of the second to the top of the third, and from the bottom of the third to
the top of the first: it runs down the first strand, up the second and down the third. -/
theorem inPosition_serpentine_and_runs (h : strandPerm (brunnianWord 1) = 1) :
    InPosition 1 (Serpentine.serpentine (brunnianWord 1) h)
        (Serpentine.serpentine [] strandPerm_nil) ∧
      (∃ s t : ℝ, s < t ∧ Serpentine.serpentine (brunnianWord 1) h 0 s = !₂[(0 : ℝ), 0, 0] ∧
        Serpentine.serpentine (brunnianWord 1) h 0 t = !₂[(1 : ℝ), 0, 0] ∧
        ∀ u ∈ Set.Ioo s t, Serpentine.serpentine (brunnianWord 1) h 0 u ∉ braidBox 3) ∧
      (∃ s t : ℝ, s < t ∧ Serpentine.serpentine (brunnianWord 1) h 0 s = !₂[(1 : ℝ), 0, 1] ∧
        Serpentine.serpentine (brunnianWord 1) h 0 t = !₂[(2 : ℝ), 0, 1] ∧
        ∀ u ∈ Set.Ioo s t, Serpentine.serpentine (brunnianWord 1) h 0 u ∉ braidBox 3) ∧
      ∃ s t : ℝ, s < t ∧ Serpentine.serpentine (brunnianWord 1) h 0 s = !₂[(2 : ℝ), 0, 0] ∧
        Serpentine.serpentine (brunnianWord 1) h 0 t = !₂[(0 : ℝ), 0, 1] ∧
        ∀ u ∈ Set.Ioo s t, Serpentine.serpentine (brunnianWord 1) h 0 u ∉ braidBox 3 :=
  ⟨inPosition_serpentine h, Serpentine.serpentine_arc_bottom _ h,
    Serpentine.serpentine_arc_top _ h, Serpentine.serpentine_arc_back _ h⟩

/-- The two serpentine closures are related by the move `M_1`. -/
theorem isGoussarovMove_serpentine :
    IsGoussarovMove 1 (Serpentine.serpentine (brunnianWord 1) strandPerm_brunnianWord_one)
      (Serpentine.serpentine [] strandPerm_nil) :=
  isGoussarovMove_of_inPosition (inPosition_serpentine strandPerm_brunnianWord_one)

/-- The move `M_1` takes the serpentine closure of the word of `B_1` to the unknot. -/
theorem isGoussarovMove_serpentine_unknot :
    IsGoussarovMove 1 (Serpentine.serpentine (brunnianWord 1) strandPerm_brunnianWord_one)
      unknot :=
  isGoussarovMove_of_isotopic isGoussarovMove_serpentine (Link.IsotopicB.refl _)
    Serpentine.serpentine_nil_isotopic_unknot

/-- The serpentine closure of the word of `B_1` is a non-trivial knot: it has a diagram with eight
crossings, one for each letter of the word, and this diagram has a Fox colouring modulo `13` with
several colours. -/
theorem not_isotopic_serpentine_unknot :
    ¬ (Serpentine.serpentine (brunnianWord 1) strandPerm_brunnianWord_one).IsotopicB unknot :=
  Braid.CommutatorClosure.not_isotopic_serpentine_unknot _

/-- **The move `M_1` changes the knot**: it takes the serpentine closure of the word of `B_1`, a
non-trivial knot, to the unknot. -/
theorem isGoussarovMove_one_and_not_isotopic :
    IsGoussarovMove 1 (Serpentine.serpentine (brunnianWord 1) strandPerm_brunnianWord_one)
        unknot ∧
      ¬ (Serpentine.serpentine (brunnianWord 1) strandPerm_brunnianWord_one).IsotopicB unknot :=
  ⟨isGoussarovMove_serpentine_unknot, not_isotopic_serpentine_unknot⟩

/-- The tangle `B_1` is not the trivial tangle: half way through its first crossing the first
strand has left the plane of the picture. -/
theorem geometricBraid_brunnianWord_one_ne :
    geometricBraid (brunnianWord 1) ≠ geometricBraid ([] : List (Fin (1 + 2 - 1) × Bool)) := by
  intro h
  have hp : (!₂[(1 / 2 : ℝ), 1 / 2, 1 - 1 / 16] : EuclideanSpace ℝ (Fin 3)) ∈
      geometricBraid (brunnianWord 1) := by
    refine ⟨0, 1 / 16, by norm_num, by norm_num, ?_⟩
    have e : strand (brunnianWord 1) (0 : Fin (1 + 2)) (((brunnianWord 1).length : ℝ) * (1 / 16)) =
        1 / 2 + 1 / 2 * Complex.I := by
      have e1 : ((brunnianWord 1).length : ℝ) * (1 / 16) = 1 / 2 := by
        rw [brunnianWord_one]
        norm_num
      rw [e1, brunnianWord_one, strand_cons_of_le _ _ _ (by norm_num),
        halfTurn_true_left_half _ rfl]
      simp
    rw [e]
    simp
  rw [h, geometricBraid_nil] at hp
  obtain ⟨k, s, -, -, hs⟩ := hp
  have h1 := congrFun (congrArg WithLp.ofLp hs) 1
  norm_num at h1

/-- A knot is not in position for the move `M_1` with itself. -/
theorem not_inPosition_self
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ InPosition 1 k k := fun h =>
  geometricBraid_brunnianWord_one_ne (h.1.symm.trans h.2.1)

/-! ### The moves and the Vassiliev invariants -/

/-- **The move `M_n` does not change the Vassiliev invariants of order at most `n`.** The tangle
`B_n` is the braid of an `n`-fold commutator of pure braids, and replacing a braid inside a knot
by a braid congruent to it modulo the term `γ_{n+1}` of the lower central series of the pure braid
group does not change the invariants of order at most `n`. -/
theorem eq_of_isGoussarovMove {A : Type*} [AddCommGroup A] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE n v)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsGoussarovMove n K₁ K₂) : v K₁ = v K₂ := by
  obtain ⟨k₁, k₂, e₁, e₂, hpos⟩ := h
  rw [← hv.1 _ _ e₁, ← hv.1 _ _ e₂]
  have h1 : BraidGroup.mk (n + 2) (FreeGroup.mk ([] : List (Fin (n + 2 - 1) × Bool))) = 1 :=
    map_one _
  refine BoxFamily.eq_of_mem_lowerCentralSeries hv hpos.1 hpos.2.1 hpos.2.2 ?_ ?_
  · rw [h1]
    exact one_mem _
  · rw [h1, inv_one, mul_one]
    exact mk_brunnianWord_mem_lowerCentralSeries n

/-- One half of the theorem of Goussarov and Habiro: two knots joined by a chain of isotopies,
moves `M_n` and inverse moves have the same Vassiliev invariants of order at most `n`. -/
theorem eq_of_eqvGen_isGoussarovMove {A : Type*} [AddCommGroup A] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE n v)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsGoussarovMove n K K') K₁ K₂) :
    v K₁ = v K₂ := by
  induction h with
  | rel K K' h => exact h.elim (hv.1 _ _) (eq_of_isGoussarovMove hv)
  | refl K => rfl
  | symm K K' _ ih => exact ih.symm
  | trans K K' K'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The moves `M_n` with `n ≥ 2` do not unknot the trefoil**: no chain of isotopies, moves
`M_n` and inverse moves leads from the left-handed trefoil to the unknot, because the coefficient
of `h ^ 2` in the Jones polynomial at `t = e ^ h`, a Vassiliev invariant of order at most `2`,
is `-3` on the trefoil and `0` on the unknot. -/
theorem not_eqvGen_isGoussarovMove_leftTrefoil_unknot {n : ℕ} (hn : 2 ≤ n) :
    ¬ Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsGoussarovMove n K K') leftTrefoil unknot := by
  intro h
  obtain ⟨v, hv, -, h0, h3, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_two_jones
  have e := eq_of_eqvGen_isGoussarovMove (Link.Sanity.isVassilievOfOrderLE_mono hv hn) h
  rw [h0, h3] at e
  norm_num at e

/-- A single move `M_n` with `n ≥ 2` does not take the left-handed trefoil to the unknot, nor the
unknot to the left-handed trefoil. -/
theorem not_isGoussarovMove_leftTrefoil_unknot {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsGoussarovMove n leftTrefoil unknot ∧ ¬ IsGoussarovMove n unknot leftTrefoil :=
  ⟨fun h => not_eqvGen_isGoussarovMove_leftTrefoil_unknot hn (Relation.EqvGen.rel _ _ (Or.inr h)),
    fun h => not_eqvGen_isGoussarovMove_leftTrefoil_unknot hn
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr h)))⟩

end GoussarovMoveSanity

end Knot
