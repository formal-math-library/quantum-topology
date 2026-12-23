import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Universality
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.VertexPart
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Values
import Canon.Lemmas.FiniteTypeFoundations.QTangle.SecondTerm

/-!
# Three top arcs twisted by a commutator

The diagram of three top arcs in which the left legs are gathered and run through a commutator
of two double crossings: that of the last two `σ 0, σ 1` and that of the first two `σ 2, σ 3`,
each undone afterwards.

## Main definitions

* `FiniteTypeFoundations.borromeanArcs σ`: the diagram.

## Main results

* `FiniteTypeFoundations.component_two_compositeValue_borromeanArcs_sub`: in degree two the signs
  change the value by multiples of the commutator of two chords.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich Relations

namespace BorromeanArcs

/-- One pair of legs. -/
abbrev p : NonAssocWord Bool := .of false * .of true

/-- The word `+ (- ((+ -) (+ -)))`. -/
abbrev q : NonAssocWord Bool := .of false * (.of true * (p * p))

/-- The signs of the points of the four stages in which the left legs are gathered. -/
abbrev sign (k : Fin 4) : Fin 6 → Bool :=
  ![![false, true, false, true, false, true], ![false, false, true, true, false, true],
    ![false, false, true, false, true, true], ![false, false, false, true, true, true]] k

/-- The right comb of a stage. -/
abbrev comb (k : Fin 4) : NonAssocWord Bool :=
  .of (sign k 0) * (.of (sign k 1) * (.of (sign k 2) *
    (.of (sign k 3) * (.of (sign k 4) * .of (sign k 5)))))

/-- The comb of a stage with the points `i` and `i + 1` as a pair. -/
abbrev pairWord (i k : Fin 4) : NonAssocWord Bool :=
  let a j := NonAssocWord.of (sign k j)
  ![a 0 * a 1 * (a 2 * (a 3 * (a 4 * a 5))), a 0 * (a 1 * a 2 * (a 3 * (a 4 * a 5))),
    a 0 * (a 1 * (a 2 * a 3 * (a 4 * a 5))), a 0 * (a 1 * (a 2 * (a 3 * a 4 * a 5)))] i

/-- A point. -/
abbrev u : FreeMagma Unit := .of ()

/-- The move of brackets which makes or undoes the pair at `i`. -/
def pairShape (rev : Bool) : Fin 4 → Level.Shape :=
  ![.move rev u 0 u u (u * (u * (u * u))) (hi := by decide),
    .move rev (u * u) 1 u u (u * (u * u)) (hi := by decide),
    .move rev (u * (u * u)) 2 u u (u * u) (hi := by decide),
    .move rev (u * (u * (u * u))) 3 u u u (hi := by decide)]

/-- The move from the comb to the pair at `i`. -/
def toPair (i k : Fin 4) : Level :=
  ⟨pairShape false i, comb k, pairWord i k, by fin_cases i <;> rfl, by fin_cases i <;> rfl,
    by revert i k; decide⟩

/-- The move from the pair at `i` to the comb. -/
def fromPair (i k : Fin 4) : Level :=
  ⟨pairShape true i, pairWord i k, comb k, by fin_cases i <;> rfl, by fin_cases i <;> rfl,
    by revert i k; decide⟩

/-- The pair which is crossed after the stage `j`. -/
abbrev place : Fin 3 → Fin 4 := ![1, 3, 2]

/-- The crossing which gathers the left legs one stage further. -/
def gather (j : Fin 3) : Level :=
  ⟨.crossing false (u * (u * (u * (u * u)))) (place j)
      (hi := by fin_cases j <;> decide),
    pairWord (place j) j.castSucc, pairWord (place j) j.succ, by fin_cases j <;> rfl,
    by fin_cases j <;> rfl, by revert j; decide⟩

/-- The crossing which undoes `gather`. -/
def spread (j : Fin 3) : Level :=
  ⟨.crossing true (u * (u * (u * (u * u)))) (place j)
      (hi := by fin_cases j <;> decide),
    pairWord (place j) j.succ, pairWord (place j) j.castSucc, by fin_cases j <;> rfl,
    by fin_cases j <;> rfl, by revert j; decide⟩

/-- The two crossings of two of the three left legs. -/
def twist (i : Fin 2) (a b : Bool) : List Level :=
  let t (c : Bool) : Level :=
    ⟨.crossing c (u * (u * (u * (u * u)))) i (hi := by fin_cases i <;> decide),
      pairWord (i.castLE (by omega)) 3, pairWord (i.castLE (by omega)) 3,
      by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i c; decide⟩
  [toPair (i.castLE (by omega)) 3, t a, t b, fromPair (i.castLE (by omega)) 3]

/-- The levels: the left legs gathered, the commutator, the legs put back and three minima. -/
def levels (σ : Fin 4 → Bool) : List Level :=
  [⟨.move true u 0 (u * u) (u * u) (u * u) (hi := by decide), p * p * p, p * (p * p), rfl, rfl,
      by decide⟩,
    ⟨.move true u 0 u u (u * u * (u * u)) (hi := by decide), p * (p * p), q, rfl, rfl,
      by decide⟩,
    ⟨.move true (u * (u * u)) 2 u u (u * u) (hi := by decide), q, comb 0, rfl, rfl,
      by decide⟩] ++
  [toPair 1 0, gather 0, fromPair 1 1, toPair 3 1, gather 1, fromPair 3 2,
    toPair 2 2, gather 2, fromPair 2 3] ++
  twist 1 (σ 0) (σ 1) ++ twist 0 (σ 2) (σ 3) ++
    twist 1 (!σ 1) (!σ 0) ++ twist 0 (!σ 3) (!σ 2) ++
  [toPair 2 3, spread 2, fromPair 2 2, toPair 3 2, spread 1, fromPair 3 1,
    toPair 1 1, spread 0, fromPair 1 0,
    ⟨.move false (u * (u * u)) 2 u u (u * u) (hi := by decide), comb 0, q, rfl, rfl, by decide⟩,
    ⟨.move false u 0 u u (u * u * (u * u)) (hi := by decide), q, p * (p * p), rfl, rfl, by decide⟩,
    ⟨.cup (u * u * (u * u * u)) 4 (hi := by decide), p * (p * p), p * p, rfl, rfl, by decide⟩,
    ⟨.cup (u * u * u) 2 (hi := by decide), p * p, p, rfl, rfl, by decide⟩,
    ⟨.cup u 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]

/-- The threads on the cuts. -/
def table : List (List (Fin 6)) :=
  let m₀ := [0, 1, 2, 3, 4, 5]
  let m₁ := [0, 2, 1, 3, 4, 5]
  let m₂ := [0, 2, 1, 4, 3, 5]
  let m₃ := [0, 2, 4, 1, 3, 5]
  let r₁ := [m₃, [0, 4, 2, 1, 3, 5], m₃, m₃]
  let r₀ := [m₃, [2, 0, 4, 1, 3, 5], m₃, m₃]
  [m₀, m₀, m₀, m₀, m₀, m₁, m₁, m₁, m₂, m₂, m₂, m₃, m₃] ++ r₁ ++ r₀ ++ r₁ ++ r₀ ++
    [m₃, m₂, m₂, m₂, m₁, m₁, m₁, m₀, m₀, m₀, m₀, [0, 1, 2, 3], [0, 1], []]

/-- The points of a thread, downwards. -/
def points (a : Fin 6) : List (ℕ × ℕ) :=
  (List.range table.length).filterMap fun j =>
    if a ∈ table.getD j [] then some (j, (table.getD j []).idxOf a) else none

/-- The left leg of an arc, the right leg upwards. -/
def walk : ArcIndex 3 0 ⊕ Fin 0 → List (ℕ × ℕ)
  | .inl (.inl i) => points ⟨2 * i.1, by omega⟩ ++ (points ⟨2 * i.1 + 1, by omega⟩).reverse
  | .inl (.inr i) => i.elim0
  | .inr i => i.elim0

/-- The piece of a thread. -/
abbrev piece (a : Fin 6) : (ArcIndex 3 0 ⊕ Fin 0) × ℕ :=
  (tripleArc ⟨a.1 / 2, by omega⟩, a.1 % 2)

/-- The threads that run downwards. -/
abbrev turned (a : Fin 6) : Bool := decide (a.1 % 2 = 0)

/-- No thread is listed twice on a cut. -/
theorem nodup_table : ∀ l ∈ table, l.Nodup := by decide +kernel

/-- The directions on the cuts are those of the threads. -/
theorem dirs_eq_table :
    QTangle.dirs (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) =
      table.map fun l => l.map fun a => !turned a := by
  decide +kernel

/-- The row of a point is a row of the table. -/
theorem getD_mem_table {s : ℕ × ℕ} (h : s.2 < (table.getD s.1 []).length) :
    s.1 < table.length ∧ table.getD s.1 [] ∈ table := by
  rcases lt_or_ge s.1 table.length with hj | hj
  · refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ hj] at h
    exact absurd h (Nat.not_lt_zero _)

/-- The points of the cuts are the entries of the table. -/
theorem mem_cuts {s : ℕ × ℕ} :
    s ∈ QTangle.points (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) ↔
      s.2 < (table.getD s.1 []).length := by
  obtain ⟨j, i⟩ := s
  have hn : (BorromeanArcs.levels fun _ => true).length + 1 = table.length := rfl
  have hd : ∀ j, ((table.map fun l => l.map fun a => !turned a).getD j []).length =
      (table.getD j []).length := fun j => by
    rcases lt_or_ge j table.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map, List.length_map]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]
      rfl
  simp only [QTangle.points, Kontsevich.Level.cutPoints, dirs_eq_table, hn, List.mem_flatMap,
    List.mem_range, List.mem_map, Prod.mk.injEq, hd]
  exact ⟨fun ⟨j', _, i', h, e, e'⟩ => by subst e e'; exact h,
    fun h => ⟨j, (getD_mem_table (s := (j, i)) h).1, i, h, rfl, rfl⟩⟩

/-- The points of a thread are its entries in the table. -/
theorem mem_points {s : ℕ × ℕ} {a : Fin 6} :
    s ∈ BorromeanArcs.points a ↔
      s.2 < (table.getD s.1 []).length ∧ thread table s = a := by
  simp only [BorromeanArcs.points, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨j, -, hm, rfl⟩
    have h := List.idxOf_lt_length_of_mem hm
    exact ⟨h, by rw [thread, List.getD_eq_getElem _ _ h, List.getElem_idxOf]⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨hj, hrow⟩ := getD_mem_table h
    rw [thread, List.getD_eq_getElem _ _ h]
    exact ⟨s.1, hj, List.getElem_mem h, by rw [(nodup_table _ hrow).idxOf_getElem]⟩

/-- The points of a component are those of its two threads. -/
theorem mem_walk {s : ℕ × ℕ} {x : ArcIndex 3 0 ⊕ Fin 0} :
    s ∈ BorromeanArcs.walk x ↔
      s.2 < (table.getD s.1 []).length ∧ (piece (thread table s)).1 = x := by
  rcases x with (i | i) | i
  · simp only [walk, List.mem_append, List.mem_reverse, mem_points, ← and_or_left]
    refine and_congr_right fun _ => ?_
    generalize thread table s = a
    revert a i
    decide
  · exact i.elim0
  · exact i.elim0

/-- The points of a thread are listed downwards. -/
theorem pairwise_points (a : Fin 6) :
    (BorromeanArcs.points a).Pairwise fun s s' => s.1 < s'.1 := by
  refine List.pairwise_lt_range.filterMap _ fun j j' hj s hs s' hs' => ?_
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs hs'
  rwa [← hs.2, ← hs'.2]

/-- The points of a thread are listed once. -/
theorem nodup_points (a : Fin 6) : (BorromeanArcs.points a).Nodup :=
  (pairwise_points a).imp fun h e => h.ne (congrArg Prod.fst e)

/-- The points of a component are listed once. -/
theorem nodup_walk (x : ArcIndex 3 0 ⊕ Fin 0) : (BorromeanArcs.walk x).Nodup := by
  rcases x with (i | i) | i
  · refine (nodup_points _).append (List.nodup_reverse.2 (nodup_points _)) fun s h h' => ?_
    have e := (mem_points.1 h).2.symm.trans (mem_points.1 (List.mem_reverse.1 h')).2
    exact absurd (congrArg Fin.val e) (by simp)
  · exact i.elim0
  · exact i.elim0

/-- The directions do not know the signs of the crossings. -/
theorem dirs_levels (σ : Fin 4 → Bool) :
    QTangle.dirs (bulletWord tripleWord) (BorromeanArcs.levels σ) =
      QTangle.dirs (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) := rfl

/-- The strands of a row do not know the sign of its crossing. -/
theorem simpleThrough_row_crossing (a b : Bool) (t : FreeMagma Unit) (i : ℕ) (hi) :
    Diagram.simpleThrough (Level.Shape.row (.crossing a t i (hi := hi))) =
      Diagram.simpleThrough (Level.Shape.row (.crossing b t i (hi := hi))) := by
  have h (r r' : List Diagram.Elementary) : Diagram.simpleThrough (r ++ .crossPos :: r') =
      Diagram.simpleThrough (r ++ .crossNeg :: r') := by
    induction r with
    | nil => rfl
    | cons e r ih => funext x; simp only [List.cons_append, Diagram.simpleThrough, ih]
  cases a <;> cases b <;> simp [Level.Shape.row, h]

/-- The ways along the strands do not know the signs of the crossings. -/
theorem next?_levels (σ : Fin 4 → Bool) :
    QTangle.next? (bulletWord tripleWord) (BorromeanArcs.levels σ) =
      QTangle.next? (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) := by
  have ht (i : Fin 2) (a b : Bool) :
      ((BorromeanArcs.twist i a b).map fun l => l.shape.row).map Diagram.simpleThrough =
        ((BorromeanArcs.twist i true true).map fun l => l.shape.row).map
          Diagram.simpleThrough := by
    simp only [BorromeanArcs.twist, List.map_cons, List.map_nil,
      simpleThrough_row_crossing a true, simpleThrough_row_crossing b true]
  have h : (QTangle.rows (BorromeanArcs.levels σ)).map Diagram.simpleThrough =
      (QTangle.rows (BorromeanArcs.levels fun _ => true)).map Diagram.simpleThrough := by
    simp only [QTangle.rows, BorromeanArcs.levels, List.map_append]
    rw [ht 1 (σ 0), ht 0 (σ 2), ht 1 (!σ 1), ht 0 (!σ 3), ht 1 (!true), ht 0 (!true)]
  have hj (j : ℕ) : Diagram.simpleThrough ((QTangle.rows (BorromeanArcs.levels σ)).getD j []) =
      Diagram.simpleThrough
        ((QTangle.rows (BorromeanArcs.levels fun _ => true)).getD j []) := by
    simpa only [List.getD_map] using congrArg (·.getD j (Diagram.simpleThrough [])) h
  funext s
  simp only [QTangle.next?, QTangle.isUp, dirs_levels σ, hj]
  rfl

end BorromeanArcs

open BorromeanArcs in
/-- **Three top arcs twisted by a commutator** with the signs `σ` of the first four crossings
of the commutator. -/
def borromeanArcs (σ : Fin 4 → Bool) : QTangleDecomposition (ArcIndex 3 0 ⊕ Fin 0) where
  levels := BorromeanArcs.levels σ
  top := bulletWord tripleWord
  bottom := bulletWord 1
  joins := rfl
  closed := Sum.isRight
  walk := BorromeanArcs.walk
  walk_nodup := fun x =>
    ⟨nodup_walk x, fun _ hs => mem_cuts.2 (mem_walk.1 hs).1⟩
  covers := fun s hs =>
    ⟨_, mem_walk.2 ⟨mem_cuts.1 hs, rfl⟩, fun _ h => (mem_walk.1 h).2.symm⟩
  walk_ne_nil := by decide +kernel
  walk_arc := by
    have key : ∀ x : ArcIndex 3 0 ⊕ Fin 0, x.isRight = false →
        QTangle.enters (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true)
            ((BorromeanArcs.walk x).headD (0, 0)) = true ∧
          (BorromeanArcs.walk x).map (QTangle.next? (bulletWord tripleWord)
            (BorromeanArcs.levels fun _ => true)) =
              (BorromeanArcs.walk x).tail.map some ++ [none] := by
      decide +kernel
    rw [next?_levels]
    exact key
  walk_circle := fun x h => by rcases x with x | x <;> [exact Bool.noConfusion h; exact x.elim0]
  walk_start := fun x h => by rcases x with x | x <;> [exact Bool.noConfusion h; exact x.elim0]

namespace BorromeanArcs

open StrandChord

theorem piece_injective : Function.Injective piece := by decide

/-- The threads along a component follow each other, each run through in its direction. -/
theorem walk_pairwise : ∀ x, (BorromeanArcs.walk x).Pairwise fun s s' =>
    (piece (thread table s)).2 < (piece (thread table s')).2 ∨
      (thread table s = thread table s' ∧
        if turned (thread table s) then s.1 < s'.1 else s'.1 < s.1) := by
  rintro ((i | i) | i)
  · refine List.pairwise_append.2 ⟨(pairwise_points _).imp_of_mem fun hs hs' h => .inr ?_,
      List.pairwise_reverse.2 ((pairwise_points _).imp_of_mem fun hs hs' h => .inr ?_),
      fun s hs s' hs' => .inl ?_⟩
    · rw [(mem_points.1 hs).2, (mem_points.1 hs').2]
      exact ⟨rfl, by simpa [turned] using h⟩
    · rw [(mem_points.1 hs).2, (mem_points.1 hs').2]
      exact ⟨rfl, by simpa [turned] using h⟩
    · rw [(mem_points.1 hs).2, (mem_points.1 (List.mem_reverse.1 hs')).2]
      simp
  · exact i.elim0
  · exact i.elim0

/-- A thread meets a cut once. -/
theorem thread_inj : ∀ s ∈ QTangle.points (bulletWord tripleWord)
      (BorromeanArcs.levels fun _ => true),
    ∀ i < 6, (s.1, i) ∈ QTangle.points (bulletWord tripleWord)
      (BorromeanArcs.levels fun _ => true) → thread table s = thread table (s.1, i) → s.2 = i := by
  intro s hs i _ hi h
  have h₁ := mem_cuts.1 hs
  have h₂ : i < (table.getD s.1 []).length := mem_cuts.1 hi
  simp only [thread, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at h
  exact (nodup_table _ (getD_mem_table h₁).2).getElem_inj_iff.1 h

/-- A point is on the component of its thread, in the direction of this thread. -/
theorem thread_points : ∀ s ∈ QTangle.points (bulletWord tripleWord)
      (BorromeanArcs.levels fun _ => true), s.2 < 6 ∧
    s ∈ BorromeanArcs.walk (piece (thread table s)).1 ∧
      turned (thread table s) =
        !QTangle.isUp (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) s := by
  intro s hs
  have h := mem_cuts.1 hs
  obtain ⟨hj, hrow⟩ := getD_mem_table h
  refine ⟨h.trans_le ?_, mem_walk.2 ⟨h, rfl⟩, ?_⟩
  · simpa using (nodup_table _ hrow).length_le_card
  · simp only [QTangle.isUp, dirs_eq_table, thread]
    rw [List.getD_eq_getElem (table.map _) _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem table _ hj]
    rw [List.getD_eq_getElem table _ hj] at h
    rw [List.getD_eq_getElem (table[s.1].map _) _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem table[s.1] _ h, Bool.not_not]

/-- The table sorts the points into threads. -/
theorem isThreading (σ : Fin 4 → Bool) :
    (borromeanArcs σ).IsThreading (thread table) piece turned := by
  have hp : ∀ s ∈ QTangle.points (borromeanArcs σ).top (borromeanArcs σ).levels,
      s ∈ QTangle.points (bulletWord tripleWord) (BorromeanArcs.levels fun _ => true) := by
    intro s
    show s ∈ Level.cutPoints (QTangle.dirs (bulletWord tripleWord) (BorromeanArcs.levels σ))
      ((BorromeanArcs.levels σ).length + 1) → _
    rw [dirs_levels]
    exact id
  refine ⟨fun s hs s' hs' ht hcut => ?_, fun s hs => (thread_points s (hp s hs)).2.1,
    fun s hs s' hs' hc hlt => ?_, fun s hs => (thread_points s (hp s hs)).2.2.trans ?_⟩
  · obtain ⟨j, i⟩ := s'
    subst hcut
    exact thread_inj s (hp s hs) i (thread_points _ (hp _ hs')).1 (hp _ hs') ht
  · have h := (thread_points s (hp s hs)).2.1
    have h' := (thread_points s' (hp s' hs')).2.1
    rw [← hc] at h'
    have hp' := List.pairwise_iff_getElem.mp (walk_pairwise (piece (thread table s)).1) _ _
      (List.idxOf_lt_length_iff.mpr h) (List.idxOf_lt_length_iff.mpr h') hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at hp'
  · exact congrArg (fun d : List (List Bool) => !((d.getD s.1 []).getD s.2 false))
      (dirs_levels σ).symm

/-- Half a sign. -/
def half (b : Bool) : ℚ :=
  if b then 2⁻¹ else -2⁻¹

theorem half_not (b : Bool) : half (!b) = -half b := by cases b <;> simp [half]

theorem half_mul_self (b : Bool) : half b * half b = 4⁻¹ := by cases b <;> norm_num [half]

/-- The sign of the product of the two double crossings. -/
def weight (σ : Fin 4 → Bool) : ℚ :=
  (half (σ 0) + half (σ 1)) * (half (σ 2) + half (σ 3))

/-- The chord between two threads. -/
abbrev threadChord (a b : Fin 6) : ChordAlgebra ℚ (Fin 6) :=
  ChordAlgebra.of ℚ (Fin 6) (Diagram.chord a b)

theorem threadChord_comm {a b : Fin 6} (h : a ≠ b) : threadChord a b = threadChord b a := by
  rw [threadChord, threadChord, Diagram.chord_comm h]

/-- The pairs in a commutator inside a conjugation. -/
theorem pairsSum_commutator {A : Type*} [Ring A] [Algebra ℚ A] (a a' b b' : ℚ)
    (c₁ c₂ c₃ x y : A) :
    List.pairsSum [c₁, c₂, c₃, a • x, a' • x, b • y, b' • y, -(a' • x), -(a • x), -(b' • y),
        -(b • y), -c₃, -c₂, -c₁] =
      ((a + a') * (b + b')) • (x * y - y * x) - ((a * a + a' * a') • (x * x) +
        (b * b + b' * b') • (y * y)) + List.pairsSum [c₁, c₂, c₃, -c₃, -c₂, -c₁] := by
  simp only [List.pairsSum, List.sum_cons, List.sum_nil, add_zero, mul_zero, mul_add, mul_neg,
    neg_mul, smul_mul_assoc, mul_smul_comm]
  module

/-- The part of the pairs which does not know the signs. -/
def fixedPairs : ChordAlgebra ℚ (Fin 6) :=
  List.pairsSum [half false • threadChord 1 2, half false • threadChord 3 4,
      half false • threadChord 1 4, -(half false • threadChord 1 4),
      -(half false • threadChord 3 4), -(half false • threadChord 1 2)] -
    ((4⁻¹ + 4⁻¹ : ℚ) • (threadChord 2 4 * threadChord 2 4) +
      (4⁻¹ + 4⁻¹ : ℚ) • (threadChord 0 2 * threadChord 0 2))

/-- The products of the half chords of the crossings. -/
theorem pairsSum_crossingChord (σ : Fin 4 → Bool) :
    (crossingChords (thread table) ((BorromeanArcs.levels σ).map (·.shape))).pairsSum =
      weight σ • (threadChord 2 4 * threadChord 0 2 - threadChord 0 2 * threadChord 2 4) +
        fixedPairs := by
  have hlist : crossingChords (thread table) ((BorromeanArcs.levels σ).map (·.shape)) =
      [0, 0, 0, 0, half false • threadChord 1 2, 0, 0, half false • threadChord 3 4, 0,
        0, half false • threadChord 1 4, 0,
        0, half (σ 0) • threadChord 2 4, half (σ 1) • threadChord 4 2, 0,
        0, half (σ 2) • threadChord 0 2, half (σ 3) • threadChord 2 0, 0,
        0, half (!σ 1) • threadChord 2 4, half (!σ 0) • threadChord 4 2, 0,
        0, half (!σ 3) • threadChord 0 2, half (!σ 2) • threadChord 2 0, 0,
        0, half true • threadChord 4 1, 0, 0, half true • threadChord 4 3, 0,
        0, half true • threadChord 2 1, 0, 0, 0, 0, 0, 0] := rfl
  rw [hlist, threadChord_comm (show (4 : Fin 6) ≠ 2 by decide),
    threadChord_comm (show (2 : Fin 6) ≠ 0 by decide),
    threadChord_comm (show (4 : Fin 6) ≠ 1 by decide),
    threadChord_comm (show (4 : Fin 6) ≠ 3 by decide),
    threadChord_comm (show (2 : Fin 6) ≠ 1 by decide), weight, fixedPairs,
    show (true : Bool) = !false from rfl]
  generalize threadChord 2 4 = x
  generalize threadChord 0 2 = y
  have h := pairsSum_commutator (half (σ 0)) (half (σ 1)) (half (σ 2)) (half (σ 3))
    (half false • threadChord 1 2) (half false • threadChord 3 4)
    (half false • threadChord 1 4) x y
  simp only [half_mul_self] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [half_not, neg_smul, List.pairsSum, List.sum_cons, List.sum_nil, zero_mul, zero_add,
      add_zero, mul_zero]
  · abel

/-- On the arcs the commutator of the chords of the twisted threads is that of the arcs. -/
theorem glue_commutator :
    ChordAlgebra.glue ℚ piece turned
        (threadChord 2 4 * threadChord 0 2 - threadChord 0 2 * threadChord 2 4) =
      chordCommutator := by
  have e₁ : ∀ D : StrandChord.Diagram (Fin 6), D = Diagram.chord 2 4 * Diagram.chord 0 2 →
      D.glueSign turned = 1 ∧ D.glue piece turned =
        Diagram.chord (tripleArc 0) (tripleArc 1) * Diagram.chord (tripleArc 1) (tripleArc 2) := by
    rintro D rfl
    exact ⟨by decide +kernel, by decide +kernel⟩
  have e₂ : ∀ D : StrandChord.Diagram (Fin 6), D = Diagram.chord 0 2 * Diagram.chord 2 4 →
      D.glueSign turned = 1 ∧ D.glue piece turned =
        Diagram.chord (tripleArc 1) (tripleArc 2) * Diagram.chord (tripleArc 0) (tripleArc 1) := by
    rintro D rfl
    exact ⟨by decide +kernel, by decide +kernel⟩
  simp only [threadChord, ← map_mul, map_sub, ChordAlgebra.glue_of ℚ piece_injective,
    (e₁ _ rfl).1, (e₁ _ rfl).2, (e₂ _ rfl).1, (e₂ _ rfl).2, one_smul, chordCommutator]

end BorromeanArcs

open StrandChord in
/-- **In degree two** the signs change the value of the diagram by multiples of the commutator
of two chords. -/
theorem component_two_compositeValue_borromeanArcs_sub {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (σ σ' : Fin 4 → Bool) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2
          ((borromeanArcs σ).compositeValue Φ) -
        GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2
          ((borromeanArcs σ').compositeValue Φ) =
      (BorromeanArcs.weight σ - BorromeanArcs.weight σ') • chordCommutator := by
  rw [(BorromeanArcs.isThreading σ).component_two_compositeValue_sub (BorromeanArcs.isThreading σ')
    BorromeanArcs.piece_injective h0 h1 rfl]
  show ChordAlgebra.glue ℚ _ _
    ((crossingChords _ ((BorromeanArcs.levels σ).map (·.shape))).pairsSum -
    (crossingChords _ ((BorromeanArcs.levels σ').map (·.shape))).pairsSum) = _
  rw [BorromeanArcs.pairsSum_crossingChord, BorromeanArcs.pairsSum_crossingChord,
    add_sub_add_right_eq_sub, ← sub_smul, map_smul, BorromeanArcs.glue_commutator]

end FiniteTypeFoundations

end
