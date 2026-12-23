/-
The refined gradings of words of crossings.
-/
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Duality.Graded
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWindows

/-!
# Gradings of words of crossings

A generator of a word of crossings is a list of corners.  Its refined grading at a point of the
lower line is the sum, along the strand that starts there, of the refined gradings of the corners
that the strand passes; the point of the upper line on the same strand has the same value.  The
operations have degree minus one for this grading and take boundedly many inputs.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.crossingWordPerm`: the strands of a word, from the lower line to the upper one.
* `BorderedKnot.crossingWordGrading`: the refined grading of a word of crossings.

## Main results

* `BorderedKnot.crossingWord_isDABimodule`, `BorderedKnot.crossingWord_alexander`: the bimodule
  and its Alexander grading.
* `BorderedKnot.crossingWord_hasDegree`: the operations have degree minus one.
* `BorderedKnot.crossingWord_length`: the operations take at most `2 ^ n` inputs for `n` crossings.
* `BorderedKnot.Duality.hasDegree_cone`, `BorderedKnot.DAOperations.cone_length`: the same for
  the cone of two bimodules.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Duality

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-! ### One crossing -/

/-- The refined grading of a crossing of either kind at a point of its lower line. -/
def crossingOfGrading : ∀ (p : Bool) {i : ℕ}, (crossingOf p m k S i).Gen → ℕ → ℚ
  | true, i, (g : CrossingState m k i), t =>
    crossingGrading (S.image (Equiv.swap i (i + 1))) i g.corner (Sum.inl t)
  | false, i, (g : CrossingState m k i), t =>
    -crossingGrading (S.image (Equiv.swap i (i + 1))) i g.corner (Sum.inl t)

/-- The bimodule of a crossing of either kind is a type DA bimodule. -/
theorem crossingOf_isDABimodule : ∀ (p : Bool) {i : ℕ}, (crossingOf p m k S i).IsDABimodule
  | true, _ => positiveCrossing_isDABimodule
  | false, _ => negativeCrossing_isDABimodule

/-- The Alexander grading of a crossing is the sum of the refined grading over its strands. -/
theorem crossingOf_alexander (p : Bool) {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (g : (crossingOf p m k S i).Gen) :
    (crossingOf p m k S i).alexander g = ∑ t ∈ Finset.Icc 1 m, crossingOfGrading p g t := by
  have key : ∀ (T : Finset ℕ) (q : Corner),
      q.alexander T i = ∑ t ∈ Finset.Icc 1 m, crossingGrading T i q (Sum.inl t) := fun T q => by
    rw [alexander_eq_sum_crossingGrading hi him T q]
    have hs : ∑ t ∈ Finset.Icc 1 m, crossingGrading T i q (Sum.inr t) =
        ∑ t ∈ Finset.Icc 1 m, crossingGrading T i q (Sum.inl t) :=
      Finset.sum_nbij' (Equiv.swap i (i + 1)) (Equiv.swap i (i + 1))
        (fun t ht => swap_mem_Icc hi him ht) (fun t ht => swap_mem_Icc hi him ht)
        (fun t _ => Equiv.swap_apply_self _ _ t) (fun t _ => Equiv.swap_apply_self _ _ t)
        fun _ _ => rfl
    simp only [boundaryPoints, Finset.sum_disjSum]
    linarith
  cases p
  · change -(Corner.alexander _ _ _) = ∑ t ∈ Finset.Icc 1 m, -crossingGrading _ i _ _
    rw [Finset.sum_neg_distrib, key]
  · exact key _ _

/-- The weights of the inputs and of the output balance on the strands of a crossing. -/
theorem crossingOf_balance (p : Bool) {i : ℕ} {x y : (crossingOf p m k S i).Gen}
    {as : List (PureElement m k S)} {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((crossingOf p m k S i).op x as y) b ≠ 0) {t : ℕ} (ht : t ∈ Finset.Icc 1 m) :
    crossingOfGrading p x t + (if Equiv.swap i (i + 1) t ∈ S then -1 else 1) *
        ((inputWeight as (Equiv.swap i (i + 1) t) : ℚ) / 2) =
      crossingOfGrading p y t + (if t ∈ S.image (Equiv.swap i (i + 1)) then -1 else 1) *
        ((b.totalWeight t : ℚ) / 2) := by
  have hp : Sum.inl t ∈ boundaryPoints m m := Finset.inl_mem_disjSum.2 ht
  cases p
  · have := negativeCrossing_balance h _ hp
    simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at this
    exact this
  · have := positiveCrossing_balance h _ hp
    simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero] at this
    exact this

/-! ### The strands of a word -/

/-- The strands of a word of crossings given with the last one first, from the lower line to the
upper one. -/
def crossingWordPerm : List (Bool × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl ℕ
  | x :: st => (Equiv.swap x.2 (x.2 + 1)).trans (crossingWordPerm st)

/-- The arcs of a word follow its strands. -/
theorem crossingWordArcs_eq : ∀ st : List (Bool × ℕ),
    crossingWordArcs st = Sum.elim (fun t => Sum.inr (crossingWordPerm st t))
      fun s => Sum.inl ((crossingWordPerm st).symm s)
  | [] => by
    funext p
    rcases p with t | t <;> rfl
  | x :: st => by
    funext p
    rcases p with t | t <;>
      simp [crossingWordArcs, throughArcs, pushPoint, pullPoint, crossingArcs, crossingWordPerm,
        crossingWordArcs_eq st]

/-- The strands of a word that fits stay on its lines. -/
theorem crossingWordPerm_mem : ∀ {st : List (Bool × ℕ)},
    (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) → ∀ {t : ℕ}, t ∈ Finset.Icc 1 m →
      crossingWordPerm st t ∈ Finset.Icc 1 m ∧ (crossingWordPerm st).symm t ∈ Finset.Icc 1 m
  | [], _, _, ht => ⟨ht, ht⟩
  | x :: st, hst, t, ht => by
    obtain ⟨hi, him⟩ := hst x (List.mem_cons_self ..)
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ m := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    simp only [crossingWordPerm, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_swap]
    exact ⟨(crossingWordPerm_mem hst' (swap_mem_Icc hi him ht)).1,
      swap_mem_Icc hi him (crossingWordPerm_mem hst' ht).2⟩

/-- The arcs of a word that fits form an oriented matching. -/
theorem crossingWordArcs_isOrientedMatching : ∀ {st : List (Bool × ℕ)},
    (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
      IsOrientedMatching m (upwardBelow st S) m S (crossingWordArcs st)
  | [], _ => isOrientedMatching_swap m S
  | x :: st, hst =>
    isOrientedMatching_through
      (crossing_isOrientedMatching (hst x (List.mem_cons_self ..)).1
        (hst x (List.mem_cons_self ..)).2)
      (crossingWordArcs_isOrientedMatching fun y hy => hst y (List.mem_cons_of_mem _ hy))
      (runsThrough_crossingWordArcs st)

/-! ### The refined grading of a word -/

/-- The refined grading of a word of crossings at a point of its lower line: the sum over the
corners that the strand passes. -/
noncomputable def strandGrading :
    ∀ st : List (Bool × ℕ), (crossingWord m k S st).Gen → ℕ → ℚ
  | [], _, _ => 0
  | x :: st, g, t => crossingOfGrading x.1 g.1.1 t +
      strandGrading st g.1.2 (Equiv.swap x.2 (x.2 + 1) t)

/-- The refined grading of a word of crossings. -/
noncomputable def crossingWordGrading (st : List (Bool × ℕ)) (g : (crossingWord m k S st).Gen) :
    ℕ ⊕ ℕ → ℚ :=
  Sum.elim (strandGrading st g) fun s => strandGrading st g ((crossingWordPerm st).symm s)

/-- The refined grading is constant on the arcs. -/
theorem crossingWordGrading_arc (st : List (Bool × ℕ)) (g : (crossingWord m k S st).Gen)
    (p : ℕ ⊕ ℕ) :
    crossingWordGrading st g (crossingWordArcs st p) = crossingWordGrading st g p := by
  rw [crossingWordArcs_eq]
  rcases p with t | t <;> simp [crossingWordGrading]

/-- The Alexander grading of a word is the sum of the refined grading over the strands. -/
theorem crossingWord_alexander_eq_sum : ∀ {st : List (Bool × ℕ)},
    (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) → ∀ g : (crossingWord m k S st).Gen,
      (crossingWord m k S st).alexander g = ∑ t ∈ Finset.Icc 1 m, strandGrading st g t
  | [], _, _ => by
    simp only [strandGrading, Finset.sum_const_zero]
    rfl
  | x :: st, hst, g => by
    obtain ⟨hi, him⟩ := hst x (List.mem_cons_self ..)
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ m := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    simp only [strandGrading, Finset.sum_add_distrib]
    change (crossingOf x.1 m k (upwardBelow st S) x.2).alexander g.1.1 +
      (crossingWord m k S st).alexander g.1.2 = _
    rw [crossingOf_alexander x.1 hi him, crossingWord_alexander_eq_sum hst']
    congr 1
    exact Finset.sum_nbij' (Equiv.swap x.2 (x.2 + 1)) (Equiv.swap x.2 (x.2 + 1))
      (fun t ht => swap_mem_Icc hi him ht) (fun t ht => swap_mem_Icc hi him ht)
      (fun t _ => Equiv.swap_apply_self _ _ t) (fun t _ => Equiv.swap_apply_self _ _ t)
      fun t _ => by rw [Equiv.swap_apply_self]

/-- The Alexander grading of a word is half the sum of the refined grading at both ends of the
strands. -/
theorem crossingWord_alexander {st : List (Bool × ℕ)} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m)
    (g : (crossingWord m k S st).Gen) :
    (crossingWord m k S st).alexander g =
      (∑ p ∈ boundaryPoints m m, crossingWordGrading st g p) / 2 := by
  have hs : ∑ s ∈ Finset.Icc 1 m, strandGrading st g ((crossingWordPerm st).symm s) =
      ∑ t ∈ Finset.Icc 1 m, strandGrading st g t :=
    Finset.sum_nbij' (crossingWordPerm st).symm (crossingWordPerm st)
      (fun t ht => (crossingWordPerm_mem hst ht).2) (fun t ht => (crossingWordPerm_mem hst ht).1)
      (fun t _ => (crossingWordPerm st).apply_symm_apply t)
      (fun t _ => (crossingWordPerm st).symm_apply_apply t) fun _ _ => rfl
  rw [crossingWord_alexander_eq_sum hst]
  simp only [boundaryPoints, Finset.sum_disjSum, crossingWordGrading, Sum.elim_inl, Sum.elim_inr]
  linarith

/-- The weights of the inputs and of the output balance on every strand. -/
theorem crossingWord_balance : ∀ {st : List (Bool × ℕ)},
    (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) →
      ∀ (g : (crossingWord m k S st).Gen) (as : List (PureElement m k S))
        (h : (crossingWord m k S st).Gen) (b : PureElement m k (upwardBelow st S)),
        coeff ((crossingWord m k S st).op g as h) b ≠ 0 → ∀ t ∈ Finset.Icc 1 m,
          strandGrading st g t + (if crossingWordPerm st t ∈ S then -1 else 1) *
              ((inputWeight as (crossingWordPerm st t) : ℚ) / 2) =
            strandGrading st h t + (if t ∈ upwardBelow st S then -1 else 1) *
              ((b.totalWeight t : ℚ) / 2)
  | [], _, g, as, h, b, hb, t, _ => by
    obtain ⟨rfl, -⟩ := straight_coeff hb
    simp only [strandGrading, crossingWordPerm, Equiv.refl_apply, inputWeight]
    rfl
  | x :: st, hst, g, as, h, b, hb, t, ht => by
    obtain ⟨hi, him⟩ := hst x (List.mem_cons_self ..)
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ m := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    obtain ⟨steps, hfl, hpath, hX⟩ := exists_steps_of_box hb
    have hu : Equiv.swap x.2 (x.2 + 1) t ∈ Finset.Icc 1 m := swap_mem_Icc hi him ht
    set u := Equiv.swap x.2 (x.2 + 1) t with hu_def
    have hY := path_induction
      (fun g' a l h' => strandGrading st g' u + (if crossingWordPerm st u ∈ S then -1 else 1) *
          ((inputWeight a (crossingWordPerm st u) : ℚ) / 2) =
        strandGrading st h' u + (if u ∈ upwardBelow st S then -1 else 1) *
          ((inputWeight l u : ℚ) / 2))
      (fun g' => by simp [inputWeight])
      (fun g' a c z v l h' hc hv => by
        have := crossingWord_balance hst' g' a z c hc u hu
        simp only [inputWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          Nat.cast_add, add_div, mul_add] at this hv ⊢
        linarith)
      steps _ _ hpath
    rw [hfl] at hY
    have hc := crossingOf_balance x.1 hX ht
    simp only [strandGrading, upwardBelow, crossingWordPerm, Equiv.trans_apply, ← hu_def]
      at hc hY ⊢
    by_cases h1 : u ∈ upwardBelow st S <;>
      by_cases h2 : t ∈ (upwardBelow st S).image (Equiv.swap x.2 (x.2 + 1)) <;>
        by_cases h3 : crossingWordPerm st u ∈ S <;>
          simp only [h1, h2, h3, if_true, if_false] at hc hY ⊢ <;> linarith

/-- The laws of the bimodule and the balance give the degree. -/
theorem crossingWord_degree_of_isDABimodule {st : List (Bool × ℕ)}
    (hB : (crossingWord m k S st).IsDABimodule)
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) {g h : (crossingWord m k S st).Gen}
    {as : List (PureElement m k S)} {b : PureElement m k (upwardBelow st S)}
    (hb : coeff ((crossingWord m k S st).op g as h) b ≠ 0) :
    HasDegree (crossingWord m k S st) (crossingWordArcs st) (crossingWordGrading st) (-1) g
      (inputWeight as) (wordDegree as) h b := by
  refine ⟨(hB.outgoing g as h b hb).1, (hB.outgoing g as h b hb).2, ?_, fun p hp => ?_⟩
  · have := hB.maslov_op g as h b hb
    simp only [wordDegree]
    linarith
  · rw [crossingWordArcs_eq, crossingWordGrading, crossingWordGrading]
    rcases p with t | t
    · have := crossingWord_balance hst g as h b hb t (Finset.inl_mem_disjSum.1 hp)
      simp only [arcWeight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_div,
        mul_zero, zero_add, add_zero]
      linarith
    · have := crossingWord_balance hst g as h b hb _
        (crossingWordPerm_mem hst (Finset.inr_mem_disjSum.1 hp)).2
      simp only [Equiv.apply_symm_apply] at this
      simp only [arcWeight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_div,
        mul_zero, zero_add, add_zero]
      linarith

/-- The bimodule of a word of crossings that fit is a type DA bimodule, adapted to its arcs with
operations of degree minus one. -/
theorem crossingWord_isDABimodule_and_hasDegree : ∀ {st : List (Bool × ℕ)},
    (∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) → (crossingWord m k S st).IsDABimodule ∧
      ∀ g as h b, coeff ((crossingWord m k S st).op g as h) b ≠ 0 →
        HasDegree (crossingWord m k S st) (crossingWordArcs st) (crossingWordGrading st) (-1) g
          (inputWeight as) (wordDegree as) h b := by
  intro st
  induction st with
  | nil =>
    intro hst
    refine ⟨straight_isDABimodule, fun g as h b hb => ?_⟩
    exact crossingWord_degree_of_isDABimodule straight_isDABimodule hst hb
  | cons x st ih =>
    intro hst
    obtain ⟨hB, hdeg⟩ := ih fun y hy => hst y (List.mem_cons_of_mem _ hy)
    have hst' : ∀ y ∈ st, 1 ≤ y.2 ∧ y.2 + 1 ≤ m := fun y hy => hst y (List.mem_cons_of_mem _ hy)
    have hA := (laws_of_hasDegree (crossingWordArcs_isOrientedMatching hst')
      (fun g p _ => crossingWordGrading_arc st g p) (crossingWord_alexander hst') hdeg).2.2
    have hB' : (crossingWord m k S (x :: st)).IsDABimodule :=
      (settled_of_through hB hA (runsThrough_crossingWordArcs st)).isDABimodule_box
        (crossingOf_isDABimodule x.1) hB
    exact ⟨hB', fun g as h b hb => crossingWord_degree_of_isDABimodule hB' hst hb⟩

/-- The bimodule of a word of crossings that fit is a type DA bimodule. -/
theorem crossingWord_isDABimodule {st : List (Bool × ℕ)}
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m) : (crossingWord m k S st).IsDABimodule :=
  (crossingWord_isDABimodule_and_hasDegree hst).1

/-- The operations of a word of crossings have degree minus one. -/
theorem crossingWord_hasDegree {st : List (Bool × ℕ)} (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ m)
    (g : (crossingWord m k S st).Gen) (as : List (PureElement m k S))
    (h : (crossingWord m k S st).Gen) (b : PureElement m k (upwardBelow st S))
    (hb : coeff ((crossingWord m k S st).op g as h) b ≠ 0) :
    HasDegree (crossingWord m k S st) (crossingWordArcs st) (crossingWordGrading st) (-1) g
      (inputWeight as) (wordDegree as) h b :=
  (crossingWord_isDABimodule_and_hasDegree hst).2 g as h b hb

/-- A word of `n` crossings takes at most `2 ^ n` inputs. -/
theorem crossingWord_length : ∀ (st : List (Bool × ℕ)) (g : (crossingWord m k S st).Gen)
    (as : List (PureElement m k S)) (h : (crossingWord m k S st).Gen),
    2 ^ st.length < as.length → (crossingWord m k S st).op g as h = 0
  | [], g, as, h, hlen => by
    rw [List.length_nil, pow_zero] at hlen
    exact straight_op_of_length (show as.length ≠ 1 by omega) g h
  | x :: st, g, as, h, hlen => by
    by_contra hne
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    obtain ⟨steps, hfl, hpath, hX⟩ := exists_steps_of_box hb
    have h2 : ((crossingWord m k S st).outputsOf steps).length ≤ 2 := by
      by_contra hl
      rw [crossingOf_length x.1 _ _ _ (by omega)] at hX
      exact hX rfl
    have hle := path_induction (fun _ a l _ => a.length ≤ 2 ^ st.length * l.length)
      (fun _ => by simp)
      (fun g' a c z v l _ hc hv => by
        have : a.length ≤ 2 ^ st.length := by
          by_contra hl
          rw [crossingWord_length st g' a z (by omega)] at hc
          exact hc rfl
        simp only [List.length_append, List.length_cons, Nat.mul_add, mul_one]
        omega)
      steps _ _ hpath
    rw [hfl] at hle
    rw [List.length_cons, pow_succ] at hlen
    exact absurd (hle.trans (Nat.mul_le_mul_left _ h2)) (by omega)

namespace DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A cone without a map takes no more inputs than its parts. -/
theorem cone_length {N : ℕ} (hP : ∀ x as y, N < as.length → P.op x as y = 0)
    (hQ : ∀ x as y, N < as.length → Q.op x as y = 0) (x : (coneOf P Q 0).Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : (coneOf P Q 0).Gen)
    (h : (coneOf P Q 0).op x as y ≠ 0) : as.length ≤ N := by
  by_contra hl
  rcases x with x | x <;> rcases y with y | y
  exacts [h (hP x as y (by omega)), h rfl, h rfl, h (hQ x as y (by omega))]

end DAOperations

/-- A cone without a map has operations of degree minus one when both parts have. -/
theorem Duality.hasDegree_cone {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {grP : P.Gen → ℕ ⊕ ℕ → ℚ}
    {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (hP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      HasDegree P W grP (-1) x (inputWeight as) (wordDegree as) y b)
    (hQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      HasDegree Q W grQ (-1) x (inputWeight as) (wordDegree as) y b)
    (x : (coneOf P Q 0).Gen) (as : List (PureElement m₁ k₁ S₁)) (y : (coneOf P Q 0).Gen)
    (b : PureElement m₂ k₂ S₂) (hb : coeff ((coneOf P Q 0).op x as y) b ≠ 0) :
    HasDegree (coneOf P Q 0) W (Sum.elim grP grQ) (-1) x (inputWeight as) (wordDegree as) y b := by
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨l, r, hm, hbal⟩ := hP x as y b hb
    refine ⟨l, r, ?_, hbal⟩
    change b.maslov + (P.maslov y + 1) = P.maslov x + 1 + _ + _
    linarith
  · exact absurd rfl hb
  · exact absurd rfl hb
  · obtain ⟨l, r, hm, hbal⟩ := hQ x as y b hb
    exact ⟨l, r, hm, hbal⟩

end BorderedKnot
