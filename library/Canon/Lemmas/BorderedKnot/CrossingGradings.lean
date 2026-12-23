/-
The units, idempotents and gradings of the bimodule of a positive crossing.
-/
import Canon.BorderedKnot.Crossing
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The laws of a positive crossing other than the structure equation

The terms of the operations of a positive crossing, their Maslov and Alexander degrees, the
balance on the two arcs, and the behaviour on idempotents.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.positiveCrossing_coeff_cases`: the terms of the operations.
* `BorderedKnot.positiveCrossing_isDABimodule_of_structure_eq`: the laws, given the structure
  equation.
* `BorderedKnot.positiveCrossing_isGradedBy`: the grading by the arcs.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

variable {m k i : ℕ} {S : Finset ℕ}

/-- The terms of an element given by total weights. -/
theorem eq_of_coeff_pureOf {x y : IdemState m k} {T : ℕ → ℤ} {J : Finset ℕ}
    {b : PureElement m k S} (h : coeff (pureOf x y T J) b ≠ 0) :
    b.left = x ∧ b.right = y ∧ b.gens = J ∧ ∀ t, (b.totalWeight t : ℤ) = T t := by
  unfold pureOf at h
  split_ifs at h with hT
  · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData (eq_some_of_coeff_ne_zero h)
    refine ⟨e1, e2, e4, fun t => ?_⟩
    have := hT t
    simp only [PureElement.totalWeight, e3, e4]
    split_ifs at this ⊢ <;> push_cast <;> omega
  · exact absurd rfl h

/-- A term of a sum is a term of a summand. -/
theorem coeff_add_ne_zero {a a' : SliceAlgebra m k S} {b : PureElement m k S}
    (h : coeff (a + a') b ≠ 0) : coeff a b ≠ 0 ∨ coeff a' b ≠ 0 := by
  by_contra hn
  simp only [not_or, not_not] at hn
  refine h ?_
  rw [coeff_eq] at hn ⊢
  rw [map_add, Finsupp.add_apply, hn.1, ← coeff_eq, hn.2, add_zero]

/-- The change of the weight at a position of a crossing from one corner to another. -/
def crossingShift (i : ℕ) (A B : Corner) (t : ℕ) : ℤ :=
  if t = i then (A.grading.1 - B.grading.1) / 2
  else if t = i + 1 then (A.grading.2 - B.grading.2) / 2 else 0

/-- Where the terms of the operations of a positive crossing come from, with the number of
exterior generators they consume. -/
theorem positiveCrossing_coeff_cases {X Y : CrossingState m k i}
    {as : List (PureElement m k S)} {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) :
    Composable X.upper as Y.upper ∧ b.left = X.lower ∧ b.right = Y.lower ∧
      (∀ t, (b.totalWeight t : ℤ) =
        inputWeight as (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) ∧
      ∃ d : ℕ, b.gens.card + d = (as.map fun a => a.gens.card).sum ∧
        ((as = [] ∧ d = 0 ∧ (X.corner = .west ∨ X.corner = .east) ∧ Y.corner = .south) ∨
          (as.length = 1 ∧ d = 0 ∧ (X.corner = .south ↔ Y.corner = .south)) ∨
          (as.length = 1 ∧ d = 1 ∧ X.corner = .south ∧ Y.corner ≠ .south) ∨
          (as.length = 2 ∧ d = 0 ∧ X.corner = .south ∧ Y.corner ≠ .south)) := by
  classical
  simp only [positiveCrossing] at h
  by_cases hc : Composable X.upper as Y.upper
  swap
  · rw [if_neg hc] at h
    exact absurd rfl h
  rw [if_pos hc] at h
  refine ⟨hc, ?_⟩
  have hout : ∀ (T : ℕ → ℕ) (J drop : Finset ℕ), (∀ t, T t = inputWeight as t) →
      coeff (crossingOutput (S := S) i X Y T J drop) b ≠ 0 →
      b.left = X.lower ∧ b.right = Y.lower ∧ (∀ t, (b.totalWeight t : ℤ) =
        inputWeight as (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) ∧
        b.gens.card = (J \ drop).card := by
    intro T J drop hT hb
    obtain ⟨e1, e2, e3, e4⟩ := eq_of_coeff_pureOf hb
    refine ⟨e1, e2, fun t => (e4 t).trans (by rw [hT]; rfl), ?_⟩
    rw [e3, Finset.card_image_of_injective _ (Equiv.injective _)]
  rcases as with _ | ⟨a, _ | ⟨a', _ | ⟨a'', r⟩⟩⟩
  · dsimp only at h
    split_ifs at h with hXY
    · obtain ⟨e1, e2, e3, e4⟩ := hout _ _ _ (fun t => by simp [inputWeight]) h
      exact ⟨e1, e2, e3, 0, by simp [e4], Or.inl ⟨rfl, rfl, hXY⟩⟩
    · exact absurd rfl h
  · dsimp only [crossingOne] at h
    have hT : ∀ t, a.totalWeight t = inputWeight [a] t := fun t => by simp [inputWeight]
    have hdrop : ∀ j, j ∈ a.gens →
        coeff (crossingOutput (S := S) i X Y a.totalWeight a.gens {j}) b ≠ 0 →
        X.corner = .south → Y.corner ≠ .south →
        b.left = X.lower ∧ b.right = Y.lower ∧ (∀ t, (b.totalWeight t : ℤ) =
          inputWeight [a] (Equiv.swap i (i + 1) t) + crossingShift i X.corner Y.corner t) ∧
        ∃ d : ℕ, b.gens.card + d = ([a].map fun a => a.gens.card).sum ∧
          (([a] = [] ∧ d = 0 ∧ (X.corner = .west ∨ X.corner = .east) ∧ Y.corner = .south) ∨
            ([a].length = 1 ∧ d = 0 ∧ (X.corner = .south ↔ Y.corner = .south)) ∨
            ([a].length = 1 ∧ d = 1 ∧ X.corner = .south ∧ Y.corner ≠ .south) ∨
            ([a].length = 2 ∧ d = 0 ∧ X.corner = .south ∧ Y.corner ≠ .south)) := by
      intro j hj hb hX hY
      obtain ⟨e1, e2, e3, e4⟩ := hout _ _ _ hT hb
      refine ⟨e1, e2, e3, 1, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hX, hY⟩))⟩
      rw [e4, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hj]
      have := Finset.card_pos.2 ⟨j, hj⟩
      simp
      omega
    by_cases hX : X.corner = .south
    · rw [if_pos hX] at h
      by_cases hY : Y.corner = .south
      · rw [if_pos hY] at h
        split_ifs at h
        · obtain ⟨e1, e2, e3, e4⟩ := hout _ _ _ hT h
          exact ⟨e1, e2, e3, 0, by simp [e4], Or.inr (Or.inl ⟨rfl, rfl, iff_of_true hX hY⟩)⟩
        · exact absurd rfl h
      · rw [if_neg hY] at h
        rcases coeff_add_ne_zero h with h | h <;> split_ifs at h with hj <;>
          first | exact hdrop _ hj.1 h hX hY | exact absurd rfl h
    · rw [if_neg hX] at h
      split_ifs at h with hmv
      · obtain ⟨e1, e2, e3, e4⟩ := hout _ _ _ hT h
        refine ⟨e1, e2, e3, 0, by simp [e4],
          Or.inr (Or.inl ⟨rfl, rfl, iff_of_false hX fun hY => ?_⟩)⟩
        rw [hY] at hmv
        revert hmv hX
        cases X.corner <;> simp [crossingMoves]
      · exact absurd rfl h
  · dsimp only [crossingTwo] at h
    split_ifs at h with hcond
    · obtain ⟨hX, hY, hd, -⟩ := hcond
      obtain ⟨e1, e2, e3, e4⟩ := hout _ _ _ (fun t => by simp [inputWeight]) h
      refine ⟨e1, e2, e3, 0, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hX, hY⟩))⟩
      simp [e4, Finset.card_union_of_disjoint hd]
    · exact absurd rfl h
  · exact absurd rfl h

/-- The upward points below a crossing are those above it with the two positions exchanged. -/
theorem mem_image_swap {t : ℕ} :
    t ∈ S.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) t ∈ S := by
  conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) t]
  exact (Equiv.injective _).mem_finset_image

/-- The exchange of the two positions keeps the points of the slice. -/
theorem swap_mem_Icc (hi : 1 ≤ i) (him : i + 1 ≤ m) {t : ℕ} (ht : t ∈ Finset.Icc 1 m) :
    Equiv.swap i (i + 1) t ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc] at ht ⊢
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The Maslov gradings of the inputs add up. -/
theorem sum_maslov_eq (as : List (PureElement m k S)) :
    (as.map PureElement.maslov).sum = ((as.map fun a => a.gens.card).sum : ℕ) -
      ∑ t ∈ S ∩ Finset.Icc 1 m, (inputWeight as t : ℤ) := by
  induction as with
  | nil => simp [inputWeight]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, PureElement.maslov, inputWeight, Nat.cast_add,
      Finset.sum_add_distrib]
    ring

/-- The Maslov contribution of a corner changes with the shift of the weights by one when the
corner enters or leaves the southern one. -/
theorem maslov_add_shift (T : Finset ℕ) (i : ℕ) (A B : Corner) :
    B.maslov T i - ((if i ∈ T then (A.grading.1 - B.grading.1) / 2 else 0) +
        if i + 1 ∈ T then (A.grading.2 - B.grading.2) / 2 else 0) =
      A.maslov T i + ((if A = .south then 1 else 0) - if B = .south then 1 else 0) := by
  by_cases h1 : i ∈ T <;> by_cases h2 : i + 1 ∈ T <;> cases A <;> cases B <;>
    simp [Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign, Corner.grading, h1, h2]

/-- The operations of a positive crossing have the Maslov degree of their number of inputs. -/
theorem positiveCrossing_maslov {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) :
    b.maslov + Y.corner.maslov (S.image (Equiv.swap i (i + 1))) i =
      X.corner.maslov (S.image (Equiv.swap i (i + 1))) i + (as.map PureElement.maslov).sum +
        as.length - 1 := by
  classical
  obtain ⟨hi, him⟩ := X.2.1
  obtain ⟨-, -, -, hw, d, hd, hcase⟩ := positiveCrossing_coeff_cases h
  have hsub : S.image (Equiv.swap i (i + 1)) ∩ Finset.Icc 1 m =
      (S ∩ Finset.Icc 1 m).image (Equiv.swap i (i + 1)) := by
    ext t
    simp only [Finset.mem_inter, mem_image_swap]
    exact and_congr_right fun _ => ⟨swap_mem_Icc hi him,
      fun h => Equiv.swap_apply_self i (i + 1) t ▸ swap_mem_Icc hi him h⟩
  have hin : ∑ t ∈ S.image (Equiv.swap i (i + 1)) ∩ Finset.Icc 1 m,
      (inputWeight as (Equiv.swap i (i + 1) t) : ℤ) =
        ∑ t ∈ S ∩ Finset.Icc 1 m, (inputWeight as t : ℤ) := by
    rw [hsub, Finset.sum_image (Equiv.injective _).injOn]
    simp only [Equiv.swap_apply_self]
  have hshift : ∀ t, crossingShift i X.corner Y.corner t =
      (if t = i then (X.corner.grading.1 - Y.corner.grading.1) / 2 else 0) +
        (if t = i + 1 then (X.corner.grading.2 - Y.corner.grading.2) / 2 else 0) := fun t => by
    unfold crossingShift
    split_ifs <;> omega
  have hm : b.maslov = b.gens.card - ∑ t ∈ S ∩ Finset.Icc 1 m, (inputWeight as t : ℤ) -
      ((if i ∈ S.image (Equiv.swap i (i + 1)) then
          (X.corner.grading.1 - Y.corner.grading.1) / 2 else 0) +
        (if i + 1 ∈ S.image (Equiv.swap i (i + 1)) then
          (X.corner.grading.2 - Y.corner.grading.2) / 2 else 0)) := by
    rw [PureElement.maslov, Finset.sum_congr rfl fun t _ => hw t, Finset.sum_add_distrib, hin,
      Finset.sum_congr rfl fun t _ => hshift t, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_inter, Finset.mem_Icc, show 1 ≤ i ∧ i ≤ m by omega,
      show 1 ≤ i + 1 ∧ i + 1 ≤ m by omega, and_self, and_true]
    ring
  rw [hm, sum_maslov_eq, ← hd, Nat.cast_add]
  have hjump := maslov_add_shift (S.image (Equiv.swap i (i + 1))) i X.corner Y.corner
  obtain ⟨rfl, hd0, hh, hY⟩ | ⟨hl, hd0, hh⟩ | ⟨hl, hd0, hX, hY⟩ | ⟨hl, hd0, hX, hY⟩ := hcase
  · rw [if_neg (show X.corner ≠ .south by rcases hh with hh | hh <;> simp [hh]), if_pos hY] at hjump
    subst hd0
    simp only [List.length_nil, Nat.cast_zero]
    linarith
  · by_cases hX : X.corner = .south
    · rw [if_pos hX, if_pos (hh.1 hX)] at hjump
      omega
    · rw [if_neg hX, if_neg (mt hh.2 hX)] at hjump
      omega
  · rw [if_pos hX, if_neg hY] at hjump
    omega
  · rw [if_pos hX, if_neg hY] at hjump
    omega

/-- The refined grading of a corner on the arcs of a crossing. -/
def crossingGrading (S : Finset ℕ) (i : ℕ) (q : Corner) : ℕ ⊕ ℕ → ℚ :=
  let f : ℕ → ℚ := fun t =>
    (if t = i then (if i ∈ S then -(q.grading.1 : ℚ) else q.grading.1) / 4 else 0) +
      if t = i + 1 then (if i + 1 ∈ S then -(q.grading.2 : ℚ) else q.grading.2) / 4 else 0
  Sum.elim f fun t => f (Equiv.swap i (i + 1) t)

/-- The refined grading is constant on the arcs. -/
theorem crossingGrading_arc (T : Finset ℕ) (q : Corner) (p : ℕ ⊕ ℕ) :
    crossingGrading T i q (crossingArcs i p) = crossingGrading T i q p := by
  rcases p with t | t <;> simp [crossingGrading, crossingArcs, Equiv.swap_apply_self]

/-- The Alexander grading of a corner is the sum of the refined grading over the arcs. -/
theorem alexander_eq_sum_crossingGrading (hi : 1 ≤ i) (him : i + 1 ≤ m) (T : Finset ℕ)
    (q : Corner) :
    q.alexander T i = (∑ p ∈ boundaryPoints m m, crossingGrading T i q p) / 2 := by
  have hsum : ∀ g : ℕ → ℚ, ∑ t ∈ Finset.Icc 1 m, g (Equiv.swap i (i + 1) t) =
      ∑ t ∈ Finset.Icc 1 m, g t := fun g =>
    Finset.sum_nbij' (Equiv.swap i (i + 1)) (Equiv.swap i (i + 1))
      (fun t ht => swap_mem_Icc hi him ht) (fun t ht => swap_mem_Icc hi him ht)
      (fun t _ => Equiv.swap_apply_self _ _ t) (fun t _ => Equiv.swap_apply_self _ _ t)
      fun _ _ => rfl
  simp only [boundaryPoints, Finset.sum_disjSum, crossingGrading, Sum.elim_inl, Sum.elim_inr]
  rw [hsum fun t => (if t = i then (if i ∈ T then -(q.grading.1 : ℚ) else q.grading.1) / 4
      else 0) + if t = i + 1 then (if i + 1 ∈ T then -(q.grading.2 : ℚ) else q.grading.2) / 4
      else 0]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc,
    show 1 ≤ i ∧ i ≤ m by omega, show 1 ≤ i + 1 ∧ i + 1 ≤ m by omega, and_self, if_true,
    Corner.alexander]
  ring

/-- The two strands of a crossing join each point to the exchanged point of the other line. -/
theorem crossing_isOrientedMatching (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    IsOrientedMatching m (S.image (Equiv.swap i (i + 1))) m S (crossingArcs i) := by
  rintro (t | t) hp
  · simp only [boundaryPoints, Finset.inl_mem_disjSum] at hp
    refine ⟨by simpa [crossingArcs, boundaryPoints] using swap_mem_Icc hi him hp,
      by simp [crossingArcs, Equiv.swap_apply_self], by simp [crossingArcs], ?_⟩
    simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, IsUpward, mem_image_swap]
    simp
  · simp only [boundaryPoints, Finset.inr_mem_disjSum] at hp
    refine ⟨by simpa [crossingArcs, boundaryPoints] using swap_mem_Icc hi him hp,
      by simp [crossingArcs, Equiv.swap_apply_self], by simp [crossingArcs], ?_⟩
    simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, IsUpward, mem_image_swap,
      Equiv.swap_apply_self]
    simp

/-- The refined gradings and the weights balance on the arcs of a positive crossing. -/
theorem positiveCrossing_balance {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) :
    ∀ p ∈ boundaryPoints m m,
      let σ : ℕ ⊕ ℕ → ℚ :=
        Sum.elim (fun t => if t ∈ S.image (Equiv.swap i (i + 1)) then -1 else 1)
          (fun t => if t ∈ S then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
      crossingGrading (S.image (Equiv.swap i (i + 1))) i X.corner p +
          (σ p * inp p + σ (crossingArcs i p) * inp (crossingArcs i p)) =
        crossingGrading (S.image (Equiv.swap i (i + 1))) i Y.corner p +
          (σ p * out p + σ (crossingArcs i p) * out (crossingArcs i p)) := by
  classical
  obtain ⟨-, -, -, hw, -⟩ := positiveCrossing_coeff_cases h
  have hhalf : ∀ A B : Corner,
      (((A.grading.1 - B.grading.1) / 2 : ℤ) : ℚ) = ((A.grading.1 : ℚ) - B.grading.1) / 2 ∧
        (((A.grading.2 - B.grading.2) / 2 : ℤ) : ℚ) = ((A.grading.2 : ℚ) - B.grading.2) / 2 := by
    intro A B
    cases A <;> cases B <;> norm_num [Corner.grading]
  have key : ∀ t, crossingGrading (S.image (Equiv.swap i (i + 1))) i X.corner (Sum.inl t) +
      (if Equiv.swap i (i + 1) t ∈ S then -1 else 1) *
        ((inputWeight as (Equiv.swap i (i + 1) t) : ℚ) / 2) =
      crossingGrading (S.image (Equiv.swap i (i + 1))) i Y.corner (Sum.inl t) +
        (if t ∈ S.image (Equiv.swap i (i + 1)) then -1 else 1) *
          ((b.totalWeight t : ℚ) / 2) := by
    intro t
    have e : (b.totalWeight t : ℚ) = (inputWeight as (Equiv.swap i (i + 1) t) : ℚ) +
        (crossingShift i X.corner Y.corner t : ℚ) := by exact_mod_cast hw t
    rw [e]
    simp only [crossingGrading, Sum.elim_inl, crossingShift, ← mem_image_swap]
    by_cases h1 : t = i
    · subst h1
      by_cases hm : t ∈ S.image (Equiv.swap t (t + 1)) <;>
        simp [hm, (hhalf X.corner Y.corner).1] <;> ring
    · by_cases h2 : t = i + 1
      · subst h2
        by_cases hm : i + 1 ∈ S.image (Equiv.swap i (i + 1)) <;>
          simp [hm, (hhalf X.corner Y.corner).2] <;> ring
      · simp [h1, h2]
  rintro (t | t) -
  · simpa [crossingArcs] using key t
  · have := key (Equiv.swap i (i + 1) t)
    simpa [crossingArcs, crossingGrading, Equiv.swap_apply_self] using this

/-- The operations of a positive crossing keep the Alexander grading. -/
theorem positiveCrossing_alexander {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((positiveCrossing m k S i).op X as Y) b ≠ 0) :
    b.alexander + (positiveCrossing m k S i).alexander Y =
      (positiveCrossing m k S i).alexander X + (as.map PureElement.alexander).sum :=
  (positiveCrossing m k S i).alexander_of_balance
    (crossing_isOrientedMatching X.2.1.1 X.2.1.2)
    (fun Z => crossingGrading (S.image (Equiv.swap i (i + 1))) i Z.corner)
    (fun Z => alexander_eq_sum_crossingGrading Z.2.1.1 Z.2.1.2 _ _) X Y as b
    (positiveCrossing_balance h)

/-- Two partial Kauffman states with the same corner and upper state are equal. -/
theorem crossingState_ext {X Y : CrossingState m k i} (h1 : X.corner = Y.corner)
    (h2 : X.upper = Y.upper) : X = Y :=
  Subtype.ext (Prod.ext h1 h2)

/-- An idempotent acts as the identity on a positive crossing. -/
theorem positiveCrossing_unit_self (X : CrossingState m k i) :
    (positiveCrossing m k S i).op X [PureElement.idem X.upper] X =
      basisElem (PureElement.idem X.lower) := by
  classical
  have hout : crossingOutput (S := S) i X X
      (PureElement.totalWeight (PureElement.idem (S := S) X.upper))
      (PureElement.idem (S := S) X.upper).gens ∅ = basisElem (PureElement.idem X.lower) := by
    unfold crossingOutput
    rw [SliceAlgebra.pureOf_eq _ _ _ (fun _ => 0)]
    · rw [show ((PureElement.idem (S := S) X.upper).gens \ ∅).image (Equiv.swap i (i + 1)) =
        (PureElement.idem (S := S.image (Equiv.swap i (i + 1))) X.lower).gens from by
          simp [PureElement.idem]]
      exact congrArg ofOption (PureElement.ofData_self (PureElement.idem X.lower))
    · intro t
      simp [PureElement.totalWeight, PureElement.idem]
  simp only [positiveCrossing]
  rw [if_pos ⟨rfl, rfl⟩]
  unfold crossingOne
  have hw : ∀ t, (PureElement.idem (S := S) X.upper).weight t = 0 := fun _ => rfl
  by_cases hX : X.corner = .south
  · simp only [hX, if_true, hw]
    exact hout
  · simp only [hX, if_false, hw]
    rw [if_pos]
    · exact hout
    · revert hX
      cases X.corner <;> simp [crossingMoves]

/-- An idempotent takes a generator of a positive crossing to no other one. -/
theorem positiveCrossing_unit_other (X Y : CrossingState m k i) (hXY : X ≠ Y) :
    (positiveCrossing m k S i).op X [PureElement.idem X.upper] Y = 0 := by
  classical
  simp only [positiveCrossing]
  by_cases hc : Composable X.upper [PureElement.idem (S := S) X.upper] Y.upper
  swap
  · exact if_neg hc
  rw [if_pos hc]
  have hu : X.upper = Y.upper := hc.2
  have hq : X.corner ≠ Y.corner := fun h => hXY (crossingState_ext h hu)
  unfold crossingOne
  have hw : ∀ t, (PureElement.idem (S := S) X.upper).weight t = 0 := fun _ => rfl
  have hg : (PureElement.idem (S := S) X.upper).gens = ∅ := rfl
  simp only [hw, hg, Finset.notMem_empty, false_and, if_false, add_zero]
  by_cases hX : X.corner = .south
  · rw [if_pos hX, if_neg fun hY => hq (hX.trans hY.symm)]
  · rw [if_neg hX, if_neg]
    have fX : X.corner.Fits i X.upper.1 := X.2.2
    have fY : Y.corner.Fits i X.upper.1 := hu ▸ Y.2.2
    revert hX hq fX fY
    cases X.corner <;> cases Y.corner <;> simp +contextual [crossingMoves, Corner.Fits]

/-- An idempotent among several inputs gives zero on a positive crossing. -/
theorem positiveCrossing_unit_among (X : CrossingState m k i) (as : List (PureElement m k S))
    (Y : CrossingState m k i) (hl : 2 ≤ as.length) (hs : ∃ s, PureElement.idem s ∈ as) :
    (positiveCrossing m k S i).op X as Y = 0 := by
  classical
  simp only [positiveCrossing]
  by_cases hc : Composable X.upper as Y.upper
  swap
  · exact if_neg hc
  rw [if_pos hc]
  obtain ⟨s, hs⟩ := hs
  rcases as with _ | ⟨a, _ | ⟨a', _ | ⟨a'', r⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hl
  · omega
  · omega
  · dsimp only [crossingTwo]
    rw [if_neg]
    rintro ⟨-, -, -, hne, hcond⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hne (compare_eq_iff_eq.2 rfl)
    · rcases hcond with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2 (by simp [PureElement.idem])
      · exact hne (by simpa [PureElement.idem] using h1)
  · rfl

/-- The bimodule of a positive crossing is a type DA bimodule, given its structure equation. -/
theorem positiveCrossing_isDABimodule_of_structure_eq
    (h : ∀ X as Y, (positiveCrossing m k S i).relation X as Y = 0) :
    (positiveCrossing m k S i).IsDABimodule where
  outgoing X as Y b hb :=
    ⟨(positiveCrossing_coeff_cases hb).2.1, (positiveCrossing_coeff_cases hb).2.2.1⟩
  incoming X as Y hne := by
    by_contra hn
    exact hne (if_neg hn)
  unit_self := positiveCrossing_unit_self
  unit_other := positiveCrossing_unit_other
  unit_among := positiveCrossing_unit_among
  maslov_op X as Y b hb := positiveCrossing_maslov hb
  alexander_op X as Y b hb := positiveCrossing_alexander hb
  structure_eq := h

/-- The bimodule of a positive crossing is graded by its one-manifold. -/
theorem positiveCrossing_isGradedBy (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    (positiveCrossing m k S i).IsGradedBy (crossingArcs i) :=
  ⟨crossing_isOrientedMatching hi him, fun _ _ _ _ hb => positiveCrossing_maslov hb,
    fun Z => crossingGrading (S.image (Equiv.swap i (i + 1))) i Z.corner,
    fun _ p _ => crossingGrading_arc _ _ p,
    fun Z => alexander_eq_sum_crossingGrading Z.2.1.1 Z.2.1.2 _ _,
    fun _ _ _ _ hb => positiveCrossing_balance hb⟩

end BorderedKnot
