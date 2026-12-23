/-
Crossings of plane diagrams: finiteness, the two branches, the sign.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.DoublePoints

/-!
# Crossings of a plane diagram

Basic facts about the crossings of a `Diagram.PlaneDiagram`.

* `Diagram.PlaneDiagram.finite_crossings`: a plane diagram has finitely many crossings.
* `Diagram.PlaneDiagram.sameParam_or_sameParam`: only two points of the circles lie over a
  crossing.
* `Diagram.PlaneDiagram.localWrithe_of_over`: the local writhe at a crossing is the sign of the
  determinant of the tangent vectors of the upper and the lower branch; it is `1` or `-1` at a
  crossing (`Diagram.PlaneDiagram.localWrithe_eq_one_or_neg_one`) and `0` elsewhere
  (`Diagram.PlaneDiagram.localWrithe_eq_zero`).
* `Diagram.PlaneDiagram.crossings_eq_empty_iff`, `Diagram.PlaneDiagram.crossingNumber_eq_zero_iff`:
  diagrams without crossings.
* `Diagram.PlaneDiagram.writhe_eq_sub`: the writhe is the number of positive crossings minus the
  number of negative crossings; `Diagram.PlaneDiagram.abs_writhe_le_crossingNumber` and
  `Diagram.PlaneDiagram.writhe_emod_two` compare it with the number of crossings.
-/

open Set

namespace Diagram

variable {n : ℕ}

/-- Every parameter point is the same point of the circles as itself. -/
theorem SameParam.refl (i : Fin n) (s : ℝ) : SameParam i i s s :=
  ⟨rfl, 0, by simp⟩

/-- Being the same point of the circles is symmetric. -/
theorem SameParam.symm {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) : SameParam j i t s := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, -k, by push_cast; linarith⟩

/-- Being the same point of the circles is transitive. -/
theorem SameParam.trans {i j k : Fin n} {s t u : ℝ} (h : SameParam i j s t)
    (h' : SameParam j k t u) : SameParam i k s u := by
  obtain ⟨rfl, a, ha⟩ := h
  obtain ⟨rfl, b, hb⟩ := h'
  exact ⟨rfl, a + b, by push_cast; linarith⟩

/-- Being the same point of the circles is symmetric, as an equivalence. -/
theorem sameParam_comm {i j : Fin n} {s t : ℝ} : SameParam i j s t ↔ SameParam j i t s :=
  ⟨SameParam.symm, SameParam.symm⟩

/-- The determinant of two plane vectors changes sign when they are exchanged. -/
theorem planeDet_swap (u v : EuclideanSpace ℝ (Fin 2)) : planeDet v u = -planeDet u v := by
  simp only [planeDet]
  ring

/-- The determinant of two linearly independent plane vectors is not zero. -/
theorem planeDet_ne_zero_of_linearIndependent {u v : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![u, v]) : planeDet u v ≠ 0 := by
  intro h0
  simp only [planeDet] at h0
  rw [LinearIndependent.pair_iff] at h
  have key : (v 1) • u + (-(u 1)) • v = 0 ∧ (v 0) • u + (-(u 0)) • v = 0 := by
    constructor
    · ext i
      fin_cases i
      · simp
        linarith
      · simp
        ring
    · ext i
      fin_cases i
      · simp
        ring
      · simp
        linarith
  obtain ⟨h1, h2⟩ := h _ _ key.1
  obtain ⟨h3, h4⟩ := h _ _ key.2
  have hu : u = 0 := by
    ext i
    fin_cases i
    · simpa using h4
    · simpa using h2
  have := h 1 0 (by simp [hu])
  exact one_ne_zero this.1

namespace PlaneDiagram

/-- The same point of the circles has the same image under a diagram. -/
theorem apply_eq_of_sameParam (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : D i s = D j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact (D.periodic i).int_mul k t

/-- The tangent vector of a diagram depends only on the point of the circles. -/
theorem deriv_eq_of_sameParam (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : deriv (D i) s = deriv (D j) t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  have hfun : (fun x => D i (x + k * (2 * Real.pi))) = D i := by
    funext x
    exact (D.periodic i).int_mul k x
  rw [hs, ← deriv_comp_add_const, hfun]

/-- The choice of overcrossings depends only on the point of the circles. -/
theorem over_iff_of_sameParam (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : D.IsOver i s ↔ D.IsOver j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  have hnat : ∀ (m : ℕ) (x : ℝ), D.IsOver i (x + m * (2 * Real.pi)) ↔ D.IsOver i x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have : x + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = x + m * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [this, D.isOver_periodic, ih]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact_mod_cast hnat m t
  · have := hnat m (t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    rw [← this]
    have h2 : t + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + m * (2 * Real.pi) = t := by
      push_cast
      ring
    rw [h2]

/-- A plane diagram has only finitely many crossings. -/
theorem finite_crossings (D : PlaneDiagram n) : D.crossings.Finite :=
  finite_doublePoints (ι := Fin n) (f := D.toFun) (T := 2 * Real.pi) (by positivity)
    (fun i => (D.contDiff i).of_le (by exact_mod_cast le_top)) D.periodic' D.deriv_ne_zero'
    D.transversal'

/-! ### The two branches through a crossing and its sign -/

/-- Membership in the set of crossings, spelled out. -/
theorem mem_crossings_iff (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ D.crossings ↔ ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t := Iff.rfl

/-- A double point of a diagram is a crossing. -/
theorem mem_crossings (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) : D i s ∈ D.crossings :=
  ⟨i, j, s, t, rfl, h.symm, hne⟩

/-- Only two points of the circles lie over a crossing: a third parameter point with the same
image is one of the two branches. -/
theorem sameParam_or_sameParam (D : PlaneDiagram n) {i j k : Fin n} {s t u : ℝ}
    (h : D i s = D j t) (hk : D k u = D i s) (hne : ¬ SameParam i j s t) :
    SameParam k i u s ∨ SameParam k j u t := by
  rcases D.no_triple hk h with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 hne
  · exact Or.inr h1

/-- The two branches through a crossing: the upper one is not the lower one. -/
theorem not_sameParam_of_over (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (ho : D.IsOver i s)
    (hu : ¬ D.IsOver j t) : ¬ SameParam i j s t :=
  fun h => hu ((D.over_iff_of_sameParam h).1 ho)

/-- At a crossing the tangent vectors of the two branches have a nonzero determinant. -/
theorem planeDet_deriv_ne_zero (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) : planeDet (deriv (D i) s) (deriv (D j) t) ≠ 0 :=
  planeDet_ne_zero_of_linearIndependent (D.transversal h hne)

/-- At a crossing, the determinant of the tangent vectors of the upper and of the lower branch
does not depend on the parameters used for the two branches. -/
theorem planeDet_eq_of_over (D : PlaneDiagram n) {i j i' j' : Fin n} {s t s' t' : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) (ho : D.IsOver i s)
    (h1 : D i' s' = D i s) (h2 : D j' t' = D i s) (ho' : D.IsOver i' s') (hu' : ¬ D.IsOver j' t') :
    planeDet (deriv (D i') s') (deriv (D j') t') = planeDet (deriv (D i) s) (deriv (D j) t) := by
  have hu : ¬ D.IsOver j t := (D.isOver_xor h hne).1 ho
  have hi : SameParam i' i s' s := by
    rcases D.sameParam_or_sameParam h h1 hne with h3 | h3
    · exact h3
    · exact absurd ((D.over_iff_of_sameParam h3).1 ho') hu
  have hj : SameParam j' j t' t := by
    rcases D.sameParam_or_sameParam h h2 hne with h3 | h3
    · exact absurd ((D.over_iff_of_sameParam h3).2 ho) hu'
    · exact h3
  rw [D.deriv_eq_of_sameParam hi, D.deriv_eq_of_sameParam hj]

/-- The local writhe at a crossing is `1` if the determinant of the tangent vector of the upper
branch and the tangent vector of the lower branch is positive, and `-1` otherwise. -/
theorem localWrithe_of_over (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) :
    D.localWrithe (D i s) =
      if 0 < planeDet (deriv (D i) s) (deriv (D j) t) then 1 else -1 := by
  have hu : ¬ D.IsOver j t := (D.isOver_xor h hne).1 ho
  have hd := D.planeDet_deriv_ne_zero h hne
  unfold localWrithe
  by_cases hpos : 0 < planeDet (deriv (D i) s) (deriv (D j) t)
  · rw [if_pos hpos, if_pos ⟨i, j, s, t, rfl, h.symm, ho, hu, hpos⟩]
  · have hneg : planeDet (deriv (D i) s) (deriv (D j) t) < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) hd
    rw [if_neg hpos, if_neg, if_pos ⟨i, j, s, t, rfl, h.symm, ho, hu, hneg⟩]
    rintro ⟨i', j', s', t', h1, h2, ho', hu', hpos'⟩
    rw [D.planeDet_eq_of_over h hne ho h1 h2 ho' hu'] at hpos'
    exact hpos hpos'

/-- The local writhe at a positive crossing. -/
theorem localWrithe_eq_one (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (ho : D.IsOver i s) (hu : ¬ D.IsOver j t)
    (hpos : 0 < planeDet (deriv (D i) s) (deriv (D j) t)) : D.localWrithe (D i s) = 1 := by
  rw [D.localWrithe_of_over h (D.not_sameParam_of_over ho hu) ho, if_pos hpos]

/-- The local writhe at a negative crossing. -/
theorem localWrithe_eq_neg_one (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (ho : D.IsOver i s) (hu : ¬ D.IsOver j t)
    (hneg : planeDet (deriv (D i) s) (deriv (D j) t) < 0) : D.localWrithe (D i s) = -1 := by
  rw [D.localWrithe_of_over h (D.not_sameParam_of_over ho hu) ho, if_neg (not_lt.2 hneg.le)]

/-- The local writhe vanishes at a point that is not a crossing. -/
theorem localWrithe_eq_zero (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ D.crossings) : D.localWrithe p = 0 := by
  unfold localWrithe
  rw [if_neg, if_neg]
  · rintro ⟨i, j, s, t, h1, h2, ho, hu, -⟩
    exact hp ⟨i, j, s, t, h1, h2, D.not_sameParam_of_over ho hu⟩
  · rintro ⟨i, j, s, t, h1, h2, ho, hu, -⟩
    exact hp ⟨i, j, s, t, h1, h2, D.not_sameParam_of_over ho hu⟩

/-- A crossing has an upper and a lower branch. -/
theorem exists_over_of_mem_crossings (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) :
    ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t ∧ D.IsOver i s ∧ ¬ D.IsOver j t := by
  obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
  have h : D i s = D j t := h1.trans h2.symm
  by_cases ho : D.IsOver i s
  · exact ⟨i, j, s, t, h1, h2, hne, ho, (D.isOver_xor h hne).1 ho⟩
  · have ho' : D.IsOver j t := not_not.1 fun hu => ho ((D.isOver_xor h hne).2 hu)
    exact ⟨j, i, t, s, h2, h1, fun h' => hne h'.symm, ho', ho⟩

/-- The local writhe at a crossing is `1` or `-1`. -/
theorem localWrithe_eq_one_or_neg_one (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) : D.localWrithe p = 1 ∨ D.localWrithe p = -1 := by
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, -⟩ := D.exists_over_of_mem_crossings hp
  rw [D.localWrithe_of_over h2.symm hne ho]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Diagrams without crossings -/

/-- A diagram has no crossings exactly when its curves are injective on the circles and pairwise
disjoint. -/
theorem crossings_eq_empty_iff (D : PlaneDiagram n) :
    D.crossings = ∅ ↔ ∀ i j s t, D i s = D j t → SameParam i j s t := by
  constructor
  · intro h i j s t hst
    by_contra hne
    have : D i s ∈ D.crossings := ⟨i, j, s, t, rfl, hst.symm, hne⟩
    rw [h] at this
    exact this
  · intro h
    ext p
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact hne (h i j s t (h1.trans h2.symm))

/-- The number of crossings is zero exactly when there is no crossing. -/
theorem crossingNumber_eq_zero_iff (D : PlaneDiagram n) :
    D.crossingNumber = 0 ↔ D.crossings = ∅ :=
  Set.ncard_eq_zero D.finite_crossings

/-- The empty diagram has no crossings. -/
theorem crossings_of_isEmpty (D : PlaneDiagram 0) : D.crossings = ∅ :=
  D.crossings_eq_empty_iff.2 fun i => i.elim0

/-- The empty diagram has crossing number zero. -/
theorem crossingNumber_of_isEmpty (D : PlaneDiagram 0) : D.crossingNumber = 0 :=
  D.crossingNumber_eq_zero_iff.2 D.crossings_of_isEmpty

/-- A diagram without crossings has writhe zero. -/
theorem writhe_eq_zero_of_crossings_eq_empty (D : PlaneDiagram n) (h : D.crossings = ∅) :
    D.writhe = 0 := by
  unfold writhe
  rw [h]
  exact finsum_mem_empty

/-- A diagram without crossings has no overcrossing. -/
theorem not_over_of_crossings_eq_empty (D : PlaneDiagram n) (h : D.crossings = ∅) (i : Fin n)
    (s : ℝ) : ¬ D.IsOver i s := by
  intro ho
  obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing ho
  have : D i s ∈ D.crossings := ⟨i, j, s, t, rfl, h1.symm, h2⟩
  rw [h] at this
  exact this

/-! ### The writhe as a count of crossings -/

/-- The writhe is the sum of the local writhes over the finite set of crossings. -/
theorem writhe_eq_sum (D : PlaneDiagram n) :
    D.writhe = ∑ p ∈ D.finite_crossings.toFinset, D.localWrithe p :=
  finsum_mem_eq_finite_toFinset_sum _ D.finite_crossings

/-- The number of crossings is the cardinality of the finite set of crossings. -/
theorem crossingNumber_eq_card (D : PlaneDiagram n) :
    D.crossingNumber = D.finite_crossings.toFinset.card :=
  Set.ncard_eq_toFinset_card _ D.finite_crossings

/-- The writhe is the number of positive crossings minus the number of negative crossings. -/
theorem writhe_eq_sub (D : PlaneDiagram n) :
    D.writhe = ({p ∈ D.crossings | D.localWrithe p = 1}.ncard : ℤ) -
      ({p ∈ D.crossings | D.localWrithe p = -1}.ncard : ℤ) := by
  classical
  have hpos : {p ∈ D.crossings | D.localWrithe p = 1} =
      ↑(D.finite_crossings.toFinset.filter fun p => D.localWrithe p = 1) := by
    ext p
    simp
  have hneg : {p ∈ D.crossings | D.localWrithe p = -1} =
      ↑(D.finite_crossings.toFinset.filter fun p => D.localWrithe p = -1) := by
    ext p
    simp
  rw [hpos, hneg, Set.ncard_coe_finset, Set.ncard_coe_finset, writhe_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p => D.localWrithe p = 1)]
  have h1 : ∑ p ∈ D.finite_crossings.toFinset.filter (fun p => D.localWrithe p = 1),
      D.localWrithe p = (D.finite_crossings.toFinset.filter fun p => D.localWrithe p = 1).card := by
    rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2]
    simp
  have h2 : D.finite_crossings.toFinset.filter (fun p => ¬ D.localWrithe p = 1) =
      D.finite_crossings.toFinset.filter fun p => D.localWrithe p = -1 := by
    ext p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, (D.localWrithe_eq_one_or_neg_one hp).resolve_left h⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, by rw [h]; decide⟩
  have h3 : ∑ p ∈ D.finite_crossings.toFinset.filter (fun p => D.localWrithe p = -1),
      D.localWrithe p =
      -((D.finite_crossings.toFinset.filter fun p => D.localWrithe p = -1).card : ℤ) := by
    rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2]
    simp
  rw [h1, h2, h3]
  ring

/-- The absolute value of the writhe is at most the number of crossings. -/
theorem abs_writhe_le_crossingNumber (D : PlaneDiagram n) : |D.writhe| ≤ D.crossingNumber := by
  rw [writhe_eq_sum, crossingNumber_eq_card]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ p ∈ D.finite_crossings.toFinset, |D.localWrithe p| ≤ 1 := by
    intro p hp
    rcases D.localWrithe_eq_one_or_neg_one ((Set.Finite.mem_toFinset _).1 hp) with h | h <;>
      rw [h] <;> decide
  simpa using Finset.sum_le_card_nsmul _ _ 1 this

/-- The writhe and the number of crossings have the same parity. -/
theorem writhe_emod_two (D : PlaneDiagram n) : D.writhe % 2 = (D.crossingNumber : ℤ) % 2 := by
  rw [writhe_eq_sum, crossingNumber_eq_card, Finset.sum_int_mod]
  have : ∀ p ∈ D.finite_crossings.toFinset, D.localWrithe p % 2 = 1 := by
    intro p hp
    rcases D.localWrithe_eq_one_or_neg_one ((Set.Finite.mem_toFinset _).1 hp) with h | h <;>
      rw [h] <;> decide
  rw [Finset.sum_congr rfl this]
  simp

end PlaneDiagram

end Diagram
