import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Diagram.PresentsLinking

/-!
# The writhe of a diagram as a sum over its components and pairs of components

Every crossing of a plane diagram is either a double point of exactly one component or a point
where exactly two different components meet.  Hence the writhe of a diagram is the sum, over the
components, of the signed numbers of their double points, plus the sum, over the pairs of
different components, of the signed numbers of the crossings on both curves; for the vertical
projection of a link in `ℝ³` the second sum is twice the total linking number of the link.

Everything is stated with the notions of `Canon.Diagram.Plane` and of the linking number alone:
the signed number of the double points of a component is written as a sum over the set of these
points.
-/

open Set

open scoped Manifold

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A crossing at which the parameter points `(i, s)` and `(j, t)` meet is a double point of the
component `l` exactly when both lie on the component `l`. -/
theorem mem_setOf_self_double_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (l : Fin n) :
    D i s ∈ {p | ∃ s' t', D l s' = p ∧ D l t' = p ∧ ¬ SameParam l l s' t'} ↔ i = l ∧ j = l := by
  constructor
  · rintro ⟨s', t', h1, h2, hne'⟩
    refine ⟨?_, ?_⟩
    · by_contra hi
      rcases D.no_triple h1.symm (h1.trans h2.symm) with h3 | h3 | h3
      · exact hi h3.1
      · exact hne' h3
      · exact hi h3.1
    · by_contra hj
      rcases D.no_triple (h.symm.trans h1.symm) (h1.trans h2.symm) with h3 | h3 | h3
      · exact hj h3.1
      · exact hne' h3
      · exact hj h3.1
  · rintro ⟨rfl, rfl⟩
    exact ⟨s, t, rfl, h.symm, hne⟩

/-- A crossing at which the parameter points `(i, s)` and `(j, t)` meet lies on the two different
components `a` and `b` exactly when one of the two points lies on `a` and the other one on
`b`. -/
theorem mem_crossings_inter_range_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) {a b : Fin n} (hab : a ≠ b) :
    D i s ∈ D.crossings ∩ (range (D a) ∩ range (D b)) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have key : ∀ (c : Fin n) (x : ℝ), D c x = D i s → c = i ∨ c = j := by
    intro c x hx
    by_contra hc
    rw [not_or] at hc
    rcases D.no_triple h (h.symm.trans hx.symm) with h3 | h3 | h3
    · exact hne h3
    · exact hc.2 h3.1.symm
    · exact hc.1 h3.1.symm
  constructor
  · rintro ⟨-, ⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases key a x hx with rfl | rfl <;> rcases key b y hy with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨D.mem_crossings h hne, ⟨s, rfl⟩, ⟨t, h.symm⟩⟩
    · exact ⟨D.mem_crossings h hne, ⟨t, h.symm⟩, ⟨s, rfl⟩⟩

/-- A sum of local writhes over a set of crossings is a sum over the finite set of all crossings
of the diagram. -/
theorem finsum_mem_localWrithe_eq_sum (D : PlaneDiagram n) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ D.crossings) [DecidablePred (· ∈ A)] :
    ∑ᶠ p ∈ A, D.localWrithe p =
      ∑ p ∈ D.finite_crossings.toFinset, if p ∈ A then D.localWrithe p else 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (D.finite_crossings.subset hA), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun hp => ⟨hA hp, hp⟩, fun hp => hp.2⟩

/-- **The writhe by components.** The writhe of a plane diagram is the sum, over its components,
of the signed numbers of the double points of the component, plus the sum, over the pairs of
different components, of the signed numbers of the crossings on both curves. -/
theorem writhe_eq_sum_self_add_sum_mixed (D : PlaneDiagram n) :
    D.writhe =
      ∑ i, ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}, D.localWrithe p +
        ∑ i, ∑ j, if i < j then
          ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p else 0 := by
  classical
  have h1 : ∀ i : Fin n,
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}, D.localWrithe p =
        ∑ p ∈ D.finite_crossings.toFinset,
          if p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} then D.localWrithe p
          else 0 :=
    fun i => D.finsum_mem_localWrithe_eq_sum (D.setOf_self_double_subset i)
  have h2 : ∀ i j : Fin n, (if i < j then
        ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p else 0) =
      ∑ p ∈ D.finite_crossings.toFinset,
        if i < j ∧ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)) then D.localWrithe p else 0 := by
    intro i j
    by_cases hij : i < j
    · rw [if_pos hij, D.finsum_mem_localWrithe_eq_sum inter_subset_left]
      exact Finset.sum_congr rfl fun p _ => by simp [hij]
    · rw [if_neg hij]
      exact (Finset.sum_eq_zero fun p _ => if_neg fun h => hij h.1).symm
  have h3 : ∀ g : Fin n → Fin n → EuclideanSpace ℝ (Fin 2) → ℤ,
      ∑ i, ∑ j, ∑ p ∈ D.finite_crossings.toFinset, g i j p =
        ∑ p ∈ D.finite_crossings.toFinset, ∑ i, ∑ j, g i j p := fun g =>
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  simp_rw [h1, h2]
  rw [h3, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := D.finite_crossings.toFinset),
    ← Finset.sum_add_distrib, writhe_eq_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h, hne⟩ := (Finite.mem_toFinset _).1 hp
  have h' : D i s = D j t := h.symm
  have e1 : ∀ l : Fin n,
      (if D i s ∈ {p | ∃ s t, D l s = p ∧ D l t = p ∧ ¬ SameParam l l s t}
        then D.localWrithe (D i s) else 0) =
      if i = l ∧ j = l then D.localWrithe (D i s) else 0 := fun l =>
    if_congr (D.mem_setOf_self_double_iff h' hne l) rfl rfl
  have e2 : ∀ a b : Fin n,
      (if a < b ∧ D i s ∈ D.crossings ∩ (range (D a) ∩ range (D b))
        then D.localWrithe (D i s) else 0) =
      if a < b ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) then D.localWrithe (D i s) else 0 := by
    intro a b
    by_cases hab : a < b
    · exact if_congr (and_congr_right fun _ => D.mem_crossings_inter_range_iff h' hne hab.ne)
        rfl rfl
    · rw [if_neg fun h => hab h.1, if_neg fun h => hab h.1]
  simp_rw [e1, e2]
  rw [sum_sum_ite_lt_pair]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_pos hij, Finset.sum_eq_zero fun l _ => if_neg fun h => hij (h.1.trans h.2.symm),
      zero_add]

/-- **The writhe of a projection.** If a plane diagram is the vertical projection of a link in
`ℝ³`, its writhe is the sum, over its components, of the signed numbers of the double points of
the component, plus twice the total linking number of the link. -/
theorem IsProjectionOf.writhe_eq_sum_self_add {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) :
    D.writhe =
      ∑ i, ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}, D.localWrithe p +
        2 * L.totalLinkingNumber := by
  rw [D.writhe_eq_sum_self_add_sum_mixed, Knot.Link.totalLinkingNumber, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    exact (hD.two_mul_linkingNumber_eq hij.ne).symm
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- A sum of local writhes over a set of crossings is the number of positive crossings in the
set minus the number of negative ones. -/
theorem finsum_mem_localWrithe_eq_sub (D : PlaneDiagram n) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ D.crossings) :
    ∑ᶠ p ∈ A, D.localWrithe p =
      ({p ∈ A | D.localWrithe p = 1}.ncard : ℤ) - ({p ∈ A | D.localWrithe p = -1}.ncard : ℤ) := by
  classical
  have hfin : A.Finite := D.finite_crossings.subset hA
  have hpos : {p ∈ A | D.localWrithe p = 1} =
      ↑(hfin.toFinset.filter fun p => D.localWrithe p = 1) := by
    ext p
    simp
  have hneg : {p ∈ A | D.localWrithe p = -1} =
      ↑(hfin.toFinset.filter fun p => D.localWrithe p = -1) := by
    ext p
    simp
  rw [hpos, hneg, Set.ncard_coe_finset, Set.ncard_coe_finset,
    finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p => D.localWrithe p = 1)]
  have h1 : ∑ p ∈ hfin.toFinset.filter (fun p => D.localWrithe p = 1), D.localWrithe p =
      (hfin.toFinset.filter fun p => D.localWrithe p = 1).card := by
    rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2]
    simp
  have h2 : hfin.toFinset.filter (fun p => ¬ D.localWrithe p = 1) =
      hfin.toFinset.filter fun p => D.localWrithe p = -1 := by
    ext p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, (D.localWrithe_eq_one_or_neg_one (hA hp)).resolve_left h⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, by rw [h]; decide⟩
  have h3 : ∑ p ∈ hfin.toFinset.filter (fun p => D.localWrithe p = -1), D.localWrithe p =
      -((hfin.toFinset.filter fun p => D.localWrithe p = -1).card : ℤ) := by
    rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2]
    simp
  rw [h1, h2, h3]
  ring

end PlaneDiagram

end Diagram
