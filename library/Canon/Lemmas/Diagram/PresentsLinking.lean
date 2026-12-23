import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.ProjectionCrossings
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Linking numbers of a link from the crossings of a diagram

The linking number of two components of a link in `ℝ³` is read off any diagram of the link in
three ways: it is the signed number of the crossings at which the first component passes over the
second, the signed number of those at which the second passes over the first, and half the signed
number of all crossings between the two components.

* `Diagram.PlaneDiagram.IsProjectionOf.linkingNumber_eq_over`,
  `Diagram.PlaneDiagram.IsProjectionOf.linkingNumber_eq_under`,
  `Diagram.PlaneDiagram.IsProjectionOf.two_mul_linkingNumber_eq`: the three formulas for the
  vertical projection `D` of a link, with the local writhes of the crossings of `D`.  They are the
  crossing formulas for the Gauss linking integral
  (`Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_eq_over` and its companions), divided by
  `4π`.
* `Diagram.PD.IsMarking.sum_sign_over_eq`, `Diagram.PD.IsMarking.sum_sign_over_rel_eq`: if an
  oriented code is read off the vertical projection of a link, the signs of the crossings of the
  code at which one component passes over another one add up to the linking number of the two
  components of the link.
* `Diagram.PD.IsMarking.sum_sign_mixed`: if an oriented code is read off a plane diagram `D`, the
  signed number of the mixed crossings of the code, those whose two strands lie on different
  components, is the sum over the pairs of different curves of `D` of the local writhes of the
  crossings on both curves.
* `Diagram.PD.IsDiagramOf.sum_sign_mixed_eq`: for an oriented code that is a diagram of a link,
  the signs of the crossings whose two strands lie on different components add up to twice the
  total linking number of the link.
-/

open Set

open scoped Manifold

namespace Knot

namespace Link

variable {n : ℕ}

/-- If the Gauss linking integral of two different components of a link in `ℝ³` is `2π` times an
integer, then this integer is twice their linking number. -/
theorem two_mul_linkingNumber_eq_of_linkingIntegral_eq
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} (hij : i ≠ j) {S : ℤ}
    (h : linkingIntegral (L i) (L j) = 2 * Real.pi * S) : 2 * L.linkingNumber i j = S := by
  obtain ⟨m, hm⟩ := L.exists_int_linkingIntegral hij
  rw [L.linkingNumber_eq_of_linkingIntegral_eq hij hm]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (2 * Real.pi) * (S : ℝ) = (2 * Real.pi) * (2 * m : ℤ) := by
    rw [← h, hm]; push_cast; ring
  have h2 : (S : ℝ) = ((2 * m : ℤ) : ℝ) := mul_left_cancel₀ (by positivity) h1
  exact_mod_cast h2.symm

end Link

end Knot

namespace Diagram

/-- A value attached to an unordered pair `{a, b}` of indices, summed over all ordered pairs
`i < j` that give this unordered pair, appears once if `a ≠ b` and not at all if `a = b`. -/
theorem sum_sum_ite_lt_pair {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M] (a b : ι)
    (x : M) :
    (∑ i, ∑ j, if i < j ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) then x else 0) =
      if a ≠ b then x else 0 := by
  classical
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [if_pos hab.ne, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [if_pos ⟨hab, Or.inl ⟨rfl, rfl⟩⟩]
    · intro j _ hj
      refine if_neg ?_
      rintro ⟨h1, ⟨-, h2⟩ | ⟨h2, h3⟩⟩
      · exact hj h2.symm
      · rw [← h2, ← h3] at h1
        exact lt_irrefl _ h1
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      rintro ⟨h1, ⟨h2, -⟩ | ⟨h2, h3⟩⟩
      · exact hi h2.symm
      · rw [← h2, ← h3] at h1
        exact lt_asymm hab h1
    · intro h; exact absurd (Finset.mem_univ _) h
  · subst hab
    rw [if_neg (by simp)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · rw [← h2, ← h3] at h1
      exact lt_irrefl _ h1
    · rw [← h2, ← h3] at h1
      exact lt_irrefl _ h1
  · rw [if_pos hab.ne', Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [if_pos ⟨hab, Or.inr ⟨rfl, rfl⟩⟩]
    · intro j _ hj
      refine if_neg ?_
      rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, -⟩⟩
      · rw [← h2, ← h3] at h1
        exact lt_asymm hab h1
      · exact hj h2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      rintro ⟨h1, ⟨h2, h3⟩ | ⟨-, h3⟩⟩
      · rw [← h2, ← h3] at h1
        exact lt_asymm hab h1
      · exact hi h3.symm
    · intro h; exact absurd (Finset.mem_univ _) h

namespace PlaneDiagram

variable {n : ℕ}

/-- If a plane diagram is the vertical projection of a link in `ℝ³`, twice the linking number of
two different components of the link is the sum of the local writhes of the crossings of the
diagram on the two corresponding curves. -/
theorem IsProjectionOf.two_mul_linkingNumber_eq {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    2 * L.linkingNumber i j =
      ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p :=
  L.two_mul_linkingNumber_eq_of_linkingIntegral_eq hij (hD.linkingIntegral_eq hij)

/-- **The linking number by the overcrossings.** If a plane diagram is the vertical projection of
a link in `ℝ³`, the linking number of two different components `i` and `j` of the link is the sum
of the local writhes of the crossings of the diagram at which the curve `i` passes over the curve
`j`. -/
theorem IsProjectionOf.linkingNumber_eq_over {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p :=
  L.linkingNumber_eq_of_linkingIntegral_eq hij (hD.linkingIntegral_eq_over hij)

/-- **The linking number by the undercrossings.** If a plane diagram is the vertical projection of
a link in `ℝ³`, the linking number of two different components `i` and `j` of the link is the sum
of the local writhes of the crossings of the diagram at which the curve `j` passes over the curve
`i`. -/
theorem IsProjectionOf.linkingNumber_eq_under {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t}, D.localWrithe p :=
  L.linkingNumber_eq_of_linkingIntegral_eq hij (hD.linkingIntegral_eq_under hij)

end PlaneDiagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The crossing of the plane diagram marked by a crossing `c` of its code lies on the two
different curves `i` and `j` exactly when the two strands of `c` are marked on these curves. -/
theorem IsMarking.mem_range_inter_iff (h : P.IsMarking o D comp par) (c : P.Crossing) {i j : Fin k}
    (hij : i ≠ j) :
    D (comp (c, 0)) (par (c, 0)) ∈ range (D i) ∩ range (D j) ↔
      (comp (c, 0) = i ∧ comp (c, 1) = j) ∨ (comp (c, 0) = j ∧ comp (c, 1) = i) := by
  have heq := (h.2.1 c).1
  have hne := (h.2.1 c).2
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    rcases D.sameParam_or_sameParam heq hs hne with h1 | h1 <;>
      rcases D.sameParam_or_sameParam heq ht hne with h2 | h2
    · exact absurd (h1.1.trans h2.1.symm) hij
    · exact Or.inl ⟨h1.1.symm, h2.1.symm⟩
    · exact Or.inr ⟨h2.1.symm, h1.1.symm⟩
    · exact absurd (h1.1.trans h2.1.symm) hij
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨par (c, 0), by rw [← h1]⟩, ⟨par (c, 1), by rw [← h2, heq]⟩⟩
    · exact ⟨⟨par (c, 1), by rw [← h2, heq]⟩, ⟨par (c, 0), by rw [← h1]⟩⟩

/-- The signs of the crossings of the code between the strands marked on two different curves `i`
and `j` add up to the sum of the local writhes of the crossings of the plane diagram on both
curves. -/
theorem IsMarking.sum_sign_pair (h : P.IsMarking o D comp par) {i j : Fin k} (hij : i ≠ j) :
    (∑ c with (comp (c, 0) = i ∧ comp (c, 1) = j) ∨ (comp (c, 0) = j ∧ comp (c, 1) = i),
        P.sign o c) =
      ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p := by
  classical
  have hbij : Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0)))
      ↑(Finset.univ.filter fun c : P.Crossing =>
        (comp (c, 0) = i ∧ comp (c, 1) = j) ∨ (comp (c, 0) = j ∧ comp (c, 1) = i))
      (D.crossings ∩ (range (D i) ∩ range (D j))) := by
    refine ⟨fun c hc => ?_, fun c _ c' _ hcc => h.2.2.2.2.1.injOn (mem_univ _) (mem_univ _) hcc,
      fun p hp => ?_⟩
    · have hc' := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      exact ⟨h.2.2.2.2.1.mapsTo (mem_univ c), (h.mem_range_inter_iff c hij).2 hc'⟩
    · obtain ⟨c, -, rfl⟩ := h.2.2.2.2.1.surjOn hp.1
      exact ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h.mem_range_inter_iff c hij).1 hp.2⟩), rfl⟩
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun c _ => (h.localWrithe_eq c).symm), finsum_mem_coe_finset]

/-- The crossing of the plane diagram marked by a crossing `c` of its code is one at which the
curve `i` passes over a different curve `j` exactly when the overcrossing strand of `c` is marked
on the curve `i` and the undercrossing strand on the curve `j`. -/
theorem IsMarking.mem_over_iff (h : P.IsMarking o D comp par) (c : P.Crossing) {i j : Fin k}
    (hij : i ≠ j) :
    D (comp (c, 0)) (par (c, 0)) ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} ↔
      comp (c, if P.oddOver c then 1 else 0) = i ∧ comp (c, if P.oddOver c then 0 else 1) = j := by
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hodd := h.oddOver_iff c
  have hxor := D.isOver_xor heq hne
  constructor
  · rintro ⟨s, t, hs, ht, ho⟩
    rcases D.sameParam_or_sameParam heq hs hne with h1 | h1 <;>
      rcases D.sameParam_or_sameParam heq ht hne with h2 | h2
    · exact absurd (h1.1.trans h2.1.symm) hij
    · have hodd' : ¬ P.oddOver c = true := fun hc =>
        hxor.1 ((D.over_iff_of_sameParam h1).1 ho) (hodd.1 hc)
      rw [if_neg hodd', if_neg hodd']
      exact ⟨h1.1.symm, h2.1.symm⟩
    · have hodd' : P.oddOver c = true := hodd.2 ((D.over_iff_of_sameParam h1).1 ho)
      rw [if_pos hodd', if_pos hodd']
      exact ⟨h1.1.symm, h2.1.symm⟩
    · exact absurd (h1.1.trans h2.1.symm) hij
  · by_cases hc : P.oddOver c = true
    · rw [if_pos hc, if_pos hc]
      rintro ⟨h1, h2⟩
      exact ⟨par (c, 1), par (c, 0), by rw [← h1, heq], by rw [← h2], by rw [← h1]; exact hodd.1 hc⟩
    · rw [if_neg hc, if_neg hc]
      rintro ⟨h1, h2⟩
      exact ⟨par (c, 0), par (c, 1), by rw [← h1], by rw [← h2, heq],
        by rw [← h1]; exact hxor.2 fun ho => hc (hodd.2 ho)⟩

/-- The signs of the crossings of the code at which the strand marked on the curve `i` passes over
the strand marked on a different curve `j` add up to the sum of the local writhes of the crossings
of the plane diagram at which the curve `i` passes over the curve `j`. -/
theorem IsMarking.sum_sign_over (h : P.IsMarking o D comp par) {i j : Fin k} (hij : i ≠ j) :
    (∑ c with comp (c, if P.oddOver c then 1 else 0) = i ∧
        comp (c, if P.oddOver c then 0 else 1) = j, P.sign o c) =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p := by
  classical
  have hbij : Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0)))
      ↑(Finset.univ.filter fun c : P.Crossing =>
        comp (c, if P.oddOver c then 1 else 0) = i ∧ comp (c, if P.oddOver c then 0 else 1) = j)
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} := by
    refine ⟨fun c hc => ?_, fun c _ c' _ hcc => h.bijOn.injOn (mem_univ _) (mem_univ _) hcc,
      fun p hp => ?_⟩
    · exact (h.mem_over_iff c hij).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    · have hcr : p ∈ D.crossings := by
        obtain ⟨s, t, hs, ht, -⟩ := hp
        rw [← hs]
        exact D.mem_crossings (hs.trans ht.symm) fun hst => hij hst.1
      obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hcr
      exact ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h.mem_over_iff c hij).1 hp⟩), rfl⟩
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun c _ => (h.localWrithe_eq c).symm), finsum_mem_coe_finset]

/-- **The linking number from the overcrossings of a code.** If a code is placed on the vertical
projection of a link in `ℝ³`, the signs of the crossings of the code at which the strand marked on
the component `i` passes over the strand marked on a different component `j` add up to the
linking number of the components `i` and `j` of the link. -/
theorem IsMarking.sum_sign_over_eq (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf L) {i j : Fin k}
    (hij : i ≠ j) :
    (∑ c with comp (c, if P.oddOver c then 1 else 0) = i ∧
        comp (c, if P.oddOver c then 0 else 1) = j, P.sign o c) = L.linkingNumber i j := by
  rw [hm.sum_sign_over hij, hD.linkingNumber_eq_over hij]

/-- **The linking number of two components of a code.** If a code is placed on the vertical
projection of a link in `ℝ³` and the darts `d` and `d'` are marked on different components of the
link, then the signs of the crossings at which the component of the code through `d` passes over
the component of the code through `d'` add up to the linking number of these two components of
the link. -/
theorem IsMarking.sum_sign_over_rel_eq (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf L) {d d' : P.Dart}
    (hdd : comp d ≠ comp d')
    [DecidablePred fun c : P.Crossing =>
      StateCircles.circleSetoid P.edge P.opp (c, if P.oddOver c then 1 else 0) d ∧
        StateCircles.circleSetoid P.edge P.opp (c, if P.oddOver c then 0 else 1) d'] :
    (∑ c with StateCircles.circleSetoid P.edge P.opp (c, if P.oddOver c then 1 else 0) d ∧
        StateCircles.circleSetoid P.edge P.opp (c, if P.oddOver c then 0 else 1) d', P.sign o c) =
      L.linkingNumber (comp d) (comp d') := by
  classical
  rw [← hm.sum_sign_over_eq hD hdd]
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [hm.rel_iff_comp_eq, hm.rel_iff_comp_eq]

/-- The signs of the mixed crossings of the code of a plane diagram, those whose two strands lie
on different components, add up to the sum over the pairs of different curves of the plane
diagram of the local writhes of the crossings on both curves. -/
theorem IsMarking.sum_sign_mixed (h : P.IsMarking o D comp par)
    [DecidablePred fun c : P.Crossing =>
      ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1)] :
    (∑ c with ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1), P.sign o c) =
      ∑ i, ∑ j, if i < j then
        ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p else 0 := by
  classical
  have h1 : ∀ i j : Fin k, (if i < j then
        ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p else 0) =
      ∑ c, if i < j ∧ ((comp (c, 0) = i ∧ comp (c, 1) = j) ∨ (comp (c, 0) = j ∧ comp (c, 1) = i))
        then P.sign o c else 0 := by
    intro i j
    by_cases hij : i < j
    · rw [if_pos hij, ← h.sum_sign_pair hij.ne, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by simp [hij]
    · rw [if_neg hij]
      exact (Finset.sum_eq_zero fun c _ => if_neg fun hc => hij hc.1).symm
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_sum_ite_lt_pair]
  exact if_congr (h.not_rel_iff_comp_ne c) rfl rfl

/-- If a code is placed on the vertical projection of a link in `ℝ³`, the signs of its mixed
crossings, those whose two strands lie on different components, add up to twice the total linking
number of the link. -/
theorem IsMarking.sum_sign_mixed_eq (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf L)
    [DecidablePred fun c : P.Crossing =>
      ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1)] :
    (∑ c with ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1), P.sign o c) =
      2 * L.totalLinkingNumber := by
  rw [hm.sum_sign_mixed, Knot.Link.totalLinkingNumber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    exact (hD.two_mul_linkingNumber_eq hij.ne).symm
  · rw [if_neg hij, if_neg hij, mul_zero]

/-- **Linking numbers from a diagram.** For an oriented code that is a diagram of a link in `ℝ³`,
the sum of the signs of the crossings whose two strands lie on different components is twice the
total linking number of the link. -/
theorem IsDiagramOf.sum_sign_mixed_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L)
    [DecidablePred fun v : P.Crossing => StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1)] :
    (∑ v : P.Crossing,
        if StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1) then 0 else P.sign o v) =
      2 * L.totalLinkingNumber := by
  classical
  obtain ⟨D, ⟨comp, par, hm⟩, L', hiso, hD⟩ := h
  rw [hiso.totalLinkingNumber_eq, ← hm.sum_sign_mixed_eq hD, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1)
  · rw [if_pos hv, if_neg (not_not.2 hv)]
  · rw [if_neg hv, if_pos hv]

end PD

end Diagram
