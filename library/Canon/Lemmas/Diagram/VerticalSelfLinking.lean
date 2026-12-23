/-
The self-linking integral of a component of a link over a plane diagram and of its vertical lift
counts the self-crossings of its curve.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.ProjectionCrossings
import Canon.Lemmas.Diagram.Vertical

/-!
# The vertical lift of a link over a plane diagram

Let a plane diagram `D` be the vertical projection of a link `L` in `ℝ³`.  The crossings of `D` are
sorted by the curve of the upper and the curve of the lower branch
(`Diagram.PlaneDiagram.overCrossings`).  The vertical translates of a component of `L` meet this
component exactly over its self-crossings, the lower branch lifted by the difference of the two
heights.  So the Gauss linking integral of a component and of a slightly lifted copy is `4π` times
the signed number of its self-crossings; for a knot this number is the writhe of the diagram.

Nothing here mentions framed links: the lifted copy is the curve `t ↦ L i t + u • vertical`, with
the vertical unit vector `Diagram.vertical`.  Each statement on the self-crossings of a curve of a
diagram comes with its case for a knot diagram, where the self-crossings are all the crossings and
their signed number is the writhe.

## Main definitions and results

* `Diagram.PlaneDiagram.overCrossings`: the crossings at which one curve passes over another.
* `Diagram.PlaneDiagram.writhe_eq_sum_overCrossings`: the writhe is the sum, over the ordered
  pairs of curves, of the signed numbers of the crossings of the first curve over the second.
* `Diagram.PlaneDiagram.bijOn_selfOverPairs`: the self-crossings of a curve of a diagram
  correspond to the pairs of parameters (upper branch, lower branch) in a period square.
* `Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_self_add_vertical_eq_sum`: the Gauss
  linking integral of a component of a link over `D` and its copy lifted by `u` is `4π` times
  the sum of the signs of the self-crossings whose branches have heights differing by more than
  `u`.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_self_add_vertical`,
  `Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_add_vertical`: the Gauss linking
  integral of a component of a link over `D` and its copy lifted by a small amount is `4π` times
  the signed number of the self-crossings of its curve; for a knot this is the writhe.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### The crossings by the curves of their two branches -/

/-- The crossings of a plane diagram at which the curve `i` passes over the curve `j`; for `i = j`
these are the crossings of the curve `i` with itself. -/
def overCrossings (D : PlaneDiagram n) (i j : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t}

/-- The points where one curve passes over another are crossings. -/
theorem overCrossings_subset (D : PlaneDiagram n) (i j : Fin n) :
    D.overCrossings i j ⊆ D.crossings := by
  rintro p ⟨s, t, rfl, ht, ho, hu⟩
  exact D.mem_crossings ht.symm (D.not_sameParam_of_over ho hu)

/-- Every crossing has a curve for its upper and a curve for its lower branch. -/
theorem crossings_eq_iUnion_overCrossings (D : PlaneDiagram n) :
    D.crossings = ⋃ q : Fin n × Fin n, D.overCrossings q.1 q.2 := by
  ext p
  simp only [mem_iUnion]
  constructor
  · intro hp
    obtain ⟨i, j, s, t, hs, ht, -, ho, hu⟩ := D.exists_over_of_mem_crossings hp
    exact ⟨(i, j), s, t, hs, ht, ho, hu⟩
  · rintro ⟨q, hq⟩
    exact D.overCrossings_subset q.1 q.2 hq

/-- The curves of the upper and of the lower branch of a crossing are determined by the
crossing. -/
theorem pairwise_disjoint_overCrossings (D : PlaneDiagram n) :
    Pairwise (Function.onFun Disjoint fun q : Fin n × Fin n => D.overCrossings q.1 q.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro p ⟨s, t, hs, ht, ho, hu⟩ ⟨s', t', hs', ht', ho', hu'⟩
  have hst : D i s = D j t := hs.trans ht.symm
  have hn := D.not_sameParam_of_over ho hu
  have h1 : SameParam i' i s' s := by
    rcases D.sameParam_or_sameParam hst (hs'.trans hs.symm) hn with h | h
    · exact h
    · exact absurd ((D.over_iff_of_sameParam h).1 ho') hu
  have h2 : SameParam j' j t' t := by
    rcases D.sameParam_or_sameParam hst (ht'.trans hs.symm) hn with h | h
    · exact absurd ((D.over_iff_of_sameParam h).2 ho) hu'
    · exact h
  exact hne (Prod.ext h1.1.symm h2.1.symm)

/-- **The writhe by the curves of the branches.**  The writhe of a plane diagram is the sum, over
the ordered pairs of curves, of the local writhes of the crossings at which the first curve passes
over the second. -/
theorem writhe_eq_sum_overCrossings (D : PlaneDiagram n) :
    D.writhe = ∑ q : Fin n × Fin n, ∑ᶠ p ∈ D.overCrossings q.1 q.2, D.localWrithe p := by
  rw [writhe, D.crossings_eq_iUnion_overCrossings,
    finsum_mem_iUnion D.pairwise_disjoint_overCrossings
      fun q => D.finite_crossings.subset (D.overCrossings_subset q.1 q.2),
    finsum_eq_sum_of_fintype]

/-- The crossings of a knot diagram are the crossings of its curve with itself. -/
theorem overCrossings_of_knot (D : PlaneDiagram 1) : D.overCrossings 0 0 = D.crossings := by
  refine (D.overCrossings_subset 0 0).antisymm fun p hp => ?_
  obtain ⟨i, j, s, t, hs, ht, -, ho, hu⟩ := D.exists_over_of_mem_crossings hp
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨s, t, hs, ht, ho, hu⟩

/-- At a crossing of two different curves where the first one is the upper one, the second one is
the lower one. -/
theorem overCrossings_of_ne (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    D.overCrossings i j = {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} := by
  ext p
  constructor
  · rintro ⟨s, t, hs, ht, ho, -⟩
    exact ⟨s, t, hs, ht, ho⟩
  · rintro ⟨s, t, hs, ht, ho⟩
    exact ⟨s, t, hs, ht, ho, (D.isOver_xor (hs.trans ht.symm) fun h => hij h.1).1 ho⟩

/-! ### The self-crossings of a curve and their pairs of parameters -/

/-- **The self-crossings of a curve and their pairs of parameters.**  The crossings of the curve
`i` of a plane diagram with itself correspond bijectively to the pairs of parameters in one period
square at which the curve passes through one point, first on the upper and then on the lower
branch. -/
theorem bijOn_selfOverPairs (D : PlaneDiagram n) (i : Fin n) :
    Set.BijOn (fun st : ℝ × ℝ => D i st.1)
      {st | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧ D i st.1 = D i st.2 ∧
        D.IsOver i st.1 ∧ ¬ D.IsOver i st.2}
      (D.overCrossings i i) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨-, -, hst, ho, hu⟩
    exact ⟨s, t, rfl, hst.symm, ho, hu⟩
  · rintro ⟨s, t⟩ ⟨hs, ht, hst, ho, hu⟩ ⟨s', t'⟩ ⟨hs', ht', hst', ho', hu'⟩ heq
    simp only at heq hst hst' hs ht hs' ht' ho hu ho' hu'
    have hne := D.not_sameParam_of_over ho hu
    have h1 : SameParam i i s' s := by
      rcases D.sameParam_or_sameParam hst heq.symm hne with h | h
      · exact h
      · exact absurd ((D.over_iff_of_sameParam h).1 ho') hu
    have h2 : SameParam i i t' t := by
      rcases D.sameParam_or_sameParam hst (hst'.symm.trans heq.symm) hne with h | h
      · exact absurd ((D.over_iff_of_sameParam h).2 ho) hu'
      · exact h
    rw [h1.eq_of_mem_Ico hs' hs, h2.eq_of_mem_Ico ht' ht]
  · rintro p ⟨s, t, hs, ht, ho, hu⟩
    obtain ⟨s', hs', hss⟩ := exists_sameParam_mem_Ico i s
    obtain ⟨t', ht', htt⟩ := exists_sameParam_mem_Ico i t
    refine ⟨(s', t'), ⟨hs', ht', ?_, (D.over_iff_of_sameParam hss).1 ho,
      fun h => hu ((D.over_iff_of_sameParam htt).2 h)⟩, ?_⟩
    · show D i s' = D i t'
      rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, hs, ht]
    · show D i s' = p
      rw [← D.apply_eq_of_sameParam hss, hs]

/-- A curve of a plane diagram has finitely many pairs of parameters (upper branch, lower branch)
of self-crossings in one period square. -/
theorem finite_selfOverPairs (D : PlaneDiagram n) (i : Fin n) :
    {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i st.1 = D i st.2 ∧ D.IsOver i st.1 ∧ ¬ D.IsOver i st.2}.Finite :=
  Set.Finite.of_finite_image ((D.finite_crossings.subset (D.overCrossings_subset i i)).subset
    (D.bijOn_selfOverPairs i).mapsTo.image_subset) (D.bijOn_selfOverPairs i).injOn

/-- A knot diagram has finitely many pairs of parameters (upper branch, lower branch) of crossings
in one period square. -/
theorem finite_overPairs (D : PlaneDiagram 1) :
    {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
      D 0 st.1 = D 0 st.2 ∧ D.IsOver 0 st.1 ∧ ¬ D.IsOver 0 st.2}.Finite :=
  D.finite_selfOverPairs 0

/-- The signed number of the self-crossings of a curve of a plane diagram as a sum over the pairs
of parameters of these crossings: a crossing counts `1` if the velocity of the lower branch points
to the left of the velocity of the upper branch, and `-1` otherwise. -/
theorem finsum_overCrossings_eq_finsum_selfOverPairs (D : PlaneDiagram n) (i : Fin n) :
    ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p =
      ∑ᶠ st ∈ {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
        D i st.1 = D i st.2 ∧ D.IsOver i st.1 ∧ ¬ D.IsOver i st.2},
      if 0 < planeDet (deriv (D i) st.1) (deriv (D i) st.2) then (1 : ℤ) else -1 :=
  (finsum_mem_eq_of_bijOn _ (D.bijOn_selfOverPairs i) fun _ hst =>
    (D.localWrithe_of_over hst.2.2.1 (D.not_sameParam_of_over hst.2.2.2.1 hst.2.2.2.2)
      hst.2.2.2.1).symm).symm

/-- The writhe of a knot diagram as a sum over the pairs of parameters of its crossings: a crossing
counts `1` if the velocity of the lower branch points to the left of the velocity of the upper
branch, and `-1` otherwise. -/
theorem writhe_eq_finsum_overPairs (D : PlaneDiagram 1) :
    D.writhe = ∑ᶠ st ∈ {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
        D 0 st.1 = D 0 st.2 ∧ D.IsOver 0 st.1 ∧ ¬ D.IsOver 0 st.2},
      if 0 < planeDet (deriv (D 0) st.1) (deriv (D 0) st.2) then (1 : ℤ) else -1 := by
  rw [writhe, ← D.overCrossings_of_knot]
  exact D.finsum_overCrossings_eq_finsum_selfOverPairs 0

/-- The signed number of the self-crossings of a curve of a plane diagram as a sum of signs over
the pairs of parameters of these crossings. -/
theorem finsum_overCrossings_eq_sum_sign_selfOverPairs (D : PlaneDiagram n) (i : Fin n) :
    ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) =
      ∑ p ∈ (D.finite_selfOverPairs i).toFinset,
        Real.sign (planeDet (deriv (D i) p.1) (deriv (D i) p.2)) := by
  rw [D.finsum_overCrossings_eq_finsum_selfOverPairs i,
    finsum_mem_eq_finite_toFinset_sum _ (D.finite_selfOverPairs i), Int.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨-, -, hst, ho, hu⟩ := (Set.Finite.mem_toFinset _).1 hp
  have hne0 := D.planeDet_deriv_ne_zero hst (D.not_sameParam_of_over ho hu)
  rcases lt_or_gt_of_ne hne0 with h | h
  · rw [Real.sign_of_neg h, if_neg (not_lt.2 h.le)]
    simp
  · rw [Real.sign_of_pos h, if_pos h]
    simp

/-- The writhe of a knot diagram as a sum of signs over the pairs of parameters of its
crossings. -/
theorem writhe_eq_sum_sign_overPairs (D : PlaneDiagram 1) :
    (D.writhe : ℝ) = ∑ p ∈ D.finite_overPairs.toFinset,
      Real.sign (planeDet (deriv (D 0) p.1) (deriv (D 0) p.2)) := by
  rw [writhe, ← D.overCrossings_of_knot]
  exact D.finsum_overCrossings_eq_sum_sign_selfOverPairs 0

/-! ### The Gauss linking integral of a component and a lifted copy -/

variable {D : PlaneDiagram n}

/-- At a self-crossing of a curve of a plane diagram which is the vertical projection of a link,
the upper branch is the higher one. -/
theorem IsProjectionOf.height_lt_of_mem_selfOverPairs
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {i : Fin n} {p : ℝ × ℝ}
    (hp : p ∈ (D.finite_selfOverPairs i).toFinset) : L i p.2 2 < L i p.1 2 := by
  obtain ⟨-, -, hst, ho, hu⟩ := (Set.Finite.mem_toFinset _).1 hp
  exact (hD.2 i i p.1 p.2 hst (D.not_sameParam_of_over ho hu)).1 ho

/-- At a crossing of a knot diagram which is the vertical projection of a knot, the upper branch
is the higher one. -/
theorem IsProjectionOf.height_lt_of_mem_overPairs {D : PlaneDiagram 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsProjectionOf L) {p : ℝ × ℝ} (hp : p ∈ D.finite_overPairs.toFinset) :
    L 0 p.2 2 < L 0 p.1 2 :=
  hD.height_lt_of_mem_selfOverPairs hp

/-- **The Gauss linking integral of a component over a diagram and a lifted copy.**  If a plane
diagram `D` is the vertical projection of the link `L` in `ℝ³`, and `u > 0` is not the difference
of the heights of the two branches at a crossing of the curve `i` of `D` with itself, then the
Gauss linking integral of the component `i` of `L` and of its copy lifted by `u` is `4π` times the
sum of the signs of the self-crossings of the curve `i` whose branches have heights differing by
more than `u`. -/
theorem IsProjectionOf.linkingIntegral_self_add_vertical_eq_sum
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (i : Fin n) {u : ℝ} (hu0 : 0 < u)
    (hu : ∀ p ∈ (D.finite_selfOverPairs i).toFinset, L i p.1 2 - L i p.2 2 ≠ u) :
    Knot.linkingIntegral (L i) (fun t => L i t + u • vertical)
      = 4 * Real.pi *
        ∑ p ∈ (D.finite_selfOverPairs i).toFinset with u < L i p.1 2 - L i p.2 2,
          Real.sign (planeDet (deriv (D i) p.1) (deriv (D i) p.2)) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℝ → ℝ × ℝ × ℝ := fun s => Knot.coords3 (L i s) with hc
  have hcc : ContDiff ℝ 2 c :=
    Knot.coords3.contDiff.comp ((L.contDiff i).of_le ENat.LEInfty.out)
  have hcp : Function.Periodic c (2 * Real.pi) := fun s => congrArg Knot.coords3 (L.periodic i s)
  set P : Finset (ℝ × ℝ) := (D.finite_selfOverPairs i).toFinset with hPdef
  have hmemP : ∀ p : ℝ × ℝ, p ∈ P ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i p.1 = D i p.2 ∧ D.IsOver i p.1 ∧ ¬ D.IsOver i p.2 := fun p => by
    rw [hPdef, Set.Finite.mem_toFinset]; rfl
  -- the functions of the crossing formula, read on the diagram
  have hzero_iff : ∀ p : ℝ × ℝ, GaussLinking.planeDistSq c c p = 0 ↔ D i p.1 = D i p.2 := by
    intro p
    rw [GaussLinking.planeDistSq_eq_zero_iff, hD.1 i p.1, hD.1 i p.2]
    simp only [hc, Knot.coords3_apply]
    constructor
    · rintro ⟨h0, h1⟩
      simp only [vertProj, h0, h1]
    · intro h
      exact ⟨by rw [← vertProj_apply_zero (L i p.1), h, vertProj_apply_zero],
        by rw [← vertProj_apply_one (L i p.1), h, vertProj_apply_one]⟩
  have hd : ∀ s, deriv c s = Knot.coords3 (deriv (L i) s) := fun s =>
    (Knot.coords3.hasFDerivAt.comp_hasDerivAt s
      ((L.contDiff i).differentiable (by simp) s).hasDerivAt).deriv
  have hdet : ∀ p : ℝ × ℝ, GaussLinking.crossDet c c p =
      planeDet (deriv (D i) p.1) (deriv (D i) p.2) := by
    intro p
    simp only [GaussLinking.crossDet, hd, Knot.coords3_apply, planeDet]
    rw [(hD.deriv_apply i p.1).1, (hD.deriv_apply i p.1).2, (hD.deriv_apply i p.2).1,
      (hD.deriv_apply i p.2).2]
  have hheight : ∀ p : ℝ × ℝ, GaussLinking.heightDiff c c p = L i p.1 2 - L i p.2 2 :=
    fun p => rfl
  -- the same point of the circle has the same height
  have hLsame : ∀ {s t : ℝ}, SameParam i i s t → L i s = L i t := by
    rintro s t ⟨-, k, hk⟩
    have hs : s = t + k * (2 * Real.pi) := by linarith
    rw [hs]
    exact (L.periodic i).int_mul k t
  have key := GaussLinking.gaussLinking_add_vertical_eq_sum_filter (c := c) hpi hcc hcp P
    (fun p hp => (hzero_iff p).2 ((hmemP p).1 hp).2.2.1)
    (by
      intro s t hz hh
      have hst : D i s = D i t := (hzero_iff (s, t)).1 hz
      have hlt : L i t 2 < L i s 2 := by
        have := hheight (s, t)
        simp only at this
        linarith
      have hne : ¬ SameParam i i s t := fun h => by
        rw [hLsame h] at hlt
        exact lt_irrefl _ hlt
      have ho : D.IsOver i s := (hD.2 i i s t hst hne).2 hlt
      have hu : ¬ D.IsOver i t := (D.isOver_xor hst hne).1 ho
      obtain ⟨s', hs', hss⟩ := exists_sameParam_mem_Ico i s
      obtain ⟨t', ht', htt⟩ := exists_sameParam_mem_Ico i t
      refine ⟨(s', t'), (hmemP _).2 ⟨hs', ht', ?_, (D.over_iff_of_sameParam hss).1 ho,
        fun h => hu ((D.over_iff_of_sameParam htt).2 h)⟩, ?_, ?_⟩
      · show D i s' = D i t'
        rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, hst]
      · obtain ⟨-, m, hm⟩ := hss
        exact ⟨m, by simp only; linarith⟩
      · obtain ⟨-, m, hm⟩ := htt
        exact ⟨m, by simp only; linarith⟩)
    (by
      rintro p hp q hq ⟨m, hm⟩
      obtain ⟨hp1, hp2, hpst, hpo, hpu⟩ := (hmemP p).1 hp
      obtain ⟨hq1, hq2, hqst, hqo, hqu⟩ := (hmemP q).1 hq
      have h2 : p.2 = q.2 :=
        SameParam.eq_of_mem_Ico (i := i) (j := i) ⟨rfl, m, by linarith⟩ hp2 hq2
      have hne := D.not_sameParam_of_over hpo hpu
      have h1 : q.1 = p.1 := by
        have hk : D i q.1 = D i p.1 := by rw [hqst, ← h2, hpst]
        rcases D.sameParam_or_sameParam hpst hk hne with h | h
        · exact h.eq_of_mem_Ico hq1 hp1
        · exact absurd ((D.over_iff_of_sameParam h).1 hqo) hpu
      exact Prod.ext h1.symm h2)
    (fun p hp => by
      obtain ⟨-, -, hst, ho, hu⟩ := (hmemP p).1 hp
      rw [hdet p]
      exact D.planeDet_deriv_ne_zero hst (D.not_sameParam_of_over ho hu))
    hu0 (fun p hp => by rw [hheight p]; exact hu p hp)
  have e : (fun t => Knot.coords3 (L i t + u • vertical)) = fun t => c t + (0, 0, u) := by
    funext t
    simp [hc, Knot.coords3_apply]
  show GaussLinking.gaussLinking (2 * Real.pi) c (fun t => Knot.coords3 (L i t + u • vertical)) = _
  rw [e, key]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun p _ => by rw [hheight p]) fun p _ => ?_
  rw [hdet p]

/-- **The self-linking integral of a component over a diagram counts its self-crossings.**  If a
plane diagram `D` is the vertical projection of the link `L` in `ℝ³`, then for every small `u > 0`
the Gauss linking integral of the component `i` of `L` and of its copy lifted by `u` is `4π` times
the sum of the local writhes of the crossings of the curve `i` of `D` with itself. -/
theorem IsProjectionOf.exists_pos_linkingIntegral_self_add_vertical
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (i : Fin n) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
      Knot.linkingIntegral (L i) (fun t => L i t + u • vertical)
        = 4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) := by
  classical
  set P : Finset (ℝ × ℝ) := (D.finite_selfOverPairs i).toFinset with hPdef
  -- a bound below all the height differences
  obtain ⟨u₀, hu₀, hu₀P⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ p ∈ P, u₀ ≤ L i p.1 2 - L i p.2 2 := by
    set F : Finset ℝ := insert 1 (P.image fun p => L i p.1 2 - L i p.2 2) with hF
    have hFne : F.Nonempty := Finset.insert_nonempty _ _
    refine ⟨F.min' hFne, ?_, fun p hp =>
      F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))⟩
    rcases Finset.mem_insert.1 (F.min'_mem hFne) with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h1
      rw [← hpe]
      linarith [hD.height_lt_of_mem_selfOverPairs hp]
  refine ⟨u₀, hu₀, fun u hu hu' => ?_⟩
  have hlt : ∀ p ∈ P, u < L i p.1 2 - L i p.2 2 := fun p hp => lt_of_lt_of_le hu' (hu₀P p hp)
  rw [hD.linkingIntegral_self_add_vertical_eq_sum i hu (fun p hp => (hlt p hp).ne'),
    Finset.filter_true_of_mem hlt, D.finsum_overCrossings_eq_sum_sign_selfOverPairs i]

/-- **The self-linking integral of a knot over a diagram is the writhe.**  If a knot diagram `D` is
the vertical projection of the knot `L` in `ℝ³`, then for every small `u > 0` the Gauss linking
integral of `L` and of its copy lifted by `u` is `4π` times the writhe of `D`. -/
theorem IsProjectionOf.exists_pos_linkingIntegral_add_vertical {D : PlaneDiagram 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsProjectionOf L) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
      Knot.linkingIntegral (L 0) (fun t => L 0 t + u • vertical)
        = 4 * Real.pi * (D.writhe : ℝ) := by
  rw [writhe, ← D.overCrossings_of_knot]
  exact hD.exists_pos_linkingIntegral_self_add_vertical 0

end PlaneDiagram

end Diagram
