import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate

/-!
# Crossings of two curves of a plane diagram as pairs of parameters

The crossings of a plane diagram that lie on two different curves `i` and `j` correspond to the
pairs of parameters `(s, t)` in one period square at which the two curves meet
(`Diagram.PlaneDiagram.bijOn_crossingPairs`); there are finitely many of them
(`Diagram.PlaneDiagram.finite_crossingPairs`).  When the diagram is the vertical projection of a
link, the local writhe at such a crossing is read off the heights of the two branches and the
determinant of their tangent vectors (`Diagram.PlaneDiagram.IsProjectionOf.localWrithe_eq`), which
turns the signed count of the crossings of the two curves into a sum over these pairs of
parameters (`Diagram.PlaneDiagram.IsProjectionOf.finsum_localWrithe_eq`).

This is the form in which the crossing formulas for the Gauss linking integral apply.  For the
vertical projection `D` of a link in `ℝ³` and two different components `i`, `j` of the link, the
Gauss linking integral is

* `2π` times the sum of the local writhes of all crossings of `D` on the curves `i` and `j`
  (`Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_eq`),
* `4π` times the sum of the local writhes of the crossings at which the curve `i` passes over the
  curve `j` (`Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_eq_over`),
* `4π` times the sum of the local writhes of the crossings at which the curve `j` passes over the
  curve `i` (`Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_eq_under`).
-/

open Set

open scoped Manifold

namespace Diagram

variable {n : ℕ}

/-- Two parameters in one period interval that give the same point of a circle are equal. -/
theorem SameParam.eq_of_mem_Ico {i j : Fin n} {s t : ℝ} (h : SameParam i j s t)
    (hs : s ∈ Ico 0 (2 * Real.pi)) (ht : t ∈ Ico 0 (2 * Real.pi)) : s = t := by
  obtain ⟨-, m, hm⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) < m * (2 * Real.pi) := by linarith [hs.1, ht.2]
  have h3 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hpi.le
  have h4 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h2 hpi.le
  have h5 : m < 1 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  have h7 : m = 0 := by omega
  rw [h7] at hm
  simp at hm
  linarith

/-- The product of the signs of two nonzero real numbers is `1` if they have the same sign and
`-1` otherwise. -/
theorem sign_mul_sign_eq_ite {h d : ℝ} (hh : h ≠ 0) (hd : d ≠ 0) :
    (SignType.sign h : ℝ) * (SignType.sign d : ℝ) = if (0 < h ↔ 0 < d) then 1 else -1 := by
  rcases lt_or_gt_of_ne hh with h1 | h1 <;> rcases lt_or_gt_of_ne hd with h2 | h2
  · rw [sign_neg h1, sign_neg h2, if_pos ⟨fun h' => absurd h' (not_lt.2 h1.le),
      fun h' => absurd h' (not_lt.2 h2.le)⟩]
    simp
  · rw [sign_neg h1, sign_pos h2, if_neg fun h' => absurd (h'.2 h2) (not_lt.2 h1.le)]
    simp
  · rw [sign_pos h1, sign_neg h2, if_neg fun h' => absurd (h'.1 h1) (not_lt.2 h2.le)]
    simp
  · rw [sign_pos h1, sign_pos h2, if_pos ⟨fun _ => h2, fun _ => h1⟩]
    simp

namespace PlaneDiagram

/-- Every point of a circle has a parameter in the period interval `[0, 2π)`. -/
theorem exists_sameParam_mem_Ico (i : Fin n) (s : ℝ) :
    ∃ s' ∈ Ico 0 (2 * Real.pi), SameParam i i s s' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hpi 0 s, ?_, rfl, toIcoDiv hpi 0 s, ?_⟩
  · simpa using toIcoMod_mem_Ico hpi 0 s
  · have := toIcoMod_add_toIcoDiv_zsmul hpi 0 s
    rw [zsmul_eq_mul] at this
    linarith

/-- The crossings of a plane diagram on two different curves `i` and `j` correspond bijectively to
the pairs of parameters in one period square at which the two curves meet. -/
theorem bijOn_crossingPairs (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    Set.BijOn (fun st : ℝ × ℝ => D i st.1)
      {st | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧ D i st.1 = D j st.2}
      (D.crossings ∩ (range (D i) ∩ range (D j))) := by
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨-, -, hst⟩
    exact ⟨D.mem_crossings hst (hne s t), ⟨s, rfl⟩, ⟨t, hst.symm⟩⟩
  · rintro ⟨s, t⟩ ⟨hs, ht, hst⟩ ⟨s', t'⟩ ⟨hs', ht', hst'⟩ heq
    simp only at heq hst hst' hs ht hs' ht'
    have h1 : SameParam i i s' s := by
      rcases D.sameParam_or_sameParam hst heq.symm (hne s t) with h | h
      · exact h
      · exact absurd h.1 hij
    have h2 : SameParam j j t' t := by
      have h3 : D j t' = D j t := by rw [← hst', ← heq, hst]
      rcases D.sameParam_or_sameParam hst.symm h3 (fun h => hij h.1.symm) with h | h
      · exact h
      · exact absurd h.1 hij.symm
    rw [h1.eq_of_mem_Ico hs' hs, h2.eq_of_mem_Ico ht' ht]
  · rintro p ⟨-, ⟨s, rfl⟩, ⟨t, ht⟩⟩
    obtain ⟨s', hs', hss⟩ := exists_sameParam_mem_Ico i s
    obtain ⟨t', ht', htt⟩ := exists_sameParam_mem_Ico j t
    refine ⟨(s', t'), ⟨hs', ht', ?_⟩, (D.apply_eq_of_sameParam hss).symm⟩
    show D i s' = D j t'
    rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, ht]

/-- Two different curves of a plane diagram meet at finitely many pairs of parameters in one
period square. -/
theorem finite_crossingPairs (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i st.1 = D j st.2}.Finite :=
  Set.Finite.of_finite_image ((D.finite_crossings.subset inter_subset_left).subset
    (D.bijOn_crossingPairs hij).mapsTo.image_subset) (D.bijOn_crossingPairs hij).injOn

/-- The local writhe of the projection of a link at a double point, in terms of the heights of the
two branches and of the determinant of their tangent vectors: it is `1` when the first branch is
the higher one and the second tangent vector points to its left, or the first branch is the lower
one and the second tangent vector points to its right; otherwise it is `-1`. -/
theorem IsProjectionOf.localWrithe_eq {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ} (hst : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    D.localWrithe (D i s) =
      if (L j t 2 < L i s 2 ↔ 0 < planeDet (deriv (D i) s) (deriv (D j) t)) then 1 else -1 := by
  have hdet := D.planeDet_deriv_ne_zero hst hne
  have hov := hD.2 i j s t hst hne
  by_cases ho : D.IsOver i s
  · rw [D.localWrithe_of_over hst hne ho]
    exact if_congr (by simp [hov.1 ho]) rfl rfl
  · have hne' : ¬ SameParam j i t s := fun h => hne h.symm
    have ho' : D.IsOver j t := not_not.1 fun hu => ho ((D.isOver_xor hst hne).2 hu)
    have hlt : ¬ L j t 2 < L i s 2 := fun h => ho (hov.2 h)
    rw [hst, D.localWrithe_of_over hst.symm hne' ho', planeDet_swap]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      exact ⟨fun h' => absurd h' hlt, fun h' => absurd h' (by linarith)⟩
    · intro h
      have h1 : ¬ 0 < planeDet (deriv (D i) s) (deriv (D j) t) := fun h' => hlt (h.2 h')
      have h2 := lt_of_le_of_ne (not_lt.1 h1) hdet
      linarith

/-- The local writhes of the crossings of the projection of a link on two different curves add up
to the sum, over the pairs of parameters in one period square at which the two curves meet, of the
sign determined by the heights of the two branches and the determinant of their tangent
vectors. -/
theorem IsProjectionOf.finsum_localWrithe_eq {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {i j : Fin n} (hij : i ≠ j) :
    ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p =
      ∑ᶠ st ∈ {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
          D i st.1 = D j st.2},
        if (L j st.2 2 < L i st.1 2 ↔ 0 < planeDet (deriv (D i) st.1) (deriv (D j) st.2))
          then (1 : ℤ) else -1 :=
  (finsum_mem_eq_of_bijOn _ (D.bijOn_crossingPairs hij)
    fun _ hst => (hD.localWrithe_eq hst.2.2 fun h => hij h.1).symm).symm

/-- The parameter pairs of the crossings of two different curves of a plane diagram, taken in the
standard period square, lie in the interior of a slightly shifted period square, and this square
contains no other parameter pair of a crossing of the two curves. -/
theorem exists_crossingPairs (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    ∃ (a : ℝ) (C : Finset (ℝ × ℝ)),
      (∀ p : ℝ × ℝ, p ∈ C ↔
        p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Ico 0 (2 * Real.pi) ∧ D i p.1 = D j p.2) ∧
      (∀ p ∈ C, p ∈ Ioo a (a + 2 * Real.pi) ×ˢ Ioo a (a + 2 * Real.pi)) ∧
      ∀ p ∈ Icc a (a + 2 * Real.pi) ×ˢ Icc a (a + 2 * Real.pi), D i p.1 = D j p.2 → p ∈ C := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin := D.finite_crossingPairs hij
  set C : Finset (ℝ × ℝ) := hfin.toFinset with hCdef
  have hmemC : ∀ p : ℝ × ℝ, p ∈ C ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i p.1 = D j p.2 := fun p => by rw [hCdef, Set.Finite.mem_toFinset]; rfl
  -- a bound that keeps the crossings away from the far sides of the square
  obtain ⟨M, hM0, hM, hMC⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 2 * Real.pi ∧ ∀ p ∈ C, p.1 ≤ M ∧ p.2 ≤ M := by
    let F : Finset ℝ := insert 0 (C.image Prod.fst ∪ C.image Prod.snd)
    have hF : F.Nonempty := Finset.insert_nonempty _ _
    refine ⟨F.max' hF, Finset.le_max' F 0 (Finset.mem_insert_self _ _), ?_, fun p hp => ?_⟩
    · have hmem := Finset.max'_mem F hF
      rcases Finset.mem_insert.1 hmem with h0 | h1
      · rw [h0]; exact hpi
      · rcases Finset.mem_union.1 h1 with h2 | h2
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h2
          rw [← hpe]; exact ((hmemC p).1 hp).1.2
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h2
          rw [← hpe]; exact ((hmemC p).1 hp).2.1.2
    · exact ⟨Finset.le_max' F _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hp))),
        Finset.le_max' F _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hp)))⟩
  set ε : ℝ := (2 * Real.pi - M) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hεM : M < 2 * Real.pi - ε := by rw [hε]; linarith
  -- a parameter of the shifted period interval that is at most `M` up to a period is at most `M`
  have hred : ∀ {k : Fin n} {u u' : ℝ}, u ∈ Icc (-ε) (-ε + 2 * Real.pi) →
      u' ∈ Ico 0 (2 * Real.pi) → u' ≤ M → SameParam k k u u' → u = u' := by
    intro k u u' hu hu' hb hs
    obtain ⟨-, m, hm⟩ := hs
    have h3 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hu.2, hu'.1]
    have h4 : (-1 : ℝ) * (2 * Real.pi) < m * (2 * Real.pi) := by linarith [hu.1]
    have h5 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h3 hpi.le
    have h6 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h4 hpi.le
    have h7 : m = 0 := by
      have h5' : m < 1 := by exact_mod_cast h5
      have h6' : -1 < m := by exact_mod_cast h6
      omega
    rw [h7] at hm
    simp at hm
    linarith
  refine ⟨-ε, C, hmemC, fun p hp => ?_, fun p hp hcr => ?_⟩
  · obtain ⟨h1, h2, -⟩ := (hmemC p).1 hp
    have := hMC p hp
    exact ⟨⟨by linarith [h1.1], by linarith [this.1]⟩, ⟨by linarith [h2.1], by linarith [this.2]⟩⟩
  · -- reduce both parameters to the standard period interval
    obtain ⟨s', hs', hss⟩ := exists_sameParam_mem_Ico i p.1
    obtain ⟨t', ht', htt⟩ := exists_sameParam_mem_Ico j p.2
    have hcr' : D i s' = D j t' := by
      rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, hcr]
    have hmem' : (s', t') ∈ C := (hmemC (s', t')).2 ⟨hs', ht', hcr'⟩
    have hb := hMC _ hmem'
    have : p = (s', t') := Prod.ext (hred hp.1 hs' hb.1 hss) (hred hp.2 ht' hb.2 htt)
    rw [this]
    exact hmem'

/-- The crossings of a plane diagram at which the curve `i` passes over a different curve `j`
correspond bijectively to the pairs of parameters in one period square at which the two curves
meet with the branch of the curve `i` above. -/
theorem bijOn_overPairs_of_ne (D : PlaneDiagram n) {i j : Fin n} (hij : i ≠ j) :
    Set.BijOn (fun st : ℝ × ℝ => D i st.1)
      {st | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧ D i st.1 = D j st.2 ∧
        D.IsOver i st.1}
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨-, -, hst, ho⟩
    exact ⟨s, t, rfl, hst.symm, ho⟩
  · exact (D.bijOn_crossingPairs hij).injOn.mono fun st hst =>
      (⟨hst.1, hst.2.1, hst.2.2.1⟩ : st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
        D i st.1 = D j st.2)
  · rintro p ⟨s, t, rfl, ht, ho⟩
    obtain ⟨s', hs', hss⟩ := exists_sameParam_mem_Ico i s
    obtain ⟨t', ht', htt⟩ := exists_sameParam_mem_Ico j t
    refine ⟨(s', t'), ⟨hs', ht', ?_, (D.over_iff_of_sameParam hss).1 ho⟩,
      (D.apply_eq_of_sameParam hss).symm⟩
    show D i s' = D j t'
    rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, ht]

section Projection

variable {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- For the projection of a link, the plane projections of two points of the link agree exactly
when the corresponding points of the diagram agree. -/
theorem IsProjectionOf.planeDistSq_eq_zero_iff (hD : D.IsProjectionOf L) (i j : Fin n)
    (p : ℝ × ℝ) :
    GaussLinking.planeDistSq (fun s => Knot.coords3 (L i s)) (fun t => Knot.coords3 (L j t)) p = 0
      ↔ D i p.1 = D j p.2 := by
  rw [GaussLinking.planeDistSq_eq_zero_iff, hD.1 i p.1, hD.1 j p.2]
  simp only [Knot.coords3_apply]
  constructor
  · rintro ⟨h0, h1⟩
    simp only [vertProj, h0, h1]
  · intro h
    exact ⟨by rw [← vertProj_apply_zero (L i p.1), h, vertProj_apply_zero],
      by rw [← vertProj_apply_one (L i p.1), h, vertProj_apply_one]⟩

/-- For the projection of a link, the determinant of the projected velocities of two components
is the determinant of the tangent vectors of the two curves of the diagram. -/
theorem IsProjectionOf.crossDet_eq (hD : D.IsProjectionOf L) (i j : Fin n) (p : ℝ × ℝ) :
    GaussLinking.crossDet (fun s => Knot.coords3 (L i s)) (fun t => Knot.coords3 (L j t)) p =
      planeDet (deriv (D i) p.1) (deriv (D j) p.2) := by
  have hd : ∀ (k : Fin n) (s : ℝ), deriv (fun s => Knot.coords3 (L k s)) s =
      Knot.coords3 (deriv (L k) s) := fun k s =>
    (Knot.coords3.hasFDerivAt.comp_hasDerivAt s
      ((L.contDiff k).differentiable (by simp) s).hasDerivAt).deriv
  simp only [GaussLinking.crossDet, hd]
  simp only [Knot.coords3_apply, planeDet]
  rw [(hD.deriv_apply i p.1).1, (hD.deriv_apply i p.1).2, (hD.deriv_apply j p.2).1,
    (hD.deriv_apply j p.2).2]

/-- **The Gauss linking integral of a projection.** If a plane diagram is the vertical projection
of a link in `ℝ³`, the Gauss linking integral of two different components of the link is `2π`
times the sum of the local writhes of the crossings of the diagram on the two corresponding
curves. -/
theorem IsProjectionOf.linkingIntegral_eq (hD : D.IsProjectionOf L) {i j : Fin n} (hij : i ≠ j) :
    Knot.linkingIntegral (L i) (L j) = 2 * Real.pi *
      ((∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p : ℤ) : ℝ) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨a, C, hmemC, hC, hzero⟩ := D.exists_crossingPairs hij
  set c₁ : ℝ → ℝ × ℝ × ℝ := fun s => Knot.coords3 (L i s) with hc₁
  set c₂ : ℝ → ℝ × ℝ × ℝ := fun t => Knot.coords3 (L j t) with hc₂
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  have hcne : ∀ s t, c₁ s ≠ c₂ t := fun s t h =>
    hij (L.injective (Knot.coords3_injective h)).1
  have hdet : ∀ p ∈ C, GaussLinking.crossDet c₁ c₂ p ≠ 0 := fun p hp => by
    rw [hD.crossDet_eq]
    exact D.planeDet_deriv_ne_zero ((hmemC p).1 hp).2.2 (hne _ _)
  -- the crossing formula for the Gauss linking integral
  have key := GaussLinking.gaussLinking_eq_sum_crossings (c₁ := c₁) (c₂ := c₂) hpi
    (Knot.coords3.contDiff.comp ((L.contDiff i).of_le ENat.LEInfty.out))
    (Knot.coords3.contDiff.comp ((L.contDiff j).of_le ENat.LEInfty.out))
    (fun s => congrArg Knot.coords3 (L.periodic i s))
    (fun t => congrArg Knot.coords3 (L.periodic j t)) hcne hC
    (fun p hp => (hD.planeDistSq_eq_zero_iff i j p).2 ((hmemC p).1 hp).2.2)
    (fun p hp hz => hzero p hp ((hD.planeDistSq_eq_zero_iff i j p).1 hz)) hdet
  -- compare the two sums term by term
  have hset : {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i st.1 = D j st.2} = ↑C := by
    ext p; exact (hmemC p).symm
  have hsum := hD.finsum_localWrithe_eq hij
  rw [hset, finsum_mem_coe_finset] at hsum
  show GaussLinking.gaussLinking (2 * Real.pi) c₁ c₂ = _
  rw [key, hsum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hcr : D i p.1 = D j p.2 := ((hmemC p).1 hp).2.2
  have hh : GaussLinking.heightDiff c₁ c₂ p ≠ 0 :=
    GaussLinking.heightDiff_ne_zero (hcne p.1 p.2) ((hD.planeDistSq_eq_zero_iff i j p).2 hcr)
  have hheight : GaussLinking.heightDiff c₁ c₂ p = L i p.1 2 - L j p.2 2 := rfl
  rw [mul_assoc, sign_mul_sign_eq_ite hh (hdet p hp), hD.crossDet_eq, hheight]
  congr 1
  have hiff : (0 < L i p.1 2 - L j p.2 2) ↔ L j p.2 2 < L i p.1 2 := sub_pos
  by_cases hc : (L j p.2 2 < L i p.1 2 ↔ 0 < planeDet (deriv (D i) p.1) (deriv (D j) p.2))
  · rw [if_pos hc, if_pos (hiff.trans hc)]; simp
  · rw [if_neg hc, if_neg fun h' => hc (hiff.symm.trans h')]; simp

/-- **The Gauss linking integral by the overcrossings.** If a plane diagram is the vertical
projection of a link in `ℝ³`, the Gauss linking integral of two different components `i` and `j`
of the link is `4π` times the sum of the local writhes of the crossings of the diagram at which
the curve `i` passes over the curve `j`. -/
theorem IsProjectionOf.linkingIntegral_eq_over (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    Knot.linkingIntegral (L i) (L j) = 4 * Real.pi *
      ((∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p : ℤ) : ℝ) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨a, C, hmemC, hC, hzero⟩ := D.exists_crossingPairs hij
  set c₁ : ℝ → ℝ × ℝ × ℝ := fun s => Knot.coords3 (L i s) with hc₁
  set c₂ : ℝ → ℝ × ℝ × ℝ := fun t => Knot.coords3 (L j t) with hc₂
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  have hcne : ∀ s t, c₁ s ≠ c₂ t := fun s t h =>
    hij (L.injective (Knot.coords3_injective h)).1
  have hdet : ∀ p ∈ C, GaussLinking.crossDet c₁ c₂ p ≠ 0 := fun p hp => by
    rw [hD.crossDet_eq]
    exact D.planeDet_deriv_ne_zero ((hmemC p).1 hp).2.2 (hne _ _)
  -- the crossing formula for the Gauss linking integral, by the overcrossings
  have key := GaussLinking.gaussLinking_eq_sum_over (c₁ := c₁) (c₂ := c₂) hpi
    (Knot.coords3.contDiff.comp ((L.contDiff i).of_le ENat.LEInfty.out))
    (Knot.coords3.contDiff.comp ((L.contDiff j).of_le ENat.LEInfty.out))
    (fun s => congrArg Knot.coords3 (L.periodic i s))
    (fun t => congrArg Knot.coords3 (L.periodic j t)) hcne hC
    (fun p hp => (hD.planeDistSq_eq_zero_iff i j p).2 ((hmemC p).1 hp).2.2)
    (fun p hp hz => hzero p hp ((hD.planeDistSq_eq_zero_iff i j p).1 hz)) hdet
  -- the parameter pairs of the overcrossings
  have hset : {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
      D i st.1 = D j st.2 ∧ D.IsOver i st.1} =
      ↑(C.filter fun p => 0 < GaussLinking.heightDiff c₁ c₂ p) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hmemC]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, sub_pos.2 ((hD.2 i j p.1 p.2 h3 (hne _ _)).1 h4)⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, (hD.2 i j p.1 p.2 h3 (hne _ _)).2 (sub_pos.1 h4)⟩
  have hsum := finsum_mem_eq_of_bijOn _ (D.bijOn_overPairs_of_ne hij)
    fun st hst => (D.localWrithe_of_over hst.2.2.1 (hne _ _) hst.2.2.2).symm
  rw [hset, finsum_mem_coe_finset] at hsum
  show GaussLinking.gaussLinking (2 * Real.pi) c₁ c₂ = _
  rw [key, ← hsum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd := hdet p (Finset.mem_filter.1 hp).1
  rw [hD.crossDet_eq] at hd ⊢
  congr 1
  rcases lt_or_gt_of_ne hd with h | h
  · rw [sign_neg h, if_neg (not_lt.2 h.le)]; simp
  · rw [sign_pos h, if_pos h]; simp

/-- **The Gauss linking integral by the undercrossings.** If a plane diagram is the vertical
projection of a link in `ℝ³`, the Gauss linking integral of two different components `i` and `j`
of the link is `4π` times the sum of the local writhes of the crossings of the diagram at which
the curve `j` passes over the curve `i`. -/
theorem IsProjectionOf.linkingIntegral_eq_under (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    Knot.linkingIntegral (L i) (L j) = 4 * Real.pi *
      ((∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t}, D.localWrithe p : ℤ) : ℝ) := by
  rw [L.linkingIntegral_symm hij, hD.linkingIntegral_eq_over hij.symm]
  have hset : {p | ∃ s t, D j s = p ∧ D i t = p ∧ D.IsOver j s} =
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t} := by
    ext p
    exact ⟨fun ⟨s, t, h1, h2, h3⟩ => ⟨t, s, h2, h1, h3⟩,
      fun ⟨s, t, h1, h2, h3⟩ => ⟨t, s, h2, h1, h3⟩⟩
  rw [hset]

end Projection

end PlaneDiagram

end Diagram
