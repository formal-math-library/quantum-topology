/-
Multiplications on infinite complex projective space in cohomology.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Polynomial

/-!
# Multiplications on infinite complex projective space

A multiplication on infinite complex projective space for which a point is neutral up to homotopy
pulls every class of degree two back to the sum of its pull-backs along the two projections.

## Main results

* `ComplementaryLemmas.ProjectiveSpace.map_multiplication`.
-/

open AlgebraicTopology MvPolynomial

noncomputable section

namespace ComplementaryLemmas.ProjectiveSpace

variable {R : Type} [CommRing R]

/-- Every class of degree two of the square is a sum of pull-backs along the projections. -/
theorem exists_eq_add (c : singularCohomologyB R (Point × Point) R 2) :
    ∃ a b : singularCohomologyB R Point R 2,
      singularCohomologyB.map R R 2 ContinuousMap.fst a +
        singularCohomologyB.map R R 2 ContinuousMap.snd b = c := by
  have key (Q : MvPolynomial (Fin 2) R) : ∃ a b : singularCohomologyB R Point R 2,
      DirectSum.of (fun n => singularCohomologyB R (Point × Point) R n) 2
          (singularCohomologyB.map R R 2 ContinuousMap.fst a +
            singularCohomologyB.map R R 2 ContinuousMap.snd b) =
        evenEval R ![2, 2] (even_pair even_two even_two) (classPair R
          (singularCohomologyB.map R R 2 (ContinuousMap.fst : C(Point × Point, Point)) (x R))
          (singularCohomologyB.map R R 2 (ContinuousMap.snd : C(Point × Point, Point)) (x R)))
            (weightedHomogeneousComponent ![2, 2] 2 Q) := by
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, b, h⟩ := hp
      obtain ⟨a', b', h'⟩ := hq
      refine ⟨a + a', b + b', ?_⟩
      simp only [map_add] at h h' ⊢
      rw [← h, ← h']
      abel
    | monomial d r =>
      rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight ![2, 2] d)
        (isWeightedHomogeneous_monomial _ d r rfl)]
      split_ifs with h
      · rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at h
        change 2 = d 0 * 2 + d 1 * 2 at h
        have h' : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
          rcases Nat.eq_zero_or_pos (d 0) with h₀ | h₀
          · refine Or.inr (Finsupp.ext fun i => ?_)
            fin_cases i
            · simpa using h₀
            · simp only [Fin.mk_one, Finsupp.single_eq_same]
              omega
          · refine Or.inl (Finsupp.ext fun i => ?_)
            fin_cases i
            · simp only [Fin.zero_eta, Finsupp.single_eq_same]
              omega
            · have : d 1 = 0 := by omega
              simpa using this
        have e (i : Fin 2) : monomial (Finsupp.single i 1) r = r • MvPolynomial.X i := by
          rw [MvPolynomial.X, smul_monomial, smul_eq_mul, mul_one]
        rcases h' with rfl | rfl
        · refine ⟨r • x R, 0, ?_⟩
          rw [e, map_smul, map_smul, map_zero, add_zero, evenEval_X]
          exact DirectSum.of_smul R 2 r _
        · refine ⟨0, r • x R, ?_⟩
          rw [e, map_smul, map_smul, map_zero, zero_add, evenEval_X]
          exact DirectSum.of_smul R 2 r _
      · exact ⟨0, 0, by simp only [map_zero, add_zero]⟩
  obtain ⟨Q, hQ⟩ := (bijective_evenEval_square R).2
    (DirectSum.of (fun n => singularCohomologyB R (Point × Point) R n) 2 c)
  obtain ⟨a, b, h⟩ := key Q
  refine ⟨a, b, DirectSum.of_injective 2 (h.trans ?_)⟩
  rw [← of_evenEval_apply, hQ, DirectSum.of_eq_same]

/-- **A multiplication in cohomology.**  If a point is neutral up to homotopy for a multiplication
on infinite complex projective space, a class of degree two pulls back to the sum of its pull-backs
along the projections. -/
theorem map_multiplication {m : C(Point × Point, Point)} {p : Point}
    (hl : (m.comp ((ContinuousMap.const Point p).prodMk (ContinuousMap.id Point))).Homotopic
      (ContinuousMap.id Point))
    (hr : (m.comp ((ContinuousMap.id Point).prodMk (ContinuousMap.const Point p))).Homotopic
      (ContinuousMap.id Point)) (c : singularCohomologyB R Point R 2) :
    singularCohomologyB.map R R 2 m c = singularCohomologyB.map R R 2 ContinuousMap.fst c +
      singularCohomologyB.map R R 2 ContinuousMap.snd c := by
  obtain ⟨a, b, h⟩ := exists_eq_add (singularCohomologyB.map R R 2 m c)
  have hc : singularCohomologyB.map R R 2 (ContinuousMap.const Point p) = 0 :=
    singularCohomologyB.map_const R R two_ne_zero p
  have hb : b = c := by
    have e := congrArg (singularCohomologyB.map R R 2
      ((ContinuousMap.const Point p).prodMk (ContinuousMap.id Point))) h
    rw [map_add, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_apply_eq_of_homotopic 2 hl,
      singularCohomologyB.map_id] at e
    change singularCohomologyB.map R R 2 (ContinuousMap.const Point p) a +
      singularCohomologyB.map R R 2 (ContinuousMap.id Point) b = c at e
    rwa [hc, singularCohomologyB.map_id, LinearMap.zero_apply, zero_add] at e
  have ha : a = c := by
    have e := congrArg (singularCohomologyB.map R R 2
      ((ContinuousMap.id Point).prodMk (ContinuousMap.const Point p))) h
    rw [map_add, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_apply_eq_of_homotopic 2 hr,
      singularCohomologyB.map_id] at e
    change singularCohomologyB.map R R 2 (ContinuousMap.id Point) a +
      singularCohomologyB.map R R 2 (ContinuousMap.const Point p) b = c at e
    rwa [hc, singularCohomologyB.map_id, LinearMap.zero_apply, add_zero] at e
  rw [← h, ha, hb]

end ComplementaryLemmas.ProjectiveSpace
