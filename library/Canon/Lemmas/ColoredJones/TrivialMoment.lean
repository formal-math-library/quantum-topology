/-
The polynomials in the colour that give the coefficients of the coloured Jones polynomials at
`q = e^h`.
-/
import Canon.MelvinMorton.ReducedExpansion
import Canon.Lemmas.MelvinMorton.ColourExpansion
import Canon.Lemmas.MelvinMorton.ReducedExpansionValues
import Canon.Lemmas.MelvinMorton.ZSeries
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# The coefficients at `q = e^h` as polynomials in the colour

For each `k` the coefficient of `hᵏ` in `J_N(K; e^h)` is, for `N ≥ 1`, the value at `N` of one
polynomial, whose value at `0` comes from the row of degree `0` in the colour of the
Melvin–Morton expansion in powers of `q - 1`.

## Main results

* `ColoredJones.exists_momentPolynomial`: these polynomials and their values at `0`.
* `ColoredJones.exists_momentPolynomial_trefoils`: these values for the trefoils and `k = 2, 3`.
-/

noncomputable section

open scoped Manifold Nat

namespace ColoredJones

open PowerSeries

/-- The expansion at `q = e^h` is the expansion in powers of `q - 1` followed by the substitution
of `e^h - 1`. -/
theorem expExpansion_one_eq_subst_expandAtOne (V : LaurentPolynomial ℤ) :
    LaurentPolynomial.expExpansion 1 V =
      ((MelvinMorton.expandAtOne V).map (Int.castRingHom ℚ)).subst (PowerSeries.exp ℚ - 1) := by
  have ha : HasSubst (PowerSeries.exp ℚ - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have key : LaurentPolynomial.expExpansion 1 =
      ((substAlgHom ha).toRingHom.comp (PowerSeries.map (Int.castRingHom ℚ))).comp
        MelvinMorton.expandAtOne := by
    set ψ := (substAlgHom ha).toRingHom.comp (PowerSeries.map (Int.castRingHom ℚ)) with hψ
    have hu : Units.map ψ.toMonoidHom MelvinMorton.onePlusX = expUnitB 1 := by
      apply Units.ext
      have h : ψ (1 + PowerSeries.X) = PowerSeries.exp ℚ := by
        rw [map_add, map_one, hψ, RingHom.comp_apply, PowerSeries.map_X]
        show 1 + substAlgHom ha PowerSeries.X = _
        rw [substAlgHom_X, add_sub_cancel]
      rw [Units.coe_map, coe_expUnit, rescale_one, RingHom.id_apply]
      exact h
    refine RingHom.ext fun p => ?_
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, map_mul]
      congr 1
      · simp [LaurentPolynomial.expExpansion]
      · rw [RingHom.comp_apply, LaurentPolynomial.expExpansion, LaurentPolynomial.eval₂_T, ← hu,
          MelvinMorton.expandAtOne, LaurentPolynomial.eval₂_T, ← map_zpow, Units.coe_map]
        rfl
  rw [key]
  exact congrFun (coe_substAlgHom ha) _

/-- For each `k` the coefficients of `hᵏ` are the values of a polynomial in the colour, and its
value at `0` is a combination of the numbers `D_{0,n}`. -/
theorem exists_momentPolynomial
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℕ) :
    ∃ P : Polynomial ℂ,
      P.eval 0 = ((∑ n ∈ Finset.range (k + 1), MelvinMorton.reducedExpansionCoeff K 0 n *
        PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ n) : ℚ) : ℂ) ∧
      ∀ N : ℕ, 1 ≤ N → P.eval (N : ℂ) =
        (ofLink K N).coeff.sum fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := by
  choose P hP huniq using fun n => MelvinMorton.existsUnique_polynomial_coeff_expandAtOne_ofLink K n
  have hD : ∀ n, MelvinMorton.reducedExpansionCoeff K 0 n = (P n).coeff 0 := by
    intro n
    have h := MelvinMorton.existsUnique_polynomial_coeff_expandAtOne_ofLink K n
    rw [MelvinMorton.reducedExpansionCoeff, dif_pos h, huniq n _ h.choose_spec.1]
  refine ⟨(∑ n ∈ Finset.range (k + 1), Polynomial.C (PowerSeries.coeff k
    ((PowerSeries.exp ℚ - 1) ^ n)) * (P n).comp (Polynomial.X ^ 2)).map (algebraMap ℚ ℂ), ?_,
    fun N hN => ?_⟩
  · rw [← Nat.cast_zero (R := ℂ),
      Polynomial.eval_natCast_map, eq_ratCast, Rat.cast_inj]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [hD, Polynomial.coeff_zero_eq_eval_zero, mul_comm]
  · rw [Polynomial.eval_natCast_map, eq_ratCast]
    obtain ⟨V, hV, -⟩ := hP 0 N hN
    have hk : ∀ n, ((PowerSeries.coeff n (MelvinMorton.expandAtOne V) : ℤ) : ℚ) =
        (P n).eval ((N : ℚ) ^ 2) := by
      intro n
      obtain ⟨V', hV', h'⟩ := hP n N hN
      rw [MelvinMorton.mapDomain_four_mul_injective (hV.trans hV'.symm)]
      exact h'
    have e : LaurentPolynomial.expExpansion (1 / 4) (ofLink K N) =
        LaurentPolynomial.expExpansion 1 V := by
      rw [← hV, LaurentPolynomial.expExpansion_mapDomain_mul]
      norm_num
    have h1 : PowerSeries.coeff k (LaurentPolynomial.expExpansion 1 V) =
        (∑ i ∈ (ofLink K N).coeff.support,
          ((ofLink K N).coeff i : ℚ) * ((i : ℚ) * (1 / 4)) ^ k) / (k ! : ℚ) := by
      rw [← e, LaurentPolynomial.coeff_expExpansion_eq_sum]
    rw [expExpansion_one_eq_subst_expandAtOne,
      MelvinMorton.coeff_subst_eq_sum_range_rat (by simp)] at h1
    have h2 : Polynomial.eval (N : ℚ) (∑ n ∈ Finset.range (k + 1),
        Polynomial.C (PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ n)) *
          (P n).comp (Polynomial.X ^ 2)) =
        (∑ i ∈ (ofLink K N).coeff.support,
          ((ofLink K N).coeff i : ℚ) * ((i : ℚ) * (1 / 4)) ^ k) / (k ! : ℚ) := by
      rw [← h1, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [hk, mul_comm]
    rw [h2, Finsupp.sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The colour `1` gives `D_{0,1} = 0`. -/
theorem reducedExpansionCoeff_zero_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    MelvinMorton.reducedExpansionCoeff K 0 1 = 0 := by
  obtain ⟨P, hdeg, hP⟩ := MelvinMorton.exists_polynomial_coeff_expandAtOne_ofLink K 1
  obtain ⟨V, hV, hc⟩ := hP 1 le_rfl
  rw [MelvinMorton.ofLink_colour_one, ← MelvinMorton.mapDomain_four_mul_one] at hV
  rw [MelvinMorton.mapDomain_four_mul_injective hV, map_one] at hc
  rw [MelvinMorton.reducedExpansionCoeff_eq_coeff K 1 P hP]
  rw [Polynomial.eq_C_of_natDegree_le_zero (p := P) (by omega), Polynomial.eval_C,
    PowerSeries.coeff_one] at hc
  simpa using hc.symm

/-- The trefoils have the values `1`, `-2` and `1`, `2` for `k = 2, 3`. -/
theorem exists_momentPolynomial_trefoils :
    ∀ x ∈ [(Knot.rightTrefoil.toSphere, 2, (1 : ℂ)), (Knot.rightTrefoil.toSphere, 3, -2),
      (Knot.leftTrefoil.toSphere, 2, 1), (Knot.leftTrefoil.toSphere, 3, 2)],
    ∃ P : Polynomial ℂ, P.eval 0 = x.2.2 ∧ ∀ N : ℕ, 1 ≤ N → P.eval (N : ℂ) =
      (ofLink x.1 N).coeff.sum fun i c =>
        (c : ℂ) * ((i : ℂ) / 4) ^ x.2.1 / (x.2.1 ! : ℂ) := by
  intro x hx
  obtain ⟨P, hP0, hP⟩ := exists_momentPolynomial x.1 x.2.1
  refine ⟨P, hP0.trans ?_, hP⟩
  obtain ⟨⟨r0, -⟩, r3, -⟩ := MelvinMorton.reducedExpansionCoeff_rightTrefoil
  obtain ⟨⟨l0, -⟩, l3, -⟩ := MelvinMorton.reducedExpansionCoeff_leftTrefoil
  have hD := reducedExpansionCoeff_zero_one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [Finset.sum_range_succ, r0, r3, l0, l3, hD, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, Nat.factorial] <;>
    norm_num

end ColoredJones

end
