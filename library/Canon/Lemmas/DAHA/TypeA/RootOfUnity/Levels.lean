/-
The levels of refined Chern–Simons theory separate rational functions.
-/
import Canon.DAHA.TypeA.KnotOperator
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Roots

/-!
# The levels separate rational functions

For every `β` there are levels with roots of unity of every large order, and a polynomial in
`q^(1/2)`, `t^(1/2)` that vanishes at all of them is zero.

## Main results

* `DAHA.TypeA.exists_isRefinedLevel`: levels with compatible roots and a root `q^(1/(2N))`.
* `DAHA.TypeA.eq_zero_of_aeval_level_eq_zero`: polynomials that vanish at all levels.
* `DAHA.TypeA.eq_of_isRationalValue_levels`: rational functions with equal values at all levels.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

/-- The level `k = β + 2j` has a primitive root `z` of order `2N(k + βN)`, and `r = z^N` is
compatible. -/
theorem exists_isRefinedLevel (n j : ℕ) {β : ℕ} (hβ : 0 < β) :
    ∃ z : ℂˣ, IsPrimitiveRoot (z ^ (n + 1)) (2 * (β + 2 * j + β * (n + 1))) ∧
      IsPrimitiveRoot (z ^ 2) ((n + 1) * (β + 2 * j + β * (n + 1))) ∧
      IsRefinedLevel n (β + 2 * j) β (z ^ (n + 1)) ((z ^ (n + 1)) ^ β) ∧
      (z ^ (n + 1)) ^ ((β + 2 * j + β * (n + 1)) * (β + 2 * j + β)) = 1 := by
  set M := β + 2 * j + β * (n + 1) with hM
  have hM0 : 2 * ((n + 1) * M) ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ hM0
  set z : ℂˣ := (hζ.isUnit hM0).unit
  have hz : IsPrimitiveRoot z (2 * ((n + 1) * M)) := IsPrimitiveRoot.coe_units_iff.1 hζ
  have hr : IsPrimitiveRoot (z ^ (n + 1)) (2 * M) :=
    hz.pow (Nat.pos_of_ne_zero hM0) (mul_left_comm 2 (n + 1) M)
  refine ⟨z, hr, hz.pow (Nat.pos_of_ne_zero hM0) rfl,
    ⟨by omega, hβ, ?_, rfl⟩, ?_⟩
  · exact (IsPrimitiveRoot.coe_units_iff.2 hr).pow (by positivity) rfl
  · rw [show M * (β + 2 * j + β) = 2 * M * (β + j) by ring, pow_mul, hr.pow_eq_one, one_pow]

/-- `X^(d 0 + β d 1)` separates the monomials of first degree below `β`. -/
theorem coeff_aeval_pow_substitution {A : MvPolynomial (Fin 2) ℚ} {β : ℕ}
    (hA : A.totalDegree < β) {d : Fin 2 →₀ ℕ} (hd : d ∈ A.support) :
    (aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β] A).coeff (d 0 + β * d 1) =
      A.coeff d := by
  have hdeg : ∀ c ∈ A.support, c 0 < β := fun c hc => by
    refine lt_of_le_of_lt ?_ hA
    refine le_trans ?_ (le_totalDegree hc)
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    omega
  conv_lhs => rw [A.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single d]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [← pow_mul, ← pow_add, Polynomial.coeff_X_pow]
  · intro c hc hne
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul,
      ← pow_add, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul_X_pow]
    refine if_neg fun he => hne ?_
    have h0 : c 0 = d 0 := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hdeg c hc),
        Nat.mod_eq_of_lt (hdeg d hd)] using (congrArg (· % β) he).symm
    ext i
    fin_cases i
    · exact h0
    · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < β)
        (show β * c 1 = β * d 1 by omega)
  · exact fun h => absurd hd h

/-- **A polynomial that vanishes at every level is zero.** -/
theorem eq_zero_of_aeval_level_eq_zero (n g : ℕ) {A : MvPolynomial (Fin 2) ℚ}
    (h : ∀ (k β : ℕ) (r v z : ℂˣ), IsRefinedLevel n k β r v →
      r ^ ((k + β * (n + 1)) * (k + β)) = 1 → z ^ (n + 1) = r →
      IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) → g ≤ k →
      aeval ![(r : ℂ), (v : ℂ)] A = 0) : A = 0 := by
  by_contra hA
  obtain ⟨d, hd⟩ := (support_nonempty).2 hA
  set β := A.totalDegree + 1
  set P := aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β] A
  have hP : P ≠ 0 := fun hP => by
    have := coeff_aeval_pow_substitution (Nat.lt_succ_self A.totalDegree) hd
    rw [show aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β] A = 0 from hP] at this
    exact mem_support_iff.1 hd (by simpa using this.symm)
  choose z hr hz hlev hroot using fun j : ℕ =>
    exists_isRefinedLevel n (g + j) (β := β) (Nat.succ_pos _)
  refine Set.infinite_range_of_injective (f := fun j : ℕ => ((z j ^ (n + 1) : ℂˣ) : ℂ))
    (fun i j hij => ?_)
    ((Polynomial.finite_setOfPred_isRoot (p := P.map (algebraMap ℚ ℂ))
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hP)).subset ?_)
  · have := (Units.ext hij ▸ hr i).unique (hr j)
    omega
  · rintro _ ⟨j, rfl⟩
    have h0 := h _ _ _ _ (z j) (hlev j) (hroot j) rfl (hz j) (by omega)
    show Polynomial.eval ((z j ^ (n + 1) : ℂˣ) : ℂ) (P.map _) = 0
    rw [Polynomial.eval_map_algebraMap]
    refine Eq.trans ?_ h0
    refine AlgHom.congr_fun (φ₁ := (Polynomial.aeval ((z j ^ (n + 1) : ℂˣ) : ℂ)).comp
      (aeval ![(Polynomial.X : Polynomial ℚ), Polynomial.X ^ β])) (φ₂ := aeval _) ?_ A
    exact MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp

/-- **Rational functions with the same values at every level are equal.** -/
theorem eq_of_isRationalValue_levels (n g : ℕ) {x y : FractionRing (MvPolynomial (Fin 2) ℚ)}
    (h : ∀ (k β : ℕ) (r v z : ℂˣ), IsRefinedLevel n k β r v →
      r ^ ((k + β * (n + 1)) * (k + β)) = 1 → z ^ (n + 1) = r →
      IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) → g ≤ k → ∃ w,
      IsRationalValue ![(r : ℂ), (v : ℂ)] x w ∧ IsRationalValue ![(r : ℂ), (v : ℂ)] y w) :
    x = y := by
  obtain ⟨A₀, B₀, hB₀, hAB⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) ℚ) (x - y)
  have hA₀ : A₀ = 0 := by
    refine eq_zero_of_aeval_level_eq_zero n g fun k β r v z hlev hroot hz hζ hg => ?_
    obtain ⟨w, ⟨A, B, hB, hx, hxw⟩, C, D, hD, hy, hyw⟩ := h k β r v z hlev hroot hz hζ hg
    have key : A₀ * (B * D) = B₀ * (A * D - C * B) := by
      refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
        (FractionRing (MvPolynomial (Fin 2) ℚ)) ?_
      rw [div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hB₀)] at hAB
      simp only [map_mul, map_sub, hAB, ← hx, ← hy]
      ring
    have h0 := congrArg (aeval ![(r : ℂ), (v : ℂ)]) key
    simp only [map_mul, map_sub, ← hxw, ← hyw] at h0
    exact (mul_eq_zero.1 (h0.trans (by ring : _ = (0 : ℂ)))).resolve_right (mul_ne_zero hB hD)
  rw [hA₀, map_zero, zero_div] at hAB
  exact sub_eq_zero.1 hAB.symm

end DAHA.TypeA
