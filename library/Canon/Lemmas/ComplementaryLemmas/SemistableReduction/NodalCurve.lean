import Canon.Lemmas.FurtherNotions.EllipticCurve.Integral

/-!
# The curve `y² + x y = x³ + a`

## Main results

* `ComplementaryLemmas.SemistableReduction.mem_of_pderiv_mem`: the curve `y² + x y = x³ + a` is smooth
  outside the origins of the fibres where `a` vanishes.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MvPolynomial
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas.SemistableReduction

/-- The Weierstrass curve `y² + x y = x³ + a`. -/
def nodalCurve {R : Type*} [CommRing R] (a : R) : Projective R :=
  ⟨1, 0, 0, 0, a⟩

/-- The only singular point of the curve `y² + x y = x³ + a` is the origin, for `a = 0`. -/
theorem eq_zero_of_not_nonsingular {K : Type*} [Field K] {a : K} (ha : 1 + 432 * a ≠ 0)
    {P : Fin 3 → K} (hP : (nodalCurve a).Equation P) (h0 : P ≠ 0)
    (h : ¬ (nodalCurve a).Nonsingular P) : P 0 = 0 ∧ P 1 = 0 ∧ a = 0 := by
  rw [Projective.nonsingular_iff, not_and] at h
  have h' := h hP
  push Not at h'
  rw [Projective.equation_iff] at hP
  obtain ⟨hx, hy, hz⟩ := h'
  simp only [nodalCurve] at hP hx hy hz
  have hZ : P 2 ≠ 0 := by
    intro h2
    have h00 : P 0 = 0 := by
      refine pow_eq_zero_iff (n := 3) (by decide) |>.1 ?_
      rw [h2] at hP
      linear_combination -hP
    have h11 : P 1 = 0 := by
      refine pow_eq_zero_iff (n := 2) (by decide) |>.1 ?_
      rw [h2, h00] at hz
      linear_combination hz
    exact h0 (funext fun i => by fin_cases i <;> assumption)
  have hX : P 0 = -2 * P 1 := by
    refine mul_right_cancel₀ hZ ?_
    linear_combination hy
  have hY : P 1 = 0 := by
    by_contra h1
    have h12 : P 2 = 12 * P 1 := by
      refine mul_right_cancel₀ h1 ?_
      rw [hX] at hx
      linear_combination hx
    rw [hX, h12] at hP
    have h4 : (4 : K) * (1 + 432 * a) = 0 := by
      refine mul_right_cancel₀ (pow_ne_zero 3 h1) ?_
      linear_combination -hP
    have h4' : (4 : K) = 0 := (mul_eq_zero.1 h4).resolve_right ha
    exact hZ (h12.trans (by linear_combination 3 * P 1 * h4'))
  refine ⟨by rw [hX, hY, mul_zero], hY, ?_⟩
  refine (mul_eq_zero.1 ?_).resolve_right (pow_ne_zero 3 hZ)
  rw [hX, hY] at hP
  linear_combination -hP

/-- If the partial derivatives in the other coordinates vanish at a point of a chart, the point is
singular. -/
theorem not_nonsingular_of_pderiv {R : Type u} [CommRing R] {W : Projective R} {j : Fin 3}
    {K : Type*} [Field K] [Algebra R K] (π : ChartRing W j →ₐ[R] K)
    (h : ∀ k ≠ j, π (aeval (chartCoord W j) (pderiv k W.polynomial)) = 0) :
    ¬ (W⁄K).Nonsingular fun i => π (chartCoord W j i) := by
  intro hns
  have h0 : ∀ k ≠ j, eval (fun i => π (chartCoord W j i)) (pderiv k (W⁄K).polynomial) = 0 := by
    intro k hk
    have := h k hk
    change eval _ (pderiv k (Projective.map W (algebraMap R K)).polynomial) = 0
    rw [Projective.map_polynomial, pderiv_map, eval_map]
    rw [← AlgHom.comp_apply, comp_aeval, aeval_def] at this
    exact this
  have hj : π (chartCoord W j j) = 1 := by rw [chartCoord_self, map_one]
  have hE := Projective.polynomial_relation (W' := W⁄K) fun i => π (chartCoord W j i)
  rw [show eval _ _ = _ from hns.1, mul_zero] at hE
  replace hns := hns.2
  simp only [Projective.polynomialX, Projective.polynomialY, Projective.polynomialZ] at hns hE
  have hE' := hE.symm
  rw [← Fin.sum_univ_three fun i => π (chartCoord W j i) * eval (fun i => π (chartCoord W j i))
      (pderiv i (W⁄K).polynomial),
    Finset.sum_eq_single j (fun k _ hk => by rw [h0 k hk, mul_zero]) (by simp), hj, one_mul] at hE'
  have hall : ∀ k, eval (fun i => π (chartCoord W j i)) (pderiv k (W⁄K).polynomial) = 0 :=
    fun k => by
      by_cases hk : k = j
      · rw [hk, hE']
      · exact h0 k hk
  simp [hall] at hns

theorem nodalCurve_baseChange {R : Type*} [CommRing R] (a : R) (A : Type*) [CommRing A]
    [Algebra R A] : (nodalCurve a)⁄A = nodalCurve (algebraMap R A a) := by
  ext <;> simp [nodalCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- A point of a chart of the curve `y² + x y = x³ + a` where the chart is not smooth is the
origin, and `a` vanishes there. -/
theorem mem_of_pderiv_mem {R : Type u} [CommRing R] {a : R} (ha : IsUnit (1 + 432 * a)) {j : Fin 3}
    (q : Ideal (ChartRing (nodalCurve a) j)) [q.IsPrime]
    (h : ∀ k ≠ j, aeval (chartCoord (nodalCurve a) j) (pderiv k (nodalCurve a).polynomial) ∈ q) :
    chartCoord (nodalCurve a) j 0 ∈ q ∧ chartCoord (nodalCurve a) j 1 ∈ q ∧
      algebraMap R _ a ∈ q := by
  let K := q.ResidueField
  let π : ChartRing (nodalCurve a) j →ₐ[R] K := IsScalarTower.toAlgHom R _ K
  have hπ (x : ChartRing (nodalCurve a) j) : π x = 0 ↔ x ∈ q :=
    Ideal.algebraMap_residueField_eq_zero
  have h1 := not_nonsingular_of_pderiv π fun k hk => (hπ _).2 (h k hk)
  have h2 := equation_algHom π
  rw [nodalCurve_baseChange] at h1 h2
  have h3 := eq_zero_of_not_nonsingular (by
    have := (ha.map (algebraMap R K)).ne_zero
    rwa [map_add, map_mul, map_one, map_ofNat] at this) h2 (fun h0 => one_ne_zero (α := K) (by
      rw [← map_one π, ← chartCoord_self (nodalCurve a) j]
      exact congrFun h0 j)) h1
  exact ⟨(hπ _).1 h3.1, (hπ _).1 h3.2.1, (hπ _).1 ((π.commutes a).trans h3.2.2)⟩

theorem chartCoord_nodalCurve {R : Type u} [CommRing R] (a : R) :
    chartCoord (nodalCurve a) 2 1 ^ 2 + chartCoord (nodalCurve a) 2 0 *
      chartCoord (nodalCurve a) 2 1 = chartCoord (nodalCurve a) 2 0 ^ 3 + algebraMap R _ a := by
  have h := (equation_algebra_iff _ _).1 (equation_chartCoord (nodalCurve a) 2)
  rw [chartCoord_self, show (nodalCurve a).a₁ = 1 from rfl, show (nodalCurve a).a₂ = 0 from rfl,
    show (nodalCurve a).a₃ = 0 from rfl, show (nodalCurve a).a₄ = 0 from rfl,
    show (nodalCurve a).a₆ = a from rfl, map_one, map_zero] at h
  linear_combination h

theorem isUnit_one_add {R : Type*} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 + 432 * a) := by
  by_contra h
  have h1 := (IsLocalRing.maximalIdeal R).sub_mem ((IsLocalRing.mem_maximalIdeal _).2 h)
    (Ideal.mul_mem_left _ 432 ha)
  rw [add_sub_cancel_right] at h1
  exact (IsLocalRing.mem_maximalIdeal _).1 h1 isUnit_one

end ComplementaryLemmas.SemistableReduction
