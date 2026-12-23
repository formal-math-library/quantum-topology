/-
Tests for the refined motivic series.
-/
import Canon.KnotsQuivers.RefinedField
import Canon.KnotsQuivers.RefinedSeries
import Canon.KnotsQuivers.Specialization
import Canon.Lemmas.QuiverSeries.RationalForm.Pochhammer
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the quiver series in four variables

* values in degree zero, one and two for one vertex and for two vertices, in any field;
* the trefoil: at `(a, q, t/q, q)` the coefficients of degree one and two, times `(q²; q²)_r`,
  are the superpolynomials (Pr-31), and at `(a, q, -1, q)` that of degree one is (PxC-31);
* at `(a, q, 1, -q)` it is the specialised series; at `(a, q, -t, -q)` each coefficient is a
  Laurent polynomial in `t` whose value at `t = -1` is that of the specialised series;
* each of the four variables is seen;
* the quiver with one vertex and no loop encodes the reduced invariants of the unknot.
-/

noncomputable section

namespace KnotsQuivers.RefinedSeriesSanity

open Homfly

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {F : Type*} [Field F] (a Q tr tc : F)

theorem coeff_refinedSeries (C : Matrix σ σ ℤ) (α l τ : σ → ℤ) (r : ℕ) :
    PowerSeries.coeff r (refinedSeries C a Q tr tc α l τ) =
      ∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag r,
        tc ^ quadraticForm C d * (∏ i, (a ^ α i * Q ^ l i * tr ^ τ i) ^ d i) /
          ∏ i, qPochhammerSelf (tc ^ 2) (d i) := by
  rw [refinedSeries, PowerSeries.coeff_mk]
  congr!

/-- The constant term is one. -/
theorem coeff_zero (C : Matrix σ σ ℤ) (α l τ : σ → ℤ) :
    PowerSeries.coeff 0 (refinedSeries C a Q tr tc α l τ) = 1 := by
  rw [coeff_refinedSeries, Finset.finsuppAntidiag_zero]
  simp [quadraticForm, qPochhammerSelf, dotProduct]

theorem antidiag_fin_one (r : ℕ) :
    (Finset.univ : Finset (Fin 1)).finsuppAntidiag r = {Finsupp.single 0 r} := by
  ext d
  simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton]
  refine ⟨fun h => Finsupp.ext fun i => ?_, fun h => ⟨by simp [h], Finset.subset_univ _⟩⟩
  rw [Subsingleton.elim i 0, ← h.1]
  simp

/-- One vertex with `m` loops, in degree one. -/
theorem coeff_one (m : ℤ) (α l τ : Fin 1 → ℤ) :
    PowerSeries.coeff 1 (refinedSeries !![m] a Q tr tc α l τ) =
      tc ^ m * (a ^ α 0 * Q ^ l 0 * tr ^ τ 0) / (1 - tc ^ 2) := by
  rw [coeff_refinedSeries, antidiag_fin_one, Finset.sum_singleton]
  simp [quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec]

/-- One vertex with `m` loops, in degree two: the arrows are counted quadratically, the other
exponents linearly. -/
theorem coeff_two (m : ℤ) (α l τ : Fin 1 → ℤ) :
    PowerSeries.coeff 2 (refinedSeries !![m] a Q tr tc α l τ) =
      tc ^ (4 * m) * (a ^ α 0 * Q ^ l 0 * tr ^ τ 0) ^ 2 / ((1 - tc ^ 2) * (1 - tc ^ 4)) := by
  rw [coeff_refinedSeries, antidiag_fin_one, Finset.sum_singleton]
  simp [quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec, Finset.prod_Icc_succ_top,
    ← pow_mul, mul_comm]
  ring_nf

/-- The dimension vectors of three vertices of total one. -/
theorem antidiag_three_one : (Finset.univ : Finset (Fin 3)).finsuppAntidiag 1 =
    {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} := by
  ext d
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, Fin.sum_univ_three]
  omega

/-- The dimension vectors of three vertices of total two. -/
theorem antidiag_three_two : (Finset.univ : Finset (Fin 3)).finsuppAntidiag 2 =
    {Finsupp.single 0 2, Finsupp.single 1 2, Finsupp.single 2 2,
      Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 0 1 + Finsupp.single 2 1,
      Finsupp.single 1 1 + Finsupp.single 2 1} := by
  ext d
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, Fin.sum_univ_three]
  omega

/-- The quiver of the trefoil. -/
def trefoilQuiver : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; 1, 2, 2; 1, 2, 3]

theorem q_pow_ne_one {m : ℕ} (hm : m ≠ 0) : AQTField.q ^ m ≠ 1 := by
  intro he
  have h1 : (AQField.q : AQField) ^ m = 1 :=
    RatFunc.C_injective (by simpa [AQTField.q, AQTField.ofAQ] using he)
  have h2 : (Polynomial.X ^ m : Polynomial ℚ) = 1 := AQField.aeval_q_injective (by simpa using h1)
  simpa [hm] using congrArg Polynomial.natDegree h2

theorem q_ne_zero : AQTField.q ≠ 0 := by
  simp [AQTField.q, AQTField.ofAQ]

theorem den_ne_zero {m : ℕ} (hm : m ≠ 0) : (1 : AQTField) - AQTField.q ^ m ≠ 0 :=
  sub_ne_zero.2 (q_pow_ne_one hm).symm

/-- The trefoil in colour one: at `(a, q, t/q, q)`, with the `(a, q, t)`-degrees of the three
generators, the coefficient times `1 - q²` is `a² q⁻² + a² q² t² + a⁴ t³`, (P1-31). -/
theorem trefoil_one :
    PowerSeries.coeff 1 (refinedSeries trefoilQuiver AQTField.a AQTField.q
        (AQTField.t / AQTField.q) AQTField.q ![2, 2, 4] ![-2, 2, 0] ![0, 2, 3]) *
        (1 - AQTField.q ^ 2) =
      AQTField.a ^ 2 / AQTField.q ^ 2 + AQTField.a ^ 2 * AQTField.q ^ 2 * AQTField.t ^ 2 +
        AQTField.a ^ 4 * AQTField.t ^ 3 := by
  have hq := q_ne_zero
  have hd := den_ne_zero two_ne_zero
  rw [coeff_refinedSeries, antidiag_three_one,
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_singleton]
  simp [trefoilQuiver, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Fin.prod_univ_three]
  field_simp
  ring

/-- The trefoil in colour two: the coefficient times `(q²; q²)₂` is the value at `r = 2` of
(Pr-31). -/
theorem trefoil_two :
    PowerSeries.coeff 2 (refinedSeries trefoilQuiver AQTField.a AQTField.q
        (AQTField.t / AQTField.q) AQTField.q ![2, 2, 4] ![-2, 2, 0] ![0, 2, 3]) *
        ((1 - AQTField.q ^ 2) * (1 - AQTField.q ^ 4)) =
      AQTField.a ^ 4 / AQTField.q ^ 4 *
        (1 + (1 + AQTField.q ^ 2) * AQTField.q ^ 6 * AQTField.t ^ 2 *
            (1 + AQTField.a ^ 2 / AQTField.q ^ 2 * AQTField.t) +
          AQTField.q ^ 12 * AQTField.t ^ 4 * (1 + AQTField.a ^ 2 / AQTField.q ^ 2 * AQTField.t) *
            (1 + AQTField.a ^ 2 * AQTField.t)) := by
  have hq := q_ne_zero
  have hd := den_ne_zero two_ne_zero
  have hd4 := den_ne_zero four_ne_zero
  rw [coeff_refinedSeries, antidiag_three_two,
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_singleton]
  simp [trefoilQuiver, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Fin.prod_univ_three, Finset.prod_Icc_succ_top, ← pow_mul]
  field_simp
  ring

/-- (PxC) of the trefoil in degree one: at `(a, q, -1, q)` with the linear exponents
`l = (-2, 0, -3)`. -/
theorem trefoil_homfly :
    PowerSeries.coeff 1 (refinedSeries trefoilQuiver AQTField.a AQTField.q (-1) AQTField.q
        ![2, 2, 4] ![-2, 0, -3] ![0, 2, 3]) * (1 - AQTField.q ^ 2) =
      AQTField.a ^ 2 / AQTField.q ^ 2 + AQTField.a ^ 2 * AQTField.q ^ 2 - AQTField.a ^ 4 := by
  have hq := q_ne_zero
  have hd := den_ne_zero two_ne_zero
  rw [coeff_refinedSeries, antidiag_three_one,
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_succ]),
    Finset.sum_singleton]
  simp [trefoilQuiver, quadraticForm, qPochhammerSelf, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Fin.prod_univ_three]
  field_simp
  ring

/-- A stated default: where the denominator vanishes the term is zero. -/
theorem coeff_one_of_tc_one (m : ℤ) (α l τ : Fin 1 → ℤ) :
    PowerSeries.coeff 1 (refinedSeries !![m] a Q tr 1 α l τ) = 0 := by
  simp [coeff_one]

/-- At `(a, q, 1, -q)` it is the specialised series at `a ^ (α i) q ^ (l i)`. -/
theorem eq_specializedSeries (C : Matrix σ σ ℤ) (α l τ : σ → ℤ) :
    refinedSeries C (AQField.a : AQField) AQField.q 1 (-(AQField.q : AQField)) α l τ =
      specializedSeries C
        fun i => ((AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) : AQField) := by
  ext r
  rw [coeff_refinedSeries, specializedSeries, PowerSeries.coeff_mk]
  refine Finset.sum_congr (by congr!) fun d _ => ?_
  simp

/-- At `(a, q, -t, -q)` each coefficient is a Laurent polynomial in `t`, and at `t = -1` that
polynomial takes the value of the coefficient of the series specialised at
`a ^ (α i) q ^ (l i)`. -/
theorem at_minus_one (C : Matrix σ σ ℤ) (α l τ : σ → ℤ) (r : ℕ)
    (t₀ : AQTFieldˣ) (ht : (t₀ : AQTField) = AQTField.t) :
    ∃ L : LaurentPolynomial AQField,
      L.eval₂ AQTField.ofAQ t₀ = PowerSeries.coeff r
          (refinedSeries C AQTField.a AQTField.q (-AQTField.t) (-AQTField.q) α l τ) ∧
        L.eval₂ (RingHom.id AQField) (-1) = PowerSeries.coeff r (specializedSeries C
          fun i => ((AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) : AQField)) := by
  let c : (σ →₀ ℕ) → AQField := fun d =>
    (-(AQField.q : AQField)) ^ quadraticForm C d *
      (∏ i, ((AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) : AQField) ^ d i) /
      ∏ i, qPochhammerSelf ((AQField.q : AQField) ^ 2) (d i)
  let e : (σ →₀ ℕ) → ℤ := fun d => ∑ i, τ i * d i
  refine ⟨∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag r,
    LaurentPolynomial.C (c d * (-1) ^ e d) * LaurentPolynomial.T (e d), ?_, ?_⟩
  · rw [map_sum, coeff_refinedSeries]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    have hprod : (-1 : AQTField) ^ e d * AQTField.t ^ e d =
        ∏ i, ((-AQTField.t) ^ τ i) ^ d i := by
      rw [← mul_zpow, neg_one_mul]
      have hne : -AQTField.t ≠ 0 := neg_ne_zero.2 RatFunc.X_ne_zero
      lift -AQTField.t to AQTFieldˣ using hne.isUnit with u
      simp only [← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val, ← Units.coe_prod]
      congr 1
      simp only [← zpow_natCast (u ^ τ _), ← zpow_mul, e]
      induction (Finset.univ : Finset σ) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
    simp only [Units.val_zpow_eq_zpow_val, ht, map_mul, map_zpow₀, map_neg, map_one, mul_assoc,
      hprod]
    simp [c, AQTField.a, AQTField.q, map_div₀, map_zpow₀, map_prod, qPochhammerSelf,
      mul_pow, Finset.prod_mul_distrib]
    ring
  · rw [map_sum, specializedSeries, PowerSeries.coeff_mk]
    refine Finset.sum_congr (by congr!) fun d _ => ?_
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
      Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, mul_assoc, ← zpow_add₀ (by simp),
      ← two_mul, zpow_mul]
    simp [c]

/-- Each variable is seen: one vertex without loops in degree one, and `t_c` by a loop. -/
theorem sees_variables :
    refinedSeries !![(0 : ℤ)] AQTField.a AQTField.q AQTField.t AQTField.q 1 0 0 ≠
        refinedSeries !![(0 : ℤ)] 1 AQTField.q AQTField.t AQTField.q 1 0 0 ∧
      refinedSeries !![(0 : ℤ)] AQTField.a AQTField.t AQTField.q AQTField.q 0 1 0 ≠
        refinedSeries !![(0 : ℤ)] AQTField.a 1 AQTField.q AQTField.q 0 1 0 ∧
      refinedSeries !![(0 : ℤ)] AQTField.a AQTField.q AQTField.t AQTField.q 0 0 1 ≠
        refinedSeries !![(0 : ℤ)] AQTField.a AQTField.q 1 AQTField.q 0 0 1 ∧
      refinedSeries !![(1 : ℤ)] AQTField.a AQTField.q AQTField.t AQTField.q 0 0 0 ≠
        refinedSeries !![(1 : ℤ)] AQTField.a AQTField.q AQTField.t (-AQTField.q) 0 0 0 := by
  have hd := den_ne_zero two_ne_zero
  have ha : AQTField.a ≠ 1 := by
    intro he
    have h1 : (AQField.a : AQField) = 1 :=
      RatFunc.C_injective (by simpa [AQTField.a, AQTField.ofAQ] using he)
    have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 1 :=
      IsFractionRing.injective _ AQField (by simpa [AQField.a, AQField.var] using h1)
    simpa using congrArg MvPolynomial.totalDegree h2
  have ht : AQTField.t ≠ 1 := fun he => by simpa [AQTField.t] using congrArg RatFunc.intDegree he
  refine ⟨fun h => ha ?_, fun h => ht ?_, fun h => ht ?_, fun h => q_ne_zero ?_⟩ <;>
    have h' := congrArg (fun f => PowerSeries.coeff 1 f * (1 - AQTField.q ^ 2)) h <;>
    simp [coeff_one, hd] at h'
  · exact h'
  · exact h'
  · exact h'
  · linear_combination (1 / 2 : AQTField) * h'

/-- One vertex without loops gives `∑ x ^ r / (q²; q²)_r`, the series of the unknot, whose
reduced invariants are all `1`. -/
theorem unknot : refinedSeries !![(0 : ℤ)] a Q tr tc 0 0 0 =
    PowerSeries.mk fun r => 1 / qPochhammerSelf (tc ^ 2) r := by
  ext r
  rw [coeff_refinedSeries, antidiag_fin_one, Finset.sum_singleton, PowerSeries.coeff_mk]
  simp [quadraticForm, dotProduct, Matrix.mulVec]

end KnotsQuivers.RefinedSeriesSanity

end
