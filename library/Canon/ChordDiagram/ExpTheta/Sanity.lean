/-
Tests for the exponential of the chord diagram with one chord.
-/
import Canon.ChordDiagram.ExpTheta
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.FramedPrimitive
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for `exp(αΘ)`

* The diagram `Θ`: it has one chord and is the only chord diagram on a circle with one chord; its
  powers in the algebra of chord diagrams are classes of diagrams, the square being the class of
  two chords side by side, and are not zero.
* The terms: the term of degree `n` of `exp(αΘ)` is `αⁿ Θⁿ / n!`; the first three terms; over the
  rational numbers no term vanishes when `α ≠ 0`, so that `exp(αΘ)` is not a finite combination
  of diagrams.
* Rules: `exp(0 Θ) = 1`; `exp((α + β)Θ) = exp(αΘ) exp(βΘ)`; `exp(αΘ)` is invertible, with inverse
  `exp(-αΘ)`; its logarithm is `αΘ`; different scalars give different elements.
* The coproduct: `exp(αΘ)` is group-like.
* The same series in `ChordDiagram.Space.Completed`, the completed space of framed chord
  diagrams kept as sequences of terms.
-/

namespace ChordDiagram

namespace ExpThetaSanity

open PowerSeries

/-! ### The diagram with one chord -/

section Theta

/-- The diagram `Θ` has one chord. -/
theorem order_theta : theta.order = 1 := by
  decide

/-- Every chord diagram on a circle with exactly one chord is `Θ`. -/
theorem eq_theta_of_order_eq_one (D : OnCircles 1) (h : D.order = 1) : D = theta := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} by decide] at h
  exact Finset.mem_singleton.mp h

variable (R : Type*) [CommRing R]

/-- The class of `Θ` has degree `1`. -/
theorem of_theta_mem_degree : Space.of R theta ∈ Space.degree R 1 1 :=
  Space.of_mem_degree R theta

/-- The square of `Θ` is the class of the diagram of two chords side by side. -/
theorem of_theta_mul_of_theta :
    Space.of R theta * Space.of R theta =
      Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [Space.mul_eq_connectedSum]
  unfold theta
  rw [Space.connectedSum_of_mk_eq_of]
  congr 1
  decide

/-- Every power of `Θ` is the class of a chord diagram. -/
theorem exists_of_theta_pow (n : ℕ) : ∃ D : OnCircles 1, Space.of R theta ^ n = Space.of R D := by
  induction n with
  | zero => exact ⟨_, by rw [pow_zero, Space.one_eq_of]⟩
  | succ n ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨w, hw, rfl⟩ := OnCircles.exists_mk D
    have hΘ : IsCode (![[0, 0]] : Fin 1 → List ℕ) := by decide
    refine ⟨OnCircles.mk (sumWords 0 w ![[0, 0]]) (hw.sumWords 0 hΘ), ?_⟩
    rw [pow_succ, hD, Space.mul_eq_connectedSum]
    exact Space.connectedSum_of_mk_eq_of 0 hw hΘ

/-- Over a nontrivial ring no power of `Θ` is zero. -/
theorem of_theta_pow_ne_zero [Nontrivial R] (n : ℕ) : Space.of R theta ^ n ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_of_theta_pow R n
  rw [hD]
  exact Space.of_ne_zero R D

end Theta

/-! ### The terms of the series -/

section Terms

/-- The element `αΘ` has the term `α Θ` in degree `1` and no other term. -/
theorem coeff_thetaSeries (R : Type*) [CommRing R] (α : R) (d : ℕ) :
    coeff d (thetaSeries R α : PowerSeries (Space R 1)) =
      if d = 1 then α • Space.of R theta else 0 :=
  coeff_monomial d 1 _

/-- The element `αΘ` has no term of degree `0`. -/
theorem component_zero_thetaSeries (R : Type*) [CommRing R] (α : R) :
    GradedCompletion.component (Space.degree R 1) 0 (thetaSeries R α) = 0 := by
  rw [GradedCompletion.component_apply, coeff_thetaSeries, if_neg zero_ne_one]

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The term of degree `n` of `exp(αΘ)` is `αⁿ Θⁿ / n!`. -/
theorem coeff_expTheta (α : R) (n : ℕ) :
    coeff n (expTheta R α : PowerSeries (Space R 1)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • α ^ n • Space.of R theta ^ n := by
  have h := GradedCompletion.component_exp_ofHomogeneous_one
    (𝒜 := Space.degree R 1) ⟨α • Space.of R theta,
      Submodule.smul_mem _ α (Space.of_mem_degree R theta)⟩ n
  rw [smul_pow] at h
  exact h

/-- The term of degree `0` of `exp(αΘ)` is the diagram without chords. -/
theorem coeff_zero_expTheta (α : R) : coeff 0 (expTheta R α : PowerSeries (Space R 1)) = 1 := by
  rw [coeff_expTheta, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
    one_smul, one_smul]

/-- The term of degree `1` of `exp(αΘ)` is `α Θ`. -/
theorem coeff_one_expTheta (α : R) :
    coeff 1 (expTheta R α : PowerSeries (Space R 1)) = α • Space.of R theta := by
  rw [coeff_expTheta, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    one_smul]

/-- The term of degree `2` of `exp(αΘ)` is `α² / 2` times the diagram of two chords side by
side. -/
theorem coeff_two_expTheta (α : R) :
    coeff 2 (expTheta R α : PowerSeries (Space R 1)) =
      algebraMap ℚ R 2⁻¹ • α ^ 2 • Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  rw [coeff_expTheta, pow_two (Space.of R theta), of_theta_mul_of_theta, Nat.factorial_two,
    Nat.cast_two]

/-- Over the rational numbers the term of degree `1` of `exp(Θ)` is `Θ`. -/
theorem coeff_one_expTheta_one :
    coeff 1 (expTheta ℚ 1 : PowerSeries (Space ℚ 1)) = Space.of ℚ theta := by
  rw [coeff_one_expTheta, one_smul]

/-- Over the rational numbers the term of degree `2` of `exp(Θ)` is half the square of `Θ`. -/
theorem coeff_two_expTheta_one :
    coeff 2 (expTheta ℚ 1 : PowerSeries (Space ℚ 1)) =
      (2⁻¹ : ℚ) • (Space.of ℚ theta * Space.of ℚ theta) := by
  rw [coeff_expTheta, one_pow, one_smul, pow_two, Nat.factorial_two, Nat.cast_two]
  rfl

/-- Over the rational numbers no term of `exp(αΘ)` is zero when `α ≠ 0`: the series is not a
finite combination of diagrams. -/
theorem coeff_expTheta_ne_zero {α : ℚ} (hα : α ≠ 0) (n : ℕ) :
    coeff n (expTheta ℚ α : PowerSeries (Space ℚ 1)) ≠ 0 := by
  rw [coeff_expTheta, smul_smul]
  refine smul_ne_zero (mul_ne_zero ?_ (pow_ne_zero n hα)) (of_theta_pow_ne_zero ℚ n)
  rw [Algebra.algebraMap_self, RingHom.id_apply]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

end Terms

/-! ### Rules -/

section Rules

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- For `α = 0` the series is the unit: `exp(0 Θ) = 1`. -/
theorem expTheta_zero : expTheta R 0 = 1 := by
  have h : thetaSeries R 0 = 0 := by
    refine Subtype.ext (PowerSeries.ext fun d => ?_)
    rw [coeff_thetaSeries, zero_smul, ite_self]
    rfl
  unfold expTheta
  rw [h, GradedCompletion.exp_zero]

/-- Over the rational numbers `exp(0 Θ) = 1`. -/
theorem expTheta_zero_rat : expTheta ℚ 0 = 1 :=
  expTheta_zero ℚ

omit [Algebra ℚ R] in
/-- The element `(α + β)Θ` is the sum of `αΘ` and `βΘ`. -/
theorem thetaSeries_add (α β : R) : thetaSeries R (α + β) = thetaSeries R α + thetaSeries R β := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  show coeff d (thetaSeries R (α + β) : PowerSeries (Space R 1)) =
    coeff d ((thetaSeries R α : PowerSeries (Space R 1)) +
      (thetaSeries R β : PowerSeries (Space R 1)))
  rw [map_add, coeff_thetaSeries, coeff_thetaSeries, coeff_thetaSeries]
  split_ifs
  · rw [add_smul]
  · rw [add_zero]

/-- The addition formula: `exp((α + β)Θ) = exp(αΘ) exp(βΘ)`. -/
theorem expTheta_add (α β : R) : expTheta R (α + β) = expTheta R α * expTheta R β := by
  unfold expTheta
  rw [thetaSeries_add,
    GradedCompletion.exp_add (component_zero_thetaSeries R α) (component_zero_thetaSeries R β)
      (Commute.all _ _)]

/-- The series `exp(αΘ)` is invertible: its inverse is `exp(-αΘ)`. -/
theorem expTheta_mul_expTheta_neg (α : R) : expTheta R α * expTheta R (-α) = 1 := by
  rw [← expTheta_add, add_neg_cancel, expTheta_zero]

/-- The logarithm of `exp(αΘ)` is `αΘ`. -/
theorem log_expTheta (α : R) : GradedCompletion.log (expTheta R α) = thetaSeries R α :=
  GradedCompletion.log_exp (component_zero_thetaSeries R α)

/-- Over the rational numbers different scalars give different series. -/
theorem expTheta_injective : Function.Injective (expTheta ℚ) := by
  intro α β h
  have h1 := congrArg (fun x : GradedCompletion (Space.degree ℚ 1) =>
    coeff 1 (x : PowerSeries (Space ℚ 1))) h
  simp only [coeff_one_expTheta] at h1
  by_contra hne
  have h2 : (α - β) • Space.of ℚ theta = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact hne (sub_eq_zero.mp h3)
  · exact Space.of_ne_zero ℚ theta h3

end Rules

/-! ### The coproduct -/

section Comul

open scoped TensorProduct

/-- The coproduct of a power of `Θ` is given by the binomial coefficients: `Θ` is primitive. -/
theorem comul_of_theta_pow (R : Type*) [CommRing R] (n : ℕ) :
    comul R 1 (Space.of R theta ^ n) = ∑ p ∈ Finset.antidiagonal n,
      n.choose p.1 • ((Space.of R theta ^ p.1) ⊗ₜ[R] (Space.of R theta ^ p.2)) := by
  have h : comul R 1 (Space.of R theta ^ n) =
      (Space.of R theta ⊗ₜ[R] (1 : Space R 1) + (1 : Space R 1) ⊗ₜ[R] Space.of R theta) ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, comul_one, Algebra.TensorProduct.one_def]
    | succ n ih =>
      rw [pow_succ, pow_succ, comul_mul, ih]
      congr 1
      exact comul_of_one_chord R
  rw [h, Commute.add_pow' (by simp [Commute, SemiconjBy])]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Algebra.TensorProduct.tmul_pow]

/-- **The series `exp(αΘ)` is group-like**: the coproduct of its term of degree `n` is the sum of
the tensors of its terms of degrees `i` and `j` with `i + j = n`. -/
theorem comul_coeff_expTheta (R : Type*) [CommRing R] [Algebra ℚ R] (α : R) (n : ℕ) :
    comul R 1 (coeff n (expTheta R α : PowerSeries (Space R 1))) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 (expTheta R α : PowerSeries (Space R 1)) ⊗ₜ[R]
        coeff p.2 (expTheta R α : PowerSeries (Space R 1)) := by
  rw [coeff_expTheta, map_smul, map_smul, comul_of_theta_pow, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl := Finset.mem_antidiagonal.1 hp
  rw [coeff_expTheta, coeff_expTheta, smul_smul, smul_smul, smul_smul, TensorProduct.smul_tmul_smul]
  have h : ((p.1 + p.2).factorial : ℚ)⁻¹ * (p.1 + p.2).choose p.1 =
      (p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ := by
    have h₀ : ((p.1 + p.2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Nat.cast_add_choose, inv_mul_eq_div, div_right_comm, div_self h₀, one_div, mul_inv]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_right_comm, ← map_natCast (algebraMap ℚ R),
    ← map_mul, h, map_mul, pow_add, mul_mul_mul_comm]

end Comul

/-! ### The completed space of framed chord diagrams -/

section Completed

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The series `exp(αΘ)` in the completed space `ChordDiagram.Space.Completed` of framed chord
diagrams on one circle: the sequence of terms of `exp(αΘ)` is a series there, with the term
`αⁿ Θⁿ / n!` in degree `n`. -/
theorem exists_completed_term_eq (α : R) :
    ∃ x : Space.Completed R 1,
      (∀ n, Space.Completed.term x n = coeff n (expTheta R α : PowerSeries (Space R 1))) ∧
        ∀ n, Space.Completed.term x n =
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • α ^ n • Space.of R theta ^ n :=
  ⟨fun n => ⟨coeff n (expTheta R α : PowerSeries (Space R 1)), (expTheta R α).2 n⟩,
    fun _ => rfl, fun n => coeff_expTheta R α n⟩

end Completed

end ExpThetaSanity

end ChordDiagram
