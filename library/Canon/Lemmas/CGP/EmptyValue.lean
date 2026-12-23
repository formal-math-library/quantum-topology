/-
The invariant `Z` on the decorated cobordisms without points.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.QPow

/-!
# The invariant `Z` on the decorated cobordisms without points

A decorated cobordism without points has exactly one value under the invariant `Z`: the power
`δ ^ n` of the scalar `δ = λ Δ₊`, where `n` is its weight.  For `r` not divisible by `4` the
scalar `δ` has a closed form and is not zero.

## Main results

* `CGP.lambda_mul_deltaPlus`: the scalar `δ = λ Δ₊` in closed form, for `r` not divisible by
  `4`; `CGP.lambda_mul_deltaPlus_ne_zero`: it is not zero.
* `CGP.DecoratedCobordism.isValue_iff_of_isEmpty`: on a decorated cobordism without points the
  invariant `Z` has exactly one value, `δ ^ n` for the weight `n`.
* `CGP.DecoratedCobordism.IsGluing.isValue_iff_of_isEmpty`: the value of `Z` on a gluing of
  two decorated cobordisms without points.
-/

open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

namespace CGP

/-- The number under the square root in the scalars `λ` and `η` is positive, so the root is not
zero. -/
theorem sqrt_level_ne_zero {r : ℕ} (hr : r ≠ 0) :
    (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) ≠ 0 := by
  have h0 : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
  have h : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by
    split_ifs
    · exact half_pos h0
    · exact h0
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'

/-- For `r` not divisible by `4`, the scalar `δ = λ Δ₊` is `q^{-3/2} e^{-i(s+1)π/4}`, where `s`
is the remainder of `r` modulo `4`. -/
theorem lambda_mul_deltaPlus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    lambda r * deltaPlus r =
      qPow r (-3 / 2) * Complex.exp (-(Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4)) := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  have h := sqrt_level_ne_zero hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  unfold lambda deltaPlus
  rw [if_neg h4]
  field_simp

/-- For `r` not divisible by `4`, the scalar `δ = λ Δ₊` is not zero. -/
theorem lambda_mul_deltaPlus_ne_zero {r : ℕ} (h4 : ¬ 4 ∣ r) : lambda r * deltaPlus r ≠ 0 := by
  rw [lambda_mul_deltaPlus h4]
  exact mul_ne_zero (QPow.ne_zero r _) (Complex.exp_ne_zero _)

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {E E' E'' : DecoratedSurface r}

/-- The invariant `Z` has a value only at a level `r ≥ 2`. -/
theorem IsValue.two_le {X : DecoratedCobordism E E'} {z : ℂ} (h : X.IsValue z) : 2 ≤ r :=
  h.1

/-- The invariant `Z` has a value only at a level `r` not divisible by `4`. -/
theorem IsValue.not_four_dvd {X : DecoratedCobordism E E'} {z : ℂ} (h : X.IsValue z) :
    ¬ 4 ∣ r :=
  h.2.1

/-- On a decorated cobordism without points the invariant `Z` has exactly one value, for `r ≥ 2`
not divisible by `4`: `δ ^ n`, where `n` is the weight and `δ = λ Δ₊`. -/
theorem isValue_iff_of_isEmpty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (X : DecoratedCobordism E E')
    [IsEmpty X.toBordismB.carrier] (z : ℂ) :
    X.IsValue z ↔ z = (lambda r * deltaPlus r) ^ X.weight := by
  constructor
  · rintro ⟨-, -, n, U, v, hconn, -, -, -, rfl⟩
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨x, -⟩ := (hconn ⟨0, Nat.pos_of_ne_zero hn⟩).nonempty
      exact isEmptyElim x
    rw [bettiNumber_of_isEmpty, map_zero, pow_zero, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, mul_one, mul_one]
  · rintro rfl
    refine ⟨hr, h4, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      Subsingleton.elim _ _, fun i => i.elim0, ?_⟩
    rw [bettiNumber_of_isEmpty, map_zero, pow_zero, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, mul_one, mul_one]

/-- The invariant `Z` of the decorated cobordism without points of weight `n` is `δ ^ n`, for
`r ≥ 2` not divisible by `4`. -/
theorem isValue_ofIsEmpty_iff (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (E E' : DecoratedSurface r)
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (n : ℤ) (z : ℂ) :
    (ofIsEmpty E E' n).IsValue z ↔ z = (lambda r * deltaPlus r) ^ n :=
  isValue_iff_of_isEmpty hr h4 _ z

/-- The invariant `Z` of the empty decorated cobordism of weight `n` is `δ ^ n`, for `r ≥ 2` not
divisible by `4`. -/
theorem isValue_empty_iff (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n : ℤ) (z : ℂ) :
    (empty (r := r) n).IsValue z ↔ z = (lambda r * deltaPlus r) ^ n :=
  isValue_iff_of_isEmpty hr h4 _ z

/-- The value of `Z` on a gluing of two decorated cobordisms without points, of weights `n₁` and
`n₂`, along a surface without points, for `r ≥ 2` not divisible by `4`: `δ ^ (n₁ + n₂)`. -/
theorem IsGluing.isValue_iff_of_isEmpty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {M₁ : DecoratedCobordism E E'}
    {M₂ : DecoratedCobordism E' E''} {X : DecoratedCobordism E E''} (h : M₁.IsGluing M₂ X)
    [IsEmpty M₁.toBordismB.carrier] [IsEmpty M₂.toBordismB.carrier] [IsEmpty E'.surface.carrier]
    (z : ℂ) : X.IsValue z ↔ z = (lambda r * deltaPlus r) ^ (M₁.weight + M₂.weight) := by
  have hX : IsEmpty X.toBordismB.carrier := h.isEmpty
  rw [DecoratedCobordism.isValue_iff_of_isEmpty hr h4 X, h.weight_eq_add]

end DecoratedCobordism

end CGP
