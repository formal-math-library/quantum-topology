import Canon.Lemmas.Bordism.Higher.FibrewiseSquash.Line
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bending the line into an interval

For a centre `c`, a radius `h` and a rate `q` the map `x ↦ c + h q x / √(1 + (q x)²)` is an
embedding of the line onto the interval of radius `h` about `c`.  It is joined to the identity by
the maps `x ↦ τ c + (1 - τ + τ h q) x / √(1 + (τ q x)²)`, which have an explicit inverse on the
interval as soon as `q |c| < 1`.

## Main definitions

* `HigherBord.bend τ c h q`, `HigherBord.bendRate τ h q`: the maps and their derivatives.
* `HigherBord.unbend τ c h q`: the inverse.

## Main results

* `HigherBord.unbend_bend`, `HigherBord.bend_unbend`: they are inverse to each other.
* `HigherBord.bend_add_le`, `HigherBord.le_bend_sub`: they move points apart by no more than before.
-/

open scoped ContDiff

namespace HigherBord

noncomputable section

/-- The inverse of the squashing is a right inverse where it is defined. -/
theorem squashLine_unsquashLine {t w : ℝ} (h : (t * w) ^ 2 < 1) :
    squashLine t (unsquashLine t w) = w := by
  have ha : 0 < 1 - (t * w) ^ 2 := sub_pos.2 h
  have hs : 0 < √(1 - (t * w) ^ 2) := Real.sqrt_pos.2 ha
  have h1 : 1 + (t * unsquashLine t w) ^ 2 = (1 - (t * w) ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [unsquashLine, mul_div_assoc', div_pow, Real.sq_sqrt ha.le, add_mul,
      div_mul_cancel₀ _ ha.ne', one_mul, sub_add_cancel]
  rw [squashLine, h1, Real.sqrt_inv, div_inv_eq_mul, unsquashLine, div_mul_cancel₀ w hs.ne']

/-- The squashing is strictly increasing. -/
theorem strictMono_squashLine (t : ℝ) : StrictMono (squashLine t) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_squashLine t u).deriv]
    exact squashWeight_pos t u

/-- The derivative of the squashing is at most one. -/
theorem squashWeight_le_one (t u : ℝ) : squashWeight t u ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))))

variable (τ c h q : ℝ)

/-- The factor of the bent line: from `1` at `τ = 0` to `h q` at `τ = 1`. -/
def bendScale : ℝ := 1 - τ + τ * (h * q)

/-- The line bent towards the interval of radius `h` about `c`, at the rate `q`: the identity for
`τ = 0` and an embedding onto the interval for `τ = 1`. -/
def bend (x : ℝ) : ℝ := τ * c + bendScale τ h q * squashLine (τ * q) x

/-- The derivative of the bent line. -/
def bendRate (x : ℝ) : ℝ := bendScale τ h q * squashWeight (τ * q) x

/-- The inverse of the bent line. -/
def unbend (y : ℝ) : ℝ := unsquashLine (τ * q) ((y - τ * c) / bendScale τ h q)

variable {τ c h q}

/-- The factor of the bent line is positive. -/
theorem bendScale_pos (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) :
    0 < bendScale τ h q := by
  obtain ⟨h0, h1⟩ := hτ
  have : 0 < h * q := mul_pos hh hq
  rw [bendScale]
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · nlinarith [mul_pos h0 this]

/-- For a small rate the factor of the bent line is at most one. -/
theorem bendScale_le_one (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hhq : h * q ≤ 1) : bendScale τ h q ≤ 1 := by
  rw [bendScale]
  nlinarith [hτ.1]

/-- At time zero the line is not bent. -/
@[simp]
theorem bend_zero (x : ℝ) : bend 0 c h q x = x := by simp [bend, bendScale]

/-- At time zero the derivative is one. -/
@[simp]
theorem bendRate_zero (x : ℝ) : bendRate 0 h q x = 1 := by simp [bendRate, bendScale]

/-- At time zero the inverse is the identity. -/
@[simp]
theorem unbend_zero (y : ℝ) : unbend 0 c h q y = y := by simp [unbend, bendScale, unsquashLine]

/-- The bent line has the stated derivative. -/
theorem hasDerivAt_bend (x : ℝ) : HasDerivAt (bend τ c h q) (bendRate τ h q x) x :=
  ((hasDerivAt_squashLine (τ * q) x).const_mul _).const_add _

/-- The derivative of the bent line is positive. -/
theorem bendRate_pos (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) (x : ℝ) :
    0 < bendRate τ h q x :=
  mul_pos (bendScale_pos hτ hh hq) (squashWeight_pos _ _)

/-- The bent line is increasing. -/
theorem strictMono_bend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) :
    StrictMono (bend τ c h q) := fun _ _ hxy =>
  add_lt_add_right (mul_lt_mul_of_pos_left (strictMono_squashLine _ hxy)
    (bendScale_pos hτ hh hq)) _

/-- The inverse undoes the bending. -/
theorem unbend_bend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) (x : ℝ) :
    unbend τ c h q (bend τ c h q x) = x := by
  rw [unbend, bend, add_sub_cancel_left, mul_div_cancel_left₀ _ (bendScale_pos hτ hh hq).ne',
    unsquashLine_squashLine]

/-- The interval on which the inverse is defined. -/
theorem sq_lt_one_of_mem (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q)
    (hc : q * |c| < 1) {y : ℝ} (hy : |y - c| ≤ h) (hy1 : τ = 1 → |y - c| < h) :
    (τ * q * ((y - τ * c) / bendScale τ h q)) ^ 2 < 1 := by
  have hs := bendScale_pos hτ hh hq
  obtain ⟨h0, h1⟩ := hτ
  rw [sq_lt_one_iff_abs_lt_one, mul_div_assoc', abs_div, abs_of_pos hs, div_lt_one hs, abs_mul,
    abs_of_nonneg (mul_nonneg h0 hq.le), bendScale]
  have h2 : |y - τ * c| ≤ |y - c| + (1 - τ) * |c| := by
    have : y - τ * c = (y - c) + (1 - τ) * c := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  have h3 : τ * q * |y - τ * c| ≤ τ * q * |y - c| + (1 - τ) * (τ * (q * |c|)) :=
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 hq.le)).trans_eq (by ring)
  rcases h1.eq_or_lt with rfl | h1
  · have h4 := mul_lt_mul_of_pos_left (hy1 rfl) hq
    simp only [sub_self, zero_mul, add_zero, one_mul, zero_add] at h3 ⊢
    linarith
  · have h4 : τ * q * |y - c| ≤ τ * q * h := mul_le_mul_of_nonneg_left hy (mul_nonneg h0 hq.le)
    have h5 : τ * (q * |c|) < 1 := by
      refine lt_of_le_of_lt ?_ hc
      exact mul_le_of_le_one_left (mul_nonneg hq.le (abs_nonneg c)) h1.le
    nlinarith [mul_lt_mul_of_pos_left h5 (sub_pos.2 h1)]

/-- On the interval the inverse is a right inverse of the bending. -/
theorem bend_unbend (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q)
    (hc : q * |c| < 1) {y : ℝ} (hy : |y - c| ≤ h) (hy1 : τ = 1 → |y - c| < h) :
    bend τ c h q (unbend τ c h q y) = y := by
  rw [bend, unbend, squashLine_unsquashLine (sq_lt_one_of_mem hτ hh hq hc hy hy1),
    mul_div_cancel₀ _ (bendScale_pos hτ hh hq).ne', add_sub_cancel]

/-- At time one the line is bent into the interval. -/
theorem abs_bend_one_sub_lt (hh : 0 < h) (hq : 0 < q) (x : ℝ) : |bend 1 c h q x - c| < h := by
  have h1 := sq_mul_squashLine_lt_one q x
  rw [sq_lt_one_iff_abs_lt_one, abs_mul, abs_of_pos hq] at h1
  have : bend 1 c h q x - c = h * (q * squashLine q x) := by
    simp [bend, bendScale]
    ring
  rw [this, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos hq]
  exact mul_lt_of_lt_one_right hh h1

/-- The squashing does not increase distances. -/
theorem squashLine_add_le (t x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    squashLine t (x + a) ≤ squashLine t x + a := by
  have h1 (u : ℝ) := (hasDerivAt_id u).sub (hasDerivAt_squashLine t u)
  have h : Monotone (id - squashLine t) := monotone_of_deriv_nonneg
    (fun u => (h1 u).differentiableAt) fun u => by
      rw [(h1 u).deriv]
      exact sub_nonneg.2 (squashWeight_le_one t u)
  have := h (le_add_of_nonneg_right ha : x ≤ x + a)
  simp only [Pi.sub_apply, id] at this
  linarith

/-- The bending moves points apart by no more than its factor. -/
theorem bend_add_le (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) (x : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : bend τ c h q (x + a) ≤ bend τ c h q x + bendScale τ h q * a := by
  have := mul_le_mul_of_nonneg_left (squashLine_add_le (τ * q) x ha) (bendScale_pos hτ hh hq).le
  rw [bend, bend]
  linarith

/-- The bending moves points apart by no more than its factor. -/
theorem le_bend_sub (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hq : 0 < q) (x : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : bend τ c h q x - bendScale τ h q * a ≤ bend τ c h q (x - a) := by
  have := bend_add_le (c := c) hτ hh hq (x - a) ha
  rw [sub_add_cancel] at this
  linarith

end

end HigherBord
