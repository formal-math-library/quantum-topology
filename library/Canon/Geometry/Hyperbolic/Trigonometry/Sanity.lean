import Canon.Geometry.Hyperbolic.Trigonometry
import Canon.Geometry.Hyperbolic.Trigonometry.Widening.Agreement

noncomputable section

namespace Hyperboloid.PseudoCosineTests

open SpaceForm

/-- The Lorentz product of two vectors of the plane, in coordinates: `X·Y = -X₀Y₀ + X₁Y₁`. -/
theorem associated_plane (a b c d : ℝ) :
    QuadraticMap.associated (metricForm (-1) 1) ![a, b] ![c, d] = -(a * c) + b * d := by
  rw [associated_metricForm_neg_one_apply]
  simp

/-- The Lorentz square of a vector of the plane: `X·X = -X₀² + X₁²`. -/
theorem metricForm_plane (a b : ℝ) : metricForm (-1) 1 ![a, b] = -(a * a) + b * b := by
  rw [metricForm_neg_one_apply]
  simp

/-- The unit time-like vector `(1, 0)` has the positive imaginary length `i`. -/
theorem lorentzNorm_timelike : lorentzNorm (n := 1) ![1, 0] = Complex.I := by
  rw [lorentzNorm, metricForm_plane]
  norm_num

/-- The unit space-like vector `(0, 1)` has the positive real length `1`. -/
theorem lorentzNorm_spacelike : lorentzNorm (n := 1) ![0, 1] = 1 := by
  rw [lorentzNorm, metricForm_plane]
  norm_num

/-- The space-like vector `(0, 2)` has length `2`: lengths are not squared lengths. -/
theorem lorentzNorm_spacelike_two : lorentzNorm (n := 1) ![0, 2] = 2 := by
  rw [lorentzNorm, metricForm_plane]
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [h]

/-- Off the domain: the light-like vector `(1, 1)` has length `0`, and its pseudo-cosine with any
vector takes the default value `0`. -/
theorem pseudoCosine_lightlike (Y : Fin 2 → ℝ) :
    lorentzNorm (n := 1) ![1, 1] = 0 ∧ pseudoCosine (n := 1) ![1, 1] Y = 0 := by
  have h : lorentzNorm (n := 1) ![1, 1] = 0 := by
    rw [lorentzNorm, metricForm_plane]
    norm_num
  exact ⟨h, by rw [pseudoCosine, h, zero_mul, div_zero]⟩

/-- The length of a vector of nonzero length is the root of `X·X` that is a positive real or a
positive imaginary number. -/
theorem lorentzNorm_spec {n : ℕ} (X : Fin (n + 1) → ℝ) (hX : metricForm (-1) n X ≠ 0) :
    lorentzNorm X ^ 2 = ((metricForm (-1) n X : ℝ) : ℂ) ∧
      (((lorentzNorm X).im = 0 ∧ 0 < (lorentzNorm X).re) ∨
        ((lorentzNorm X).re = 0 ∧ 0 < (lorentzNorm X).im)) := by
  have h := (eq_lorentzNorm_iff X hX (lorentzNorm X)).1 rfl
  rwa [QuadraticMap.associated_eq_self_apply] at h

/-- The source's identity `c(X, X) = 1` for a vector of nonzero length. -/
theorem pseudoCosine_self_eq_one {n : ℕ} (X : Fin (n + 1) → ℝ) (hX : metricForm (-1) n X ≠ 0) :
    pseudoCosine X X = 1 :=
  pseudoCosine_self X hX

/-- The pseudo-cosine is symmetric. -/
theorem pseudoCosine_comm {n : ℕ} (X Y : Fin (n + 1) → ℝ) :
    pseudoCosine X Y = pseudoCosine Y X := by
  rw [pseudoCosine, pseudoCosine, associated_metricForm_neg_one_comm, mul_comm]

/-- Scaling a vector by a positive constant scales its length by that constant. -/
theorem lorentzNorm_smul {n : ℕ} {a : ℝ} (ha : 0 < a) (X : Fin (n + 1) → ℝ) :
    lorentzNorm (a • X) = (a : ℂ) * lorentzNorm X := by
  have hQ : metricForm (-1) n (a • X) = a * a * metricForm (-1) n X := QuadraticMap.map_smul _ a X
  have hsq : ∀ q : ℝ, √(a * a * q) = a * √q := fun q => by
    rw [Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha.le]
  rw [lorentzNorm, lorentzNorm, hQ]
  by_cases h : 0 ≤ metricForm (-1) n X
  · rw [if_pos (mul_nonneg (mul_self_nonneg a) h), if_pos h, hsq, Complex.ofReal_mul]
  · have h' : ¬ 0 ≤ a * a * metricForm (-1) n X := by
      rw [not_le] at h ⊢
      exact mul_neg_of_pos_of_neg (mul_pos ha ha) h
    rw [if_neg h', if_neg h, ← mul_neg, hsq, Complex.ofReal_mul]
    ring

/-- The source's identity `c(λX, μY) = c(X, Y)` for positive constants `λ`, `μ`. -/
theorem pseudoCosine_smul_smul {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X Y : Fin (n + 1) → ℝ) : pseudoCosine (a • X) (b • Y) = pseudoCosine X Y := by
  rw [pseudoCosine, pseudoCosine, lorentzNorm_smul ha, lorentzNorm_smul hb]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  by_cases h : lorentzNorm X * lorentzNorm Y = 0
  · rw [show (a : ℂ) * lorentzNorm X * ((b : ℂ) * lorentzNorm Y) =
      (a : ℂ) * (b : ℂ) * (lorentzNorm X * lorentzNorm Y) by ring, h, mul_zero, div_zero, div_zero]
  · field_simp

/-- The length does not change under `X ↦ -X`. -/
theorem lorentzNorm_neg {n : ℕ} (X : Fin (n + 1) → ℝ) : lorentzNorm (-X) = lorentzNorm X := by
  rw [lorentzNorm, lorentzNorm, QuadraticMap.map_neg]

/-- The source's identity `c(-X, Y) = -c(X, Y)`. -/
theorem pseudoCosine_neg_left {n : ℕ} (X Y : Fin (n + 1) → ℝ) :
    pseudoCosine (-X) Y = -pseudoCosine X Y := by
  rw [pseudoCosine, pseudoCosine, lorentzNorm_neg, map_neg, LinearMap.neg_apply,
    Complex.ofReal_neg, neg_div]

/-- Two points of the hyperbolic line: for `X = (cosh s, sinh s)` and `Y = (cosh t, sinh t)`,
which are at hyperbolic distance `|s - t|`, the pseudo-cosine is `cosh (s - t)`. -/
theorem pseudoCosine_points (s t : ℝ) :
    pseudoCosine (n := 1) ![Real.cosh s, Real.sinh s] ![Real.cosh t, Real.sinh t] =
      ((Real.cosh (s - t) : ℝ) : ℂ) := by
  have hN : ∀ u : ℝ, lorentzNorm (n := 1) ![Real.cosh u, Real.sinh u] = Complex.I := fun u => by
    have hu : -(Real.cosh u * Real.cosh u) + Real.sinh u * Real.sinh u = -1 := by
      nlinarith [Real.cosh_sq u]
    rw [lorentzNorm, metricForm_plane, hu]
    norm_num
  rw [pseudoCosine, hN, hN, associated_plane, Complex.I_mul_I, Real.cosh_sub]
  push_cast
  ring

/-- A point and a hyperplane: for the point `X = (cosh t, sinh t)` of the hyperbolic line and the
unit space-like vector `Y = (0, 1)`, whose hyperplane `Y^⊥` is the point `(1, 0)` at signed
distance `t` from `X`, the pseudo-cosine is `sinh t / i`. -/
theorem pseudoCosine_point_hyperplane (t : ℝ) :
    pseudoCosine (n := 1) ![Real.cosh t, Real.sinh t] ![0, 1] =
      ((Real.sinh t : ℝ) : ℂ) / Complex.I := by
  have hN : lorentzNorm (n := 1) ![Real.cosh t, Real.sinh t] = Complex.I := by
    have hu : -(Real.cosh t * Real.cosh t) + Real.sinh t * Real.sinh t = -1 := by
      nlinarith [Real.cosh_sq t]
    rw [lorentzNorm, metricForm_plane, hu]
    norm_num
  rw [pseudoCosine, hN, lorentzNorm_spacelike, associated_plane]
  norm_num

/-- Two hyperplanes with a common perpendicular: for the unit space-like vectors
`X = (sinh s, cosh s)` and `Y = (sinh t, cosh t)` the pseudo-cosine is `cosh (s - t)`. -/
theorem pseudoCosine_hyperplanes (s t : ℝ) :
    pseudoCosine (n := 1) ![Real.sinh s, Real.cosh s] ![Real.sinh t, Real.cosh t] =
      ((Real.cosh (s - t) : ℝ) : ℂ) := by
  have hN : ∀ u : ℝ, lorentzNorm (n := 1) ![Real.sinh u, Real.cosh u] = 1 := fun u => by
    have hu : -(Real.sinh u * Real.sinh u) + Real.cosh u * Real.cosh u = 1 := by
      nlinarith [Real.cosh_sq u]
    rw [lorentzNorm, metricForm_plane, hu]
    norm_num
  rw [pseudoCosine, hN, hN, associated_plane, Real.cosh_sub]
  push_cast
  ring

/-- In every dimension, for a point `X` of hyperbolic space and a vector `Y` of real length, the
pseudo-cosine is `sinh d / i`, with `d` the oriented distance from `X` to the hyperplane `Y^⊥`. -/
theorem pseudoCosine_point_hyperplane_general {n : ℕ} (X : quadricSheet (-1) n)
    (Y : {Y : Fin (n + 1) → ℝ // 0 < metricForm (-1) n Y}) :
    pseudoCosine (X : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → ℝ) =
      Complex.sinh ((orientedDist X Y : ℝ) : ℂ) / Complex.I :=
  pseudoCosine_point_hyperplane_eq_sinh_div_I X Y

/-- In every dimension, for two points of hyperbolic space the pseudo-cosine is the real number
`-(X·Y)`, which is positive. -/
theorem pseudoCosine_of_mem_quadricSheet {n : ℕ} {X Y : Fin (n + 1) → ℝ}
    (hX : X ∈ quadricSheet (-1) n) (hY : Y ∈ quadricSheet (-1) n) :
    pseudoCosine X Y = ((-QuadraticMap.associated (metricForm (-1) n) X Y : ℝ) : ℂ) ∧
      0 < -QuadraticMap.associated (metricForm (-1) n) X Y := by
  have hN : ∀ Z ∈ quadricSheet (-1) n, lorentzNorm Z = Complex.I := fun Z hZ => by
    have hQ := ((mem_quadricSheet_neg_one_iff Z).1 hZ).1
    rw [lorentzNorm, hQ]
    norm_num
  refine ⟨?_, neg_pos.2 (associated_neg_of_mem_quadricSheet hX hY)⟩
  rw [pseudoCosine, hN X hX, hN Y hY, Complex.I_mul_I]
  push_cast
  ring

/-- A time-like and a space-like vector: for `X = (5, 4)`, of length `3i`, and `Y = (0, 1)`, of
length `1`, with `X·Y = 4`, the pseudo-cosine is `4 / (3i) = -(4/3) i`. With the negative
imaginary root as the length of time-like vectors it would be `(4/3) i`. -/
theorem pseudoCosine_timelike_spacelike :
    pseudoCosine (n := 1) ![5, 4] ![0, 1] = -(4 / 3) * Complex.I := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hN : lorentzNorm (n := 1) ![5, 4] = Complex.I * 3 := by
    rw [lorentzNorm, metricForm_plane]
    norm_num [h9]
  rw [pseudoCosine, hN, lorentzNorm_spacelike, associated_plane]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  norm_num

end Hyperboloid.PseudoCosineTests

end
