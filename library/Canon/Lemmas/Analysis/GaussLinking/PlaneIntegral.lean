/-
The integral over a plane of the inverse cube of the distance to a point off the plane.
-/
import Canon.Lemmas.Analysis.GaussLinking

/-!
# The solid angle of a plane

For linearly independent vectors `a`, `b`, `c` of `ℝ × ℝ × ℝ` the function
`(σ, τ) ↦ 1 / |c + σ a + τ b|³` is integrable over the plane and

`∫∫ 1 / |c + σ a + τ b|³ dσ dτ = 2π / |det (a, b, c)|`

(`GaussLinking.integral_planeKernel`).  Multiplied by `|det (a, b, c)|` this is the solid angle
under which the plane through `c` spanned by `a` and `b` is seen from the origin, half of the
sphere.  It is the local model for the jump of the Gauss linking integral when two curves
pass through each other.

The proof integrates first in `σ` and then in `τ`, with the one-variable integrals
`∫ (A σ² + 2 B σ + E)^(-3/2) dσ = 2 √A / (A E - B²)` and
`∫ (P τ² + 2 q τ + R)⁻¹ dτ = π / √(P R - q²)`.
-/

open MeasureTheory Set Filter Topology Real

namespace GaussLinking

/-! ### Two integrals over the real line -/

/-- The function `x ↦ 1 / √(1 + x²)³` is integrable on the real line. -/
theorem integrable_inv_sqrt_one_add_sq_cube :
    Integrable (fun x : ℝ => 1 / Real.sqrt (1 + x ^ 2) ^ 3) := by
  refine Integrable.mono' integrable_inv_one_add_sq ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.div continuous_const (by fun_prop) ?_
      intro x
      have : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity))
  · refine Eventually.of_forall fun x => ?_
    have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
    have h2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    have h3 : 1 + x ^ 2 ≤ Real.sqrt (1 + x ^ 2) ^ 3 := by
      calc 1 + x ^ 2 = Real.sqrt (1 + x ^ 2) ^ 2 * 1 := by rw [h2, mul_one]
        _ ≤ Real.sqrt (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.sqrt (1 + x ^ 2) ^ 3 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (by positivity) h3

/-- `∫ 1 / √(1 + x²)³ dx = 2` over the real line. -/
theorem integral_inv_sqrt_one_add_sq_cube :
    ∫ x : ℝ, 1 / Real.sqrt (1 + x ^ 2) ^ 3 = 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (Real.arctan x))
      (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
    intro x
    have h := (Real.hasDerivAt_sin (Real.arctan x)).comp x (Real.hasDerivAt_arctan' x)
    refine h.congr_deriv ?_
    rw [Real.cos_arctan]
    have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    generalize Real.sqrt (1 + x ^ 2) = r at hpos h2
    rw [← h2]
    field_simp
  have hbot : Tendsto (fun x => Real.sin (Real.arctan x)) atBot (𝓝 (-1)) := by
    have := (Real.continuous_sin.tendsto (-(π / 2))).comp
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot)
    simpa [Function.comp_def] using this
  have htop : Tendsto (fun x => Real.sin (Real.arctan x)) atTop (𝓝 1) := by
    have := (Real.continuous_sin.tendsto (π / 2)).comp
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)
    simpa [Function.comp_def] using this
  rw [integral_of_hasDerivAt_of_tendsto hderiv integrable_inv_sqrt_one_add_sq_cube hbot htop]
  norm_num

/-- Affine substitution in an integral over the real line. -/
theorem integral_comp_mul_add (h : ℝ → ℝ) (α β : ℝ) :
    ∫ x : ℝ, h (α * x + β) = |α⁻¹| * ∫ y : ℝ, h y := by
  have h1 := Measure.integral_comp_mul_left (fun y => h (y + β)) α
  rw [h1, integral_add_right_eq_self h β, smul_eq_mul]

/-- Affine substitution preserves integrability on the real line. -/
theorem integrable_comp_mul_add {h : ℝ → ℝ} (hh : Integrable h) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Integrable (fun x : ℝ => h (α * x + β)) :=
  (hh.comp_add_right β).comp_mul_left' hα

/-- Integrability of `σ ↦ 1 / √(A σ² + 2 B σ + E)³` for a positive definite quadratic. -/
theorem integrable_inv_sqrt_quadratic_cube {A B E : ℝ} (hA : 0 < A) (hΔ : 0 < A * E - B ^ 2) :
    Integrable (fun σ : ℝ => 1 / Real.sqrt (A * σ ^ 2 + 2 * B * σ + E) ^ 3) := by
  set Δ := A * E - B ^ 2 with hΔdef
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have key : ∀ σ : ℝ, 1 / Real.sqrt (A * σ ^ 2 + 2 * B * σ + E) ^ 3 =
      (1 / Real.sqrt (Δ / A) ^ 3) *
        (1 / Real.sqrt (1 + (A / Real.sqrt Δ * σ + B / Real.sqrt Δ) ^ 2) ^ 3) := by
    intro σ
    have e : A * σ ^ 2 + 2 * B * σ + E =
        Δ / A * (1 + (A / Real.sqrt Δ * σ + B / Real.sqrt Δ) ^ 2) := by
      have h2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
      field_simp
      rw [h2, hΔdef]; ring
    rw [e, Real.sqrt_mul (div_pos hΔ hA).le, mul_pow]
    field_simp
  simp only [key]
  exact (integrable_comp_mul_add integrable_inv_sqrt_one_add_sq_cube
    (div_pos hA hs).ne' _).const_mul _

/-- `∫ 1 / √(A σ² + 2 B σ + E)³ dσ = 2 √A / (A E - B²)` for a positive definite quadratic. -/
theorem integral_inv_sqrt_quadratic_cube {A B E : ℝ} (hA : 0 < A) (hΔ : 0 < A * E - B ^ 2) :
    ∫ σ : ℝ, 1 / Real.sqrt (A * σ ^ 2 + 2 * B * σ + E) ^ 3 =
      2 * Real.sqrt A / (A * E - B ^ 2) := by
  set Δ := A * E - B ^ 2 with hΔdef
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have key : ∀ σ : ℝ, 1 / Real.sqrt (A * σ ^ 2 + 2 * B * σ + E) ^ 3 =
      (1 / Real.sqrt (Δ / A) ^ 3) *
        (1 / Real.sqrt (1 + (A / Real.sqrt Δ * σ + B / Real.sqrt Δ) ^ 2) ^ 3) := by
    intro σ
    have e : A * σ ^ 2 + 2 * B * σ + E =
        Δ / A * (1 + (A / Real.sqrt Δ * σ + B / Real.sqrt Δ) ^ 2) := by
      have h2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
      field_simp
      rw [h2, hΔdef]; ring
    rw [e, Real.sqrt_mul (div_pos hΔ hA).le, mul_pow]
    field_simp
  simp only [key]
  rw [integral_const_mul,
    integral_comp_mul_add (fun x => 1 / Real.sqrt (1 + x ^ 2) ^ 3) (A / Real.sqrt Δ)
      (B / Real.sqrt Δ), integral_inv_sqrt_one_add_sq_cube, Real.sqrt_div hΔ.le,
    abs_of_pos (inv_pos.mpr (div_pos hA hs))]
  have h2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have h3 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  field_simp
  rw [h2, h3]; ring


/-- Integrability of `τ ↦ 1 / (P τ² + 2 q τ + R)` for a positive definite quadratic. -/
theorem integrable_inv_quadratic {P q R : ℝ} (hP : 0 < P) (hΔ : 0 < P * R - q ^ 2) :
    Integrable (fun τ : ℝ => 1 / (P * τ ^ 2 + 2 * q * τ + R)) := by
  set Δ := P * R - q ^ 2 with hΔdef
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have key : ∀ τ : ℝ, 1 / (P * τ ^ 2 + 2 * q * τ + R) =
      (P / Δ) * (1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2)⁻¹ := by
    intro τ
    have h2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have e : P * τ ^ 2 + 2 * q * τ + R =
        Δ / P * (1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2) := by
      field_simp
      rw [h2, hΔdef]; ring
    rw [e]
    have hpos : 0 < 1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2 := by positivity
    field_simp
  simp only [key]
  exact (integrable_comp_mul_add integrable_inv_one_add_sq (div_pos hP hs).ne' _).const_mul _

/-- `∫ 1 / (P τ² + 2 q τ + R) dτ = π / √(P R - q²)` for a positive definite quadratic. -/
theorem integral_inv_quadratic {P q R : ℝ} (hP : 0 < P) (hΔ : 0 < P * R - q ^ 2) :
    ∫ τ : ℝ, 1 / (P * τ ^ 2 + 2 * q * τ + R) = π / Real.sqrt (P * R - q ^ 2) := by
  set Δ := P * R - q ^ 2 with hΔdef
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have h2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have key : ∀ τ : ℝ, 1 / (P * τ ^ 2 + 2 * q * τ + R) =
      (P / Δ) * (1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2)⁻¹ := by
    intro τ
    have e : P * τ ^ 2 + 2 * q * τ + R =
        Δ / P * (1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2) := by
      field_simp
      rw [h2, hΔdef]; ring
    rw [e]
    have hpos : 0 < 1 + (P / Real.sqrt Δ * τ + q / Real.sqrt Δ) ^ 2 := by positivity
    field_simp
  simp only [key]
  rw [integral_const_mul,
    integral_comp_mul_add (fun x => (1 + x ^ 2)⁻¹) (P / Real.sqrt Δ) (q / Real.sqrt Δ),
    integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr (div_pos hP hs))]
  field_simp
  rw [h2]

/-! ### The plane kernel -/

/-- The inverse cube of the Euclidean distance from the origin to the point `c + σ a + τ b` of
an affine plane of `ℝ × ℝ × ℝ`, as a function of `(σ, τ)`. -/
noncomputable def planeKernel (a b c : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / Real.sqrt (dot3 (c + p.1 • a + p.2 • b) (c + p.1 • a + p.2 • b)) ^ 3

/-- The squared distance to a point of the affine plane, as a quadratic polynomial. -/
theorem dot3_plane (a b c : ℝ × ℝ × ℝ) (σ τ : ℝ) :
    dot3 (c + σ • a + τ • b) (c + σ • a + τ • b) =
      dot3 a a * σ ^ 2 + 2 * (dot3 a c + τ * dot3 a b) * σ
        + (dot3 c c + 2 * τ * dot3 b c + τ ^ 2 * dot3 b b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The discriminant identity behind the plane integral. -/
theorem plane_discriminant (a b c : ℝ × ℝ × ℝ) :
    (dot3 a a * dot3 b b - dot3 a b ^ 2) * (dot3 a a * dot3 c c - dot3 a c ^ 2)
      - (dot3 a a * dot3 b c - dot3 a b * dot3 a c) ^ 2 = dot3 a a * det3 a b c ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  simp only [dot3, det3]
  ring

/-- The Gram determinant of two vectors is non-negative. -/
theorem gram_nonneg (a b : ℝ × ℝ × ℝ) : 0 ≤ dot3 a a * dot3 b b - dot3 a b ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [dot3]
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
    sq_nonneg (a2 * b3 - a3 * b2)]

/-- The determinant vanishes when its first vector is zero. -/
theorem det3_zero_left (b c : ℝ × ℝ × ℝ) : det3 0 b c = 0 := by
  simp [det3]

/-- The plane kernel takes non-negative values. -/
theorem planeKernel_nonneg (a b c : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : 0 ≤ planeKernel a b c p := by
  unfold planeKernel
  positivity

section Plane

variable {a b c : ℝ × ℝ × ℝ} (h : det3 a b c ≠ 0)
include h

/-- The first of three linearly independent vectors is not zero. -/
theorem plane_A_pos : 0 < dot3 a a := by
  apply dot3_self_pos
  rintro rfl
  exact h (det3_zero_left b c)

/-- The Gram determinant of the first two of three linearly independent vectors is positive. -/
theorem plane_P_pos : 0 < dot3 a a * dot3 b b - dot3 a b ^ 2 := by
  have hA := plane_A_pos h
  have h1 := plane_discriminant a b c
  have h2 : 0 < dot3 a a * det3 a b c ^ 2 := mul_pos hA (by positivity)
  rcases (gram_nonneg a b).eq_or_lt with h3 | h3
  · rw [← h3] at h1
    nlinarith [sq_nonneg (dot3 a a * dot3 b c - dot3 a b * dot3 a c)]
  · exact h3

/-- The quadratic `W(τ) = |a × (c + τ b)|²` is positive. -/
theorem plane_W_pos (τ : ℝ) :
    0 < dot3 a a * (dot3 c c + 2 * τ * dot3 b c + τ ^ 2 * dot3 b b)
      - (dot3 a c + τ * dot3 a b) ^ 2 := by
  have hA := plane_A_pos h
  have hP := plane_P_pos h
  have h1 := plane_discriminant a b c
  have h2 : 0 < dot3 a a * det3 a b c ^ 2 := mul_pos hA (by positivity)
  set P := dot3 a a * dot3 b b - dot3 a b ^ 2 with hPdef
  set R := dot3 a a * dot3 c c - dot3 a c ^ 2 with hRdef
  set q := dot3 a a * dot3 b c - dot3 a b * dot3 a c with hqdef
  have e : dot3 a a * (dot3 c c + 2 * τ * dot3 b c + τ ^ 2 * dot3 b b)
      - (dot3 a c + τ * dot3 a b) ^ 2 = P * τ ^ 2 + 2 * q * τ + R := by
    rw [hPdef, hRdef, hqdef]; ring
  rw [e]
  have h3 : 0 < P * (P * τ ^ 2 + 2 * q * τ + R) := by
    have : P * (P * τ ^ 2 + 2 * q * τ + R) = (P * τ + q) ^ 2 + (P * R - q ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg (P * τ + q)]
  exact (mul_pos_iff_of_pos_left hP).mp h3

/-- The affine plane through `c` spanned by `a` and `b` misses the origin. -/
theorem plane_dot3_pos (σ τ : ℝ) :
    0 < dot3 (c + σ • a + τ • b) (c + σ • a + τ • b) := by
  rw [dot3_plane]
  have hA := plane_A_pos h
  have hW := plane_W_pos h τ
  set A := dot3 a a
  set B := dot3 a c + τ * dot3 a b
  set E := dot3 c c + 2 * τ * dot3 b c + τ ^ 2 * dot3 b b
  have h3 : 0 < A * (A * σ ^ 2 + 2 * B * σ + E) := by
    have : A * (A * σ ^ 2 + 2 * B * σ + E) = (A * σ + B) ^ 2 + (A * E - B ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg (A * σ + B)]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hneg]

/-- The plane kernel of three linearly independent vectors is continuous. -/
theorem continuous_planeKernel : Continuous (planeKernel a b c) := by
  unfold planeKernel
  refine Continuous.div continuous_const ?_ ?_
  · unfold dot3
    fun_prop
  · intro p
    have := plane_dot3_pos h p.1 p.2
    have h2 : 0 < Real.sqrt (dot3 (c + p.1 • a + p.2 • b) (c + p.1 • a + p.2 • b)) :=
      Real.sqrt_pos.mpr this
    positivity

/-- The integral of the plane kernel along a line `τ = const`. -/
theorem integral_planeKernel_fst (τ : ℝ) :
    ∫ σ : ℝ, planeKernel a b c (σ, τ) =
      2 * Real.sqrt (dot3 a a) / ((dot3 a a * dot3 b b - dot3 a b ^ 2) * τ ^ 2
        + 2 * (dot3 a a * dot3 b c - dot3 a b * dot3 a c) * τ
        + (dot3 a a * dot3 c c - dot3 a c ^ 2)) := by
  simp only [planeKernel, dot3_plane]
  rw [integral_inv_sqrt_quadratic_cube (plane_A_pos h) (plane_W_pos h τ)]
  congr 1
  ring

/-- The plane kernel is integrable along every line `τ = const`. -/
theorem integrable_planeKernel_fst (τ : ℝ) :
    Integrable (fun σ : ℝ => planeKernel a b c (σ, τ)) := by
  simp only [planeKernel, dot3_plane]
  exact integrable_inv_sqrt_quadratic_cube (plane_A_pos h) (plane_W_pos h τ)

/-- The plane kernel is integrable over the plane. -/
theorem integrable_planeKernel : Integrable (planeKernel a b c) := by
  rw [Measure.volume_eq_prod]
  rw [integrable_prod_iff' (continuous_planeKernel h).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun τ => integrable_planeKernel_fst h τ, ?_⟩
  have e : (fun τ : ℝ => ∫ σ : ℝ, ‖planeKernel a b c (σ, τ)‖) =
      fun τ : ℝ => (2 * Real.sqrt (dot3 a a)) *
        (1 / ((dot3 a a * dot3 b b - dot3 a b ^ 2) * τ ^ 2
        + 2 * (dot3 a a * dot3 b c - dot3 a b * dot3 a c) * τ
        + (dot3 a a * dot3 c c - dot3 a c ^ 2))) := by
    funext τ
    simp only [Real.norm_eq_abs, abs_of_nonneg (planeKernel_nonneg _ _ _ _)]
    rw [integral_planeKernel_fst h τ]
    ring
  rw [e]
  refine (integrable_inv_quadratic (plane_P_pos h) ?_).const_mul _
  rw [plane_discriminant]
  exact mul_pos (plane_A_pos h) (by positivity)

/-- **The solid angle of a plane.** For linearly independent `a`, `b`, `c` the integral over
the plane of the inverse cube of the distance from the origin to `c + σ a + τ b` is
`2π / |det (a, b, c)|`. -/
theorem integral_planeKernel :
    ∫ p : ℝ × ℝ, planeKernel a b c p = 2 * π / |det3 a b c| := by
  have hint := integrable_planeKernel h
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  simp only [integral_planeKernel_fst h]
  have hA := plane_A_pos h
  have hΔ : 0 < (dot3 a a * dot3 b b - dot3 a b ^ 2) * (dot3 a a * dot3 c c - dot3 a c ^ 2)
      - (dot3 a a * dot3 b c - dot3 a b * dot3 a c) ^ 2 := by
    rw [plane_discriminant]
    exact mul_pos hA (by positivity)
  have e : ∀ τ : ℝ, 2 * Real.sqrt (dot3 a a) / ((dot3 a a * dot3 b b - dot3 a b ^ 2) * τ ^ 2
        + 2 * (dot3 a a * dot3 b c - dot3 a b * dot3 a c) * τ
        + (dot3 a a * dot3 c c - dot3 a c ^ 2)) = (2 * Real.sqrt (dot3 a a)) *
      (1 / ((dot3 a a * dot3 b b - dot3 a b ^ 2) * τ ^ 2
        + 2 * (dot3 a a * dot3 b c - dot3 a b * dot3 a c) * τ
        + (dot3 a a * dot3 c c - dot3 a c ^ 2))) := by
    intro τ; ring
  simp only [e]
  rw [integral_const_mul, integral_inv_quadratic (plane_P_pos h) hΔ, plane_discriminant,
    Real.sqrt_mul hA.le, Real.sqrt_sq_eq_abs]
  have hs : 0 < Real.sqrt (dot3 a a) := Real.sqrt_pos.mpr hA
  have hD : 0 < |det3 a b c| := abs_pos.mpr h
  field_simp

end Plane

end GaussLinking
