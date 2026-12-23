/-
Tests for the inverse stereographic projection `Knot.stereoInv : ℝ³ → S³`.
-/
import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Tests for `Knot.stereoInv`

Computed values (the origin, points inside and outside the unit ball on each axis, the unit
sphere), the closed formula, the chordal distance formula, the range (everything but the pole),
the pole as the point at infinity, the inversion in the unit sphere as the reflection in the
equator, and the elementary properties:
`stereoInv` is a smooth injective immersion and an open embedding, a diffeomorphism onto the
sphere minus the pole with inverse `y ↦ (y₀, y₁, y₂) / (1 - y₃)`, and it is the inverse of
Mathlib's stereographic chart from the pole `(0, 0, 0, 1)` up to the scaling by `2` in Mathlib's
convention; a linear isometry of `ℝ⁴` carries it to the inverse stereographic projection from any
other pole.  Its partial derivatives are computed, and with them its orientation character: the
outward normal of the sphere followed by the partial derivatives is a positive basis of `ℝ⁴`.
-/

namespace Knot

namespace StereographicSanity

open scoped Manifold ContDiff
open Metric

/-- Value: the origin of `ℝ³` goes to the point `(0, 0, 0, -1)` opposite to the pole. -/
theorem stereoInv_origin :
    (stereoInv 0 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, -1] :=
  stereoInv_zero

/-- Value: a point inside the unit ball on the first axis. -/
theorem stereoInv_half_first :
    (stereoInv !₂[1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 4)) = !₂[4 / 5, 0, 0, -3 / 5] := by
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Value: a point inside the unit ball on the second axis. -/
theorem stereoInv_half_second :
    (stereoInv !₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 4)) = !₂[0, 4 / 5, 0, -3 / 5] := by
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Value: a point inside the unit ball on the third axis. -/
theorem stereoInv_half_third :
    (stereoInv !₂[0, 0, 1 / 2] : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 4 / 5, -3 / 5] := by
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Value: a point outside the unit ball goes to the hemisphere of the pole. -/
theorem stereoInv_two_first :
    (stereoInv !₂[2, 0, 0] : EuclideanSpace ℝ (Fin 4)) = !₂[4 / 5, 0, 0, 3 / 5] := by
  rw [stereoInv_apply, norm_sq_eq_sum_three]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The closed formula: `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem stereoInv_formula (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * x 0 / (‖x‖ ^ 2 + 1), 2 * x 1 / (‖x‖ ^ 2 + 1), 2 * x 2 / (‖x‖ ^ 2 + 1),
        (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)] :=
  stereoInv_apply x

/-- The unit sphere of `ℝ³` is fixed, as the equator `x₃ = 0` of `S³`. -/
theorem stereoInv_unit (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) = !₂[x 0, x 1, x 2, 0] :=
  stereoInv_of_norm_eq_one hx

/-- The open unit ball goes to the open hemisphere opposite to the pole. -/
theorem stereoInv_last_neg_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 < 0 ↔ ‖x‖ < 1 := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  rw [stereoInv_apply]
  simp only [Matrix.cons_val]
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · have h1 : ‖x‖ ^ 2 < 1 ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
  · intro h
    right
    have h1 : ‖x‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero
    exact ⟨by linarith, hpos⟩

/-- Non-example: the pole `(0, 0, 0, 1)` is not the image of any point of `ℝ³`. -/
theorem stereoInv_ne_northPole (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) ≠ !₂[0, 0, 0, 1] := by
  intro h
  apply stereoInv_apply_three_ne_one x
  rw [h]
  rfl

/-- The range is the sphere minus the pole: every other point of the sphere is reached. -/
theorem stereoInv_range :
    Set.range stereoInv =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (y : EuclideanSpace ℝ (Fin 4)) ≠ !₂[0, 0, 0, 1]} := by
  rw [range_stereoInv]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h h'
    apply h
    rw [h']
    rfl
  · intro h h'
    apply h
    have hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [norm_sq_eq_sum_four, h'] at hy
    have hs : (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
        (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 = 0 := by linarith
    have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      nlinarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)]
    ext i
    fin_cases i <;> simp [h0, h1, h2, h']

/-- The chordal distance formula of the stereographic projection:
`‖σ x - σ y‖² = 4 ‖x - y‖² / ((‖x‖² + 1) (‖y‖² + 1))`; distances are scaled by the conformal
factor `2 / (‖x‖² + 1)` near `x`. -/
theorem stereoInv_chordal (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖(stereoInv x : EuclideanSpace ℝ (Fin 4)) - stereoInv y‖ ^ 2 =
      4 * ‖x - y‖ ^ 2 / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
  have hx : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hy : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
  have ex := norm_sq_eq_sum_three x
  have ey := norm_sq_eq_sum_three y
  rw [norm_sq_eq_sum_four, stereoInv_apply, stereoInv_apply, norm_sq_eq_sum_three (x - y)]
  simp only [PiLp.sub_apply, Matrix.cons_val]
  field_simp
  rw [ex, ey]
  ring

/-- Two points of `ℝ³` with the same image are equal. -/
theorem stereoInv_inj : Function.Injective stereoInv :=
  stereoInv_injective

/-- The map is smooth from `ℝ³` to the manifold `S³`. -/
theorem stereoInv_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ stereoInv :=
  contMDiff_stereoInv

/-- The map is an immersion. -/
theorem stereoInv_immersion (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) stereoInv x) :=
  mfderiv_stereoInv_injective x

/-- The map is an open embedding: a homeomorphism of `ℝ³` onto an open subset of `S³`. -/
theorem stereoInv_openEmbedding : Topology.IsOpenEmbedding stereoInv :=
  isOpenEmbedding_stereoInv

/-- The stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)` inverts the map. -/
theorem stereoInv_leftInverse (x : EuclideanSpace ℝ (Fin 3)) :
    ((1 - (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ •
      !₂[(stereoInv x : EuclideanSpace ℝ (Fin 4)) 0, (stereoInv x : EuclideanSpace ℝ (Fin 4)) 1,
        (stereoInv x : EuclideanSpace ℝ (Fin 4)) 2] : EuclideanSpace ℝ (Fin 3)) = x :=
  stereoProj_stereoInv x

/-- The stereographic projection is also a right inverse: a point `y` of the sphere other than
the pole is the image of the point `(y₀, y₁, y₂) / (1 - y₃)`. -/
theorem stereoInv_rightInverse (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1) :
    stereoInv ((1 - (y : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ •
      (!₂[(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1,
        (y : EuclideanSpace ℝ (Fin 4)) 2] : EuclideanSpace ℝ (Fin 3))) = y :=
  Subtype.ext (stereoInv_stereoProj (by simp) hy)

/-- The map is a diffeomorphism of `ℝ³` onto the complement of the pole, an open subset of `S³`:
it is smooth, its range is open and is the sphere minus the pole, and it has a two-sided inverse
on this range that is smooth there. -/
theorem stereoInv_diffeomorphism :
    ContMDiff (𝓡 3) (𝓡 3) ∞ stereoInv ∧ IsOpen (Set.range stereoInv) ∧
      Set.range stereoInv =
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (y : EuclideanSpace ℝ (Fin 4)) ≠ !₂[0, 0, 0, 1]} ∧
      ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (Set.range stereoInv) ∧ (∀ x, g (stereoInv x) = x) ∧
          ∀ y ∈ Set.range stereoInv, stereoInv (g y) = y := by
  refine ⟨contMDiff_stereoInv, isOpenEmbedding_stereoInv.isOpen_range, stereoInv_range,
    fun y => stereoProj y, ?_, stereoProj_stereoInv, ?_⟩
  · rw [range_stereoInv_eq_compl_pole]
    exact contMDiffOn_stereoProj_coe
  · rintro _ ⟨x, rfl⟩
    exact congrArg stereoInv (stereoProj_stereoInv x)

/-- The map agrees with the inverse of Mathlib's stereographic projection from the pole
`(0, 0, 0, 1)`, at the point `2 • (x₀, x₁, x₂, 0)` of the hyperplane orthogonal to the pole. -/
theorem stereoInv_eq_mathlib (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ (hv : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1)
      (hx : (2 : ℝ) • (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
        (Submodule.span ℝ {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ),
      stereoInv x = (stereographic hv).symm ⟨(2 : ℝ) • !₂[x 0, x 1, x 2, 0], hx⟩ := by
  have hv : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  exact ⟨hv, two_smul_mem_orthogonal_pole x, stereoInv_eq_stereographic_symm x hv⟩

/-- The choice of the pole is a choice of coordinates of `ℝ⁴`: for every linear isometry `B` of
`ℝ⁴`, the map `x ↦ B (stereoInv x)` is the inverse of Mathlib's stereographic projection from the
pole `B (0, 0, 0, 1)`, at the point `2 • B (x₀, x₁, x₂, 0)` of the hyperplane orthogonal to that
pole. -/
theorem stereoInv_other_pole (B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ (hv : ‖B (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1)
      (hx : (2 : ℝ) • B (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
        (Submodule.span ℝ {B (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ),
      B (stereoInv x) =
        ((stereographic hv).symm ⟨(2 : ℝ) • B !₂[x 0, x 1, x 2, 0], hx⟩ :
          EuclideanSpace ℝ (Fin 4)) := by
  have hv : ‖B (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp
  have hx : (2 : ℝ) • B (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      (Submodule.span ℝ {B (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  refine ⟨hv, hx, ?_⟩
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hn : ‖(2 : ℝ) • B (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      4 * ‖x‖ ^ 2 := by
    have ha : ‖(!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_sum_four, norm_sq_eq_sum_three]
      simp
    rw [norm_smul, LinearIsometryEquiv.norm_map, mul_pow, ha]
    norm_num
  have hvec : stereoVec x = (2 : ℝ) • (!₂[x 0, x 1, x 2, 0] : EuclideanSpace ℝ (Fin 4)) +
      (‖x‖ ^ 2 - 1) • (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    fin_cases i <;> simp [stereoVec]
  change _ = (stereoInvFun hv _ : EuclideanSpace ℝ (Fin 4))
  rw [stereoInvFun_apply, stereoInv_coe, hvec]
  simp only [Submodule.coe_norm, hn, map_smul, map_add]
  match_scalars <;> field_simp

/-- The partial derivatives of the inverse stereographic projection, read in `ℝ⁴`: at a point
`x` with `s = ‖x‖² + 1`, the derivative along the `j`-th axis is
`(2 / s) e_j - (4 x_j / s²) (x₀, x₁, x₂, -1)`. -/
theorem stereoInv_partial_derivative (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun t : ℝ =>
        (stereoInv (x + t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)))
      ((2 / (‖x‖ ^ 2 + 1)) • (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) -
        (4 * x j / (‖x‖ ^ 2 + 1) ^ 2) • (!₂[x 0, x 1, x 2, -1] : EuclideanSpace ℝ (Fin 4))) 0 := by
  have hs : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hs' : ‖x‖ ^ 2 + 1 ≠ 0 := hs.ne'
  -- the square of the norm along the line
  have hN : ∀ t : ℝ, ‖x + t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + 1 =
      ‖x‖ ^ 2 + 1 + (2 * t * x j + t ^ 2) := by
    intro t
    rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three]
    fin_cases j <;> simp <;> ring
  -- the numerator along the line
  have hV : ∀ t : ℝ, stereoVec (x + t • EuclideanSpace.single j (1 : ℝ)) =
      stereoVec x + t • ((2 : ℝ) • (EuclideanSpace.single j.castSucc (1 : ℝ) :
        EuclideanSpace ℝ (Fin 4))) +
        (2 * t * x j + t ^ 2) • (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) := by
    intro t
    have h := hN t
    ext i
    fin_cases j <;> fin_cases i <;> simp [stereoVec] at h ⊢ <;> linarith
  -- the scalar derivatives, for real parameters `a` (the coordinate) and `s` (the denominator)
  have hlin : ∀ a : ℝ, HasDerivAt (fun t : ℝ => 2 * t * a + t ^ 2) (2 * a) 0 := by
    intro a
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * a) (2 * 1 * a) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const a
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).fun_pow 2
    exact (h1.fun_add h2).congr_deriv (by simp)
  have hinv : ∀ a s : ℝ, s ≠ 0 →
      HasDerivAt (fun t : ℝ => (s + (2 * t * a + t ^ 2))⁻¹) (-(2 * a) / s ^ 2) 0 := by
    intro a s hs0
    exact (((hlin a).const_add s).fun_inv (by simpa using hs0)).congr_deriv (by simp)
  have hnum : ∀ (a : ℝ) (V A B : EuclideanSpace ℝ (Fin 4)),
      HasDerivAt (fun t : ℝ => V + t • A + (2 * t * a + t ^ 2) • B) ((1 : ℝ) • A + (2 * a) • B) 0 :=
    fun a V A B => (((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add V).fun_add
      ((hlin a).smul_const B)
  have hprod := (hinv (x j) (‖x‖ ^ 2 + 1) hs').fun_smul
    (hnum (x j) (stereoVec x)
      ((2 : ℝ) • (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))
      (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))
  have hfun : (fun t : ℝ =>
      (stereoInv (x + t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4))) =
      fun t : ℝ => (‖x‖ ^ 2 + 1 + (2 * t * x j + t ^ 2))⁻¹ •
        (stereoVec x + t • ((2 : ℝ) • (EuclideanSpace.single j.castSucc (1 : ℝ) :
          EuclideanSpace ℝ (Fin 4))) +
          (2 * t * x j + t ^ 2) •
            (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))) := by
    funext t
    rw [stereoInv_coe, hN, hV]
  rw [hfun]
  refine hprod.congr_deriv ?_
  have e3 := norm_sq_eq_sum_three x
  ext i
  fin_cases j <;> fin_cases i <;> simp [stereoVec] <;> field_simp <;> ring

/-- The inverse stereographic projection preserves orientation, for the standard orientation of
`ℝ³` and the orientation of the 3-sphere as the boundary of the unit ball of `ℝ⁴`, outward normal
first: at every point `x` the outward normal `stereoInv x` followed by the three partial
derivatives of `stereoInv` at `x` is a basis of `ℝ⁴` of determinant `8 / (‖x‖² + 1)³ > 0`. -/
theorem stereoInv_orientation (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : Fin 3 → EuclideanSpace ℝ (Fin 4),
      (∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
        (stereoInv (x + t • EuclideanSpace.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)))
        (D j) 0) ∧
      (Matrix.of fun i k : Fin 4 =>
        (![(stereoInv x : EuclideanSpace ℝ (Fin 4)), D 0, D 1, D 2] i) k).det =
        8 / (‖x‖ ^ 2 + 1) ^ 3 := by
  refine ⟨fun j => (2 / (‖x‖ ^ 2 + 1)) •
      (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) -
        (4 * x j / (‖x‖ ^ 2 + 1) ^ 2) • (!₂[x 0, x 1, x 2, -1] : EuclideanSpace ℝ (Fin 4)),
    fun j => stereoInv_partial_derivative x j, ?_⟩
  have hs : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have e3 := norm_sq_eq_sum_three x
  rw [stereoInv_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  field_simp
  rw [e3]
  ring

/-- The pole is the point at infinity of `ℝ³`: the chordal distance from the image of `x` to the
pole `(0, 0, 0, 1)` is `2 / √(‖x‖² + 1)`, and the images of points that go to infinity in `ℝ³`
converge to the pole. -/
theorem stereoInv_tendsto_pole :
    (∀ x : EuclideanSpace ℝ (Fin 3),
        ‖(stereoInv x : EuclideanSpace ℝ (Fin 4)) - !₂[0, 0, 0, 1]‖ ^ 2 = 4 / (‖x‖ ^ 2 + 1)) ∧
      Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4)))
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (nhds !₂[0, 0, 0, 1]) := by
  have hd : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖(stereoInv x : EuclideanSpace ℝ (Fin 4)) - !₂[0, 0, 0, 1]‖ ^ 2 = 4 / (‖x‖ ^ 2 + 1) := by
    intro x
    have hx : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    have ex := norm_sq_eq_sum_three x
    rw [norm_sq_eq_sum_four, stereoInv_apply]
    simp only [PiLp.sub_apply, Matrix.cons_val]
    field_simp
    rw [ex]
    ring
  refine ⟨hd, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => 4 / (‖x‖ ^ 2 + 1))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 + 1)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1
        ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
    exact h1.const_div_atTop 4
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [← hd x, Real.sqrt_sq (norm_nonneg _)]

/-- The inversion in the unit sphere of `ℝ³` is the reflection of the 3-sphere in the equatorial
hyperplane `y₃ = 0`, which exchanges the pole and the image `(0, 0, 0, -1)` of the origin: for
`x ≠ 0` the image of `x / ‖x‖²` is the image of `x` with the last coordinate negated. -/
theorem stereoInv_inversion (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    (stereoInv ((‖x‖ ^ 2)⁻¹ • x) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(stereoInv x : EuclideanSpace ℝ (Fin 4)) 0, (stereoInv x : EuclideanSpace ℝ (Fin 4)) 1,
        (stereoInv x : EuclideanSpace ℝ (Fin 4)) 2,
        -(stereoInv x : EuclideanSpace ℝ (Fin 4)) 3] := by
  have hn : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
  have hs : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hnorm : ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm, mul_pow]
    field_simp
  rw [stereoInv_apply, stereoInv_apply, hnorm]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The map is the case `d = 3` of `EuclideanSpace.stereoEquatorSymm`, and the stereographic
projection `EuclideanSpace.stereoEquator` inverts it. -/
theorem stereoInv_eq_stereoEquatorSymm (x : EuclideanSpace ℝ (Fin 3)) :
    stereoInv x = EuclideanSpace.stereoEquatorSymm 3 x ∧
      EuclideanSpace.stereoEquator 3 (stereoInv x : EuclideanSpace ℝ (Fin 4)) = x := by
  constructor
  · refine Subtype.ext ?_
    rw [stereoInv_apply]
    ext i
    fin_cases i <;>
      simp [EuclideanSpace.stereoEquatorSymm, Fin.snoc, Fin.castPred, Fin.castLT] <;> ring
  · have h : (1 : ℝ) - (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 :=
      sub_ne_zero.2 (Ne.symm (stereoInv_apply_three_ne_one x))
    conv_rhs => rw [← stereoInv_leftInverse x]
    ext i
    fin_cases i <;> simp [EuclideanSpace.stereoEquator]

end StereographicSanity

end Knot
