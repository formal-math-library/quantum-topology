import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

open Complex
open scoped MatrixGroups

namespace QuasiPrimaryExample

open CFT Matrix Matrix.SpecialLinearGroup

/-- For spin `h - h̄ = k/2` with `k ∈ ℤ`, the phase of the factor `conformalFactor` is the integer
power `(j/|j|)^{-k}` of `j/|j|`, where `j = cz + d`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.

Catalogue: qt-def-quasi-primary-field. -/
theorem factor_eq_zpow (g : SL(2, ℂ)) {h hbar : ℝ} {k : ℤ} (hk : 2 * (h - hbar) = k) (z : ℂ) :
    conformalFactor g h hbar z =
      ((‖g 1 0 * z + g 1 1‖ ^ (-2 * (h + hbar)) : ℝ) : ℂ) *
        ((g 1 0 * z + g 1 1) / ‖g 1 0 * z + g 1 1‖) ^ (-k) := by
  rw [conformalFactor, ← cpow_intCast]
  congr 2
  rw [show -2 * (h - hbar) = -(2 * (h - hbar)) by ring, hk]
  push_cast
  rfl

/-- The cocycle identity of the factor: off the pole of `g₂` at `z`, the factor of `g₁ g₂` at `z`
is the factor of `g₁` at `g₂(z)` times the factor of `g₂` at `z`, for every spin in `½ℤ`.
See more: Dijkgraaf thesis, §2.1, eq. (2.8)-(2.9), p. 21-22.

Catalogue: qt-def-quasi-primary-field. -/
theorem factor_mul (g₁ g₂ : SL(2, ℂ)) {h hbar : ℝ} (hs : ∃ k : ℤ, 2 * (h - hbar) = k)
    (z : ℂ) (hz : g₂ 1 0 * z + g₂ 1 1 ≠ 0) :
    conformalFactor (g₁ * g₂) h hbar z =
      conformalFactor g₁ h hbar ((g₂ 0 0 * z + g₂ 0 1) / (g₂ 1 0 * z + g₂ 1 1)) *
        conformalFactor g₂ h hbar z := by
  obtain ⟨k, hk⟩ := hs
  have hj : (g₁ * g₂) 1 0 * z + (g₁ * g₂) 1 1 =
      (g₁ 1 0 * ((g₂ 0 0 * z + g₂ 0 1) / (g₂ 1 0 * z + g₂ 1 1)) + g₁ 1 1) *
        (g₂ 1 0 * z + g₂ 1 1) := by
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  rw [factor_eq_zpow _ hk, factor_eq_zpow _ hk, factor_eq_zpow _ hk, hj, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast
  rw [mul_div_mul_comm, mul_zpow]
  ring

/-- The dilatation `z ↦ 4z`, given by the diagonal matrix `diag(2, 1/2)` of `SL(2, ℂ)`.
See more: Dijkgraaf thesis, §2.1, eq. (2.8), p. 21.

Catalogue: qt-def-quasi-primary-field. -/
noncomputable def scale : SL(2, ℂ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two]⟩

/-- The standard representation of `SL(2, ℂ)` on `ℂ²`: a matrix acts on column vectors by
matrix multiplication.
See more: Dijkgraaf thesis, §2.1, eq. (2.8), p. 21.

Catalogue: qt-def-quasi-primary-field. -/
noncomputable def standardRep : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp

/-- The field `φ(z) = (z, 1)` of homogeneous coordinates of the point `z` of the finite plane,
valued in the standard representation `ℂ²`.
See more: Dijkgraaf thesis, §2.1, eq. (2.8)-(2.9), p. 21-22.

Catalogue: qt-def-quasi-primary-field. -/
def homogeneous (z : ℂ) : Fin 2 → ℂ := ![z, 1]

/-- At weights `(-1/2, 0)` the factor of `g` at `z`, off the pole, is `cz + d` itself.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem conformalFactor_neg_half (g : SL(2, ℂ)) (z : ℂ) (hz : g 1 0 * z + g 1 1 ≠ 0) :
    conformalFactor g (-1 / 2) 0 z = g 1 0 * z + g 1 1 := by
  have hn : ((‖g 1 0 * z + g 1 1‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
  rw [factor_eq_zpow g (k := -1) (by norm_num)]
  rw [show (-2 * (-1 / 2 + 0) : ℝ) = 1 by norm_num, Real.rpow_one]
  simp only [neg_neg, zpow_one]
  field_simp

/-- The homogeneous-coordinate field `φ(z) = (z, 1)` in the standard representation is
quasi-primary of weights `(h, h̄) = (-1/2, 0)`: `g (z, 1) = (cz + d) (w(z), 1)`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem isQuasiPrimary_homogeneous : IsQuasiPrimary standardRep homogeneous (-1 / 2) 0 := by
  refine ⟨⟨-1, by norm_num⟩, fun g z hz => ?_⟩
  rw [conformalFactor_neg_half g z hz]
  ext i
  fin_cases i
  · have hz' : z * g 1 0 + g 1 1 ≠ 0 := by rwa [mul_comm] at hz
    simp [standardRep, homogeneous, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
  · simp [standardRep, homogeneous, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The factor of the dilatation `z ↦ 4z` at weights `(-1/2, 0)` is `1/2`, not `1`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem conformalFactor_scale_neg_half (z : ℂ) :
    conformalFactor scale (-1 / 2) 0 z = 1 / 2 := by
  rw [conformalFactor_neg_half scale z (by simp [scale])]
  simp [scale]

/-- The homogeneous-coordinate field is not constant: `φ(0) ≠ φ(1)`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem homogeneous_zero_ne_one : homogeneous 0 ≠ homogeneous 1 := by
  intro h
  have := congrFun h 0
  simp [homogeneous] at this

/-- The near miss: the same field in the same representation is not quasi-primary of weights
`(0, 0)`: under the dilatation `z ↦ 4z` at `z = 0` the vector `(0, 1)` goes to `(0, 1/2)`, not
to `(0, 1)`. So a factor `1` in place of `conformalFactor` would refute the first example.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem not_isQuasiPrimary_homogeneous_zero :
    ¬ IsQuasiPrimary standardRep homogeneous 0 0 := by
  intro h
  have h1 := congrFun (h.2 scale 0 (by simp [scale])) 1
  simp [standardRep, homogeneous, conformalFactor, scale, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h1

/-- The right regular representation of `SL(2, ℂ)` on the complex functions on `SL(2, ℂ)`:
`(ρ(g) f)(x) = f(x g)`.
See more: Dijkgraaf thesis, §2.1, eq. (2.8), p. 21.

Catalogue: qt-def-quasi-primary-field. -/
def rightRegular : Representation ℂ SL(2, ℂ) (SL(2, ℂ) → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x => x * g)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft_apply]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by
    simp [LinearMap.funLeft_apply, mul_assoc]

/-- The field whose value at `z` is the function `x ↦ conformalFactor x h h̄ z` on `SL(2, ℂ)`:
the factor of every group element at `z`, for weights `(h, h̄)`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.

Catalogue: qt-def-quasi-primary-field. -/
noncomputable def factorField (h hbar : ℝ) (z : ℂ) : SL(2, ℂ) → ℂ :=
  fun x => conformalFactor x h hbar z

/-- For every spin `h - h̄ ∈ ½ℤ`, the field `factorField h h̄` in the right regular representation
is quasi-primary of weights `(h, h̄)`: this is the cocycle identity of the factor.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem isQuasiPrimary_factorField {h hbar : ℝ} (hs : ∃ k : ℤ, 2 * (h - hbar) = k) :
    IsQuasiPrimary rightRegular (factorField h hbar) h hbar := by
  refine ⟨hs, fun g z hz => funext fun x => ?_⟩
  simp only [rightRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply,
    factorField, Pi.smul_apply, smul_eq_mul]
  rw [factor_mul x g hs z hz, mul_comm]

/-- The field of weights `(1/2, 0)` (spin `1/2`, as for the free fermion) is quasi-primary.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem isQuasiPrimary_factorField_half :
    IsQuasiPrimary rightRegular (factorField (1 / 2) 0) (1 / 2) 0 :=
  isQuasiPrimary_factorField ⟨1, by norm_num⟩

/-- The factor of the identity is `1`, at all weights and points.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.

Catalogue: qt-def-quasi-primary-field. -/
theorem conformalFactor_one (h hbar : ℝ) (z : ℂ) : conformalFactor 1 h hbar z = 1 := by
  simp [conformalFactor]

/-- The factor of `-1 ∈ SL(2, ℂ)` at weights `(1/2, 0)` is `-1`, though its Möbius map is the
identity.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem conformalFactor_neg_one_half (z : ℂ) : conformalFactor (-1) (1 / 2) 0 z = -1 := by
  rw [factor_eq_zpow (-1) (k := 1) (by norm_num)]
  simp

/-- Non-degeneracy of the second example: the field of weights `(1/2, 0)` takes the values `1`
at the identity and `-1` at `-1`, at every point `z`; in particular it is nowhere zero and not
constant as a function on the group.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem factorField_half_values (z : ℂ) :
    factorField (1 / 2) 0 z 1 = 1 ∧ factorField (1 / 2) 0 z (-1) = -1 :=
  ⟨conformalFactor_one _ _ z, conformalFactor_neg_one_half z⟩

/-- The element `-1 ∈ SL(2, ℂ)` acts on the value of the field of weights `(1/2, 0)` by `-1`:
`ρ(-1) φ(z) = -φ(z)`, so `ρ` does not factor through `PSL(2, ℂ)` on it.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem rightRegular_neg_one_factorField_half (z : ℂ) :
    rightRegular (-1) (factorField (1 / 2) 0 z) = -factorField (1 / 2) 0 z := by
  rw [isQuasiPrimary_factorField_half.2 (-1) z (by simp), conformalFactor_neg_one_half]
  have hm : ((-1 : SL(2, ℂ)) 0 0 * z + (-1 : SL(2, ℂ)) 0 1) /
      ((-1 : SL(2, ℂ)) 1 0 * z + (-1 : SL(2, ℂ)) 1 1) = z := by simp
  rw [hm, neg_one_smul]

/-- The near miss: the field of weights `(1/2, 0)` is not quasi-primary of weights `(0, 0)`: at
`g = -1`, `z = 0`, evaluated at the identity, the condition would read `-1 = 1`.
See more: Dijkgraaf thesis, §2.1, eq. (2.9), p. 22.
Catalogue: qt-def-quasi-primary-field. -/
theorem not_isQuasiPrimary_factorField_half_zero :
    ¬ IsQuasiPrimary rightRegular (factorField (1 / 2) 0) 0 0 := by
  intro h
  have h1 := congrFun (h.2 (-1) 0 (by simp)) 1
  have hm : ((-1 : SL(2, ℂ)) 0 0 * 0 + (-1 : SL(2, ℂ)) 0 1) /
      ((-1 : SL(2, ℂ)) 1 0 * 0 + (-1 : SL(2, ℂ)) 1 1) = (0 : ℂ) := by simp
  simp only [rightRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply,
    factorField, Pi.smul_apply, smul_eq_mul, one_mul, hm, conformalFactor_one] at h1
  rw [conformalFactor_neg_one_half] at h1
  have h0 : conformalFactor (-1) 0 0 0 = 1 := by
    rw [factor_eq_zpow (-1) (k := 0) (by norm_num)]
    simp
  rw [h0] at h1
  norm_num at h1

end QuasiPrimaryExample
