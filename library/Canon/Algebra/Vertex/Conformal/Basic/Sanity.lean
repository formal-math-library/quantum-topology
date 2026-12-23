import Canon.Algebra.Vertex.Conformal.Basic
import Canon.Lemmas.Vertex.TwoLevelSystem
import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Tests for quasi-primary fields

The factor `(cz + d)^(-2h) (c̄z̄ + d̄)^(-2h̄)` of the transformation rule in closed form and for the
weights `(h, h)`, `(1, 0)`, `(0, 1)`, and on the matrix `-1`. The field `z ↦ (z, 1)` with values in
the defining representation of `SL(2, ℂ)` is quasi-primary of weights `(-1/2, 0)` and of no other
weights among `(0, 0)`, `(1/2, 0)`, `(0, -1/2)`, `(0, 1/2)`; the constant field `(1, 0)` is
covariant for the matrices with `c = 0` only; the conjugate field `z ↦ (z̄, 1)` of
the conjugate representation is quasi-primary of weights `(0, -1/2)` and not of weights `(-1/2, 0)`;
fixed vectors give fields of weights `(0, 0)`; weights with `h - h̄ = 1/4` are excluded; the matrix
`-1` acts by a sign; sums.
-/

namespace CFT.Sanity

open Complex
open scoped MatrixGroups

section Factor

/-- The factor of the transformation rule in the form of the source:
`|cz + d|^(-4h̄) (cz + d)^(-2(h - h̄))`, where `2(h - h̄)` is the integer `k`. -/
theorem conformalFactor_eq (g : SL(2, ℂ)) {h hbar : ℝ} {k : ℤ} (hk : 2 * (h - hbar) = k) (z : ℂ)
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    conformalFactor g h hbar z =
      ((‖g 1 0 * z + g 1 1‖ ^ (-4 * hbar) : ℝ) : ℂ) * (g 1 0 * z + g 1 1) ^ (-k) := by
  have hn : 0 < ‖g 1 0 * z + g 1 1‖ := norm_pos_iff.2 hz
  have hn' : ((‖g 1 0 * z + g 1 1‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
  have e1 : -2 * (h + hbar) = -4 * hbar + ((-k : ℤ) : ℝ) := by
    push_cast
    linarith
  have e2 : (((-2 * (h - hbar) : ℝ)) : ℂ) = ((-k : ℤ) : ℂ) := by
    have hk' : (2 : ℂ) * ((h : ℂ) - hbar) = k := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hk
    push_cast
    linear_combination (-1 : ℂ) * hk'
  rw [conformalFactor, e1, Real.rpow_add hn, Real.rpow_intCast, e2, cpow_intCast, div_zpow]
  push_cast
  field_simp

/-- For a spinless field, `h = h̄`, the factor is the positive real number `|cz + d|^(-4h)`. -/
theorem conformalFactor_self (g : SL(2, ℂ)) (h : ℝ) (z : ℂ) (hz : g 1 0 * z + g 1 1 ≠ 0) :
    conformalFactor g h h z = ((‖g 1 0 * z + g 1 1‖ ^ (-4 * h) : ℝ) : ℂ) := by
  rw [conformalFactor_eq g (k := 0) (by simp) z hz]
  simp

/-- For weights `(1, 0)` the factor is `(cz + d)^(-2)`, the derivative of the Möbius
transformation. -/
theorem conformalFactor_one_zero (g : SL(2, ℂ)) (z : ℂ) (hz : g 1 0 * z + g 1 1 ≠ 0) :
    conformalFactor g 1 0 z = ((g 1 0 * z + g 1 1) ^ 2)⁻¹ := by
  rw [conformalFactor_eq g (k := 2) (by norm_num) z hz]
  simp [zpow_neg]

/-- For weights `(0, 1)` the factor is the complex conjugate of `(cz + d)^(-2)`. -/
theorem conformalFactor_zero_one (g : SL(2, ℂ)) (z : ℂ) (hz : g 1 0 * z + g 1 1 ≠ 0) :
    conformalFactor g 0 1 z = ((starRingEnd ℂ (g 1 0 * z + g 1 1)) ^ 2)⁻¹ := by
  rw [conformalFactor_eq g (k := -2) (by norm_num) z hz]
  have hn : 0 < ‖g 1 0 * z + g 1 1‖ := norm_pos_iff.2 hz
  have hc : starRingEnd ℂ (g 1 0 * z + g 1 1) ≠ 0 := (map_ne_zero _).2 hz
  have h1 : ((‖g 1 0 * z + g 1 1‖ ^ (-4 * (1 : ℝ)) : ℝ) : ℂ) =
      (((g 1 0 * z + g 1 1) * starRingEnd ℂ (g 1 0 * z + g 1 1)) ^ 2)⁻¹ := by
    rw [mul_conj, normSq_eq_norm_sq]
    have : (-4 * (1 : ℝ)) = ((-4 : ℤ) : ℝ) := by norm_num
    rw [this, Real.rpow_intCast]
    push_cast
    rw [← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  simp only [neg_neg]
  field_simp

/-- The matrix `-1` acts on the plane as the identity, and its factor is the sign
`(-1)^(2(h - h̄))`: fields of half-integer spin see the double cover. -/
theorem conformalFactor_neg_one {h hbar : ℝ} {k : ℤ} (hk : 2 * (h - hbar) = k) (z : ℂ) :
    conformalFactor (-1) h hbar z = (-1) ^ k := by
  rw [conformalFactor_eq (-1) hk z (by simp)]
  simp [zpow_neg, ← inv_zpow]

end Factor

section Examples

/-- The defining representation of `SL(2, ℂ)` on `ℂ²`, by matrix multiplication, exists. -/
theorem exists_standardRep : ∃ ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ),
    ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v :=
  ⟨{ toFun := fun g => Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ)
     map_one' := by
       rw [Matrix.SpecialLinearGroup.coe_one, Matrix.toLin'_one]
       rfl
     map_mul' := fun g g' => by
       rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin'_mul]
       rfl }, fun _ _ => rfl⟩

/-- Example: under the defining representation of `SL(2, ℂ)` on `ℂ²` the field `φ(z) = (z, 1)` is
quasi-primary of weights `(-1/2, 0)`, because `g (z, 1) = (cz + d) (g·z, 1)`. -/
theorem isQuasiPrimary_spinor (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) :
    IsQuasiPrimary ρ (fun z => ![z, 1]) (-1 / 2) 0 := by
  refine ⟨⟨-1, by norm_num⟩, fun g z hz => ?_⟩
  rw [hρ, conformalFactor_eq g (k := -1) (by norm_num) z hz]
  simp only [mul_zero, Real.rpow_zero, ofReal_one, one_mul, neg_neg, zpow_one]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hz]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The dilation `z ↦ 4z`, as the matrix with diagonal `(2, 1/2)`. -/
theorem exists_dilation : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![2, 0; 0, 1 / 2] :=
  ⟨⟨!![2, 0; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩, rfl⟩

/-- The field `φ(z) = (z, 1)` is not quasi-primary of weights `(0, 0)`: it is not invariant
under dilations. -/
theorem not_isQuasiPrimary_spinor_zero (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) :
    ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 0 := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := exists_dilation
  have hg10 : g 1 0 = 0 := by simp [hg]
  have hg11 : g 1 1 = 1 / 2 := by simp [hg]
  have h1 := h g 0 (by rw [hg10, hg11]; norm_num)
  rw [hρ, conformalFactor_self g 0 0 (by rw [hg10, hg11]; norm_num)] at h1
  have h2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at h2

/-- The field `φ(z) = (z, 1)` is not quasi-primary of weights `(1/2, 0)`: the sign of the weight
matters. -/
theorem not_isQuasiPrimary_spinor_pos (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) :
    ¬IsQuasiPrimary ρ (fun z => ![z, 1]) (1 / 2) 0 := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := exists_dilation
  have hg10 : g 1 0 = 0 := by simp [hg]
  have hg11 : g 1 1 = 1 / 2 := by simp [hg]
  have h1 := h g 0 (by rw [hg10, hg11]; norm_num)
  rw [hρ, conformalFactor_eq g (k := 1) (by norm_num) 0 (by rw [hg10, hg11]; norm_num)] at h1
  have h2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at h2
  norm_num at h2

/-- The rotation by a half turn, `z ↦ -z`, as the matrix with diagonal `(i, -i)`. -/
theorem exists_halfTurn : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![I, 0; 0, -I] :=
  ⟨⟨!![I, 0; 0, -I], by simp [Matrix.det_fin_two]⟩, rfl⟩

/-- The field `φ(z) = (z, 1)` is not quasi-primary of weights `(0, -1/2)`: the two weights cannot
be exchanged. -/
theorem not_isQuasiPrimary_spinor_swap (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) :
    ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 (-1 / 2) := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := exists_halfTurn
  have hg10 : g 1 0 = 0 := by simp [hg]
  have hg11 : g 1 1 = -I := by simp [hg]
  have h1 := h g 0 (by rw [hg10, hg11]; simp)
  rw [hρ, conformalFactor_eq g (k := 1) (by norm_num) 0 (by rw [hg10, hg11]; simp)] at h1
  have h2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at h2
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3

/-- The weights must differ by a half-integer: no field, not even the zero field, is
quasi-primary of weights `(1/4, 0)`. -/
theorem not_isQuasiPrimary_quarter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ SL(2, ℂ) V) (φ : ℂ → V) : ¬IsQuasiPrimary ρ φ (1 / 4) 0 := by
  rintro ⟨⟨k, hk⟩, -⟩
  have h1 : ((2 * k : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have h2 : 2 * k = 1 := by exact_mod_cast h1
  omega

/-- A vector fixed by the representation, as a constant field, is quasi-primary of weights
`(0, 0)`. -/
theorem isQuasiPrimary_const {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ SL(2, ℂ) V) (v : V) (hv : ∀ g, ρ g v = v) :
    IsQuasiPrimary ρ (fun _ => v) 0 0 := by
  refine ⟨⟨0, by simp⟩, fun g z hz => ?_⟩
  rw [hv, conformalFactor_self g 0 z hz]
  simp

/-- The conjugate of the defining representation of `SL(2, ℂ)` on `ℂ²`, by multiplication with the
entrywise complex conjugate matrix, exists. -/
theorem exists_conjRep : ∃ ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ),
    ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ),
      ρ g v = ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).mulVec v :=
  ⟨{ toFun := fun g => Matrix.toLin' ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))
     map_one' := by
       rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
         Matrix.toLin'_one]
       rfl
     map_mul' := fun g g' => by
       rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, Matrix.toLin'_mul]
       rfl }, fun _ _ => rfl⟩

/-- Example with `h̄ ≠ 0`: under the conjugate representation the field `φ(z) = (z̄, 1)` is
quasi-primary of weights `(0, -1/2)`, because `ḡ (z̄, 1) = (c̄z̄ + d̄) (conj (g·z), 1)` and
`c̄z̄ + d̄ = |cz + d|² (cz + d)⁻¹`. -/
theorem isQuasiPrimary_conjSpinor (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ),
      ρ g v = ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).mulVec v) :
    IsQuasiPrimary ρ (fun z => ![starRingEnd ℂ z, 1]) 0 (-1 / 2) := by
  refine ⟨⟨1, by norm_num⟩, fun g z hz => ?_⟩
  rw [hρ, conformalFactor_eq g (k := 1) (by norm_num) z hz]
  have hc : starRingEnd ℂ (g 1 0 * z + g 1 1) ≠ 0 := (map_ne_zero _).2 hz
  have h1 : ((‖g 1 0 * z + g 1 1‖ ^ (-4 * (-1 / 2 : ℝ)) : ℝ) : ℂ) * (g 1 0 * z + g 1 1) ^ (-1 : ℤ) =
      starRingEnd ℂ (g 1 0 * z + g 1 1) := by
    have e : (-4 * (-1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    have e2 : (g 1 0 * z + g 1 1) * starRingEnd ℂ (g 1 0 * z + g 1 1) =
        ((‖g 1 0 * z + g 1 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, normSq_eq_norm_sq]
    rw [e, Real.rpow_natCast, zpow_neg_one, ← e2]
    field_simp
  rw [h1]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one,
      Matrix.map_apply, map_div₀]
    rw [mul_div_cancel₀ _ hc]
    simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The modulus of `cz + d` enters with the power `-4h̄`: the field `φ(z) = (z, 1)`, of weights
`(-1/2, 0)`, is not quasi-primary of weights `(0, 1/2)`, although `h - h̄` is the same. -/
theorem not_isQuasiPrimary_spinor_shift (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) :
    ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 (1 / 2) := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := exists_dilation
  have hg10 : g 1 0 = 0 := by simp [hg]
  have hg11 : g 1 1 = 1 / 2 := by simp [hg]
  have h1 := h g 0 (by rw [hg10, hg11]; norm_num)
  rw [hρ, conformalFactor_eq g (k := -1) (by norm_num) 0 (by rw [hg10, hg11]; norm_num)] at h1
  have h2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at h2
  norm_num at h2

/-- The conjugate field `φ(z) = (z̄, 1)` is not quasi-primary of weights `(-1/2, 0)`, the weights
of `(z, 1)`: a holomorphic and an antiholomorphic weight are not the same thing. -/
theorem not_isQuasiPrimary_conjSpinor_swap (ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ))
    (hρ : ∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ),
      ρ g v = ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).mulVec v) :
    ¬IsQuasiPrimary ρ (fun z => ![starRingEnd ℂ z, 1]) (-1 / 2) 0 := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := exists_halfTurn
  have hg10 : g 1 0 = 0 := by simp [hg]
  have hg11 : g 1 1 = -I := by simp [hg]
  have h1 := h g 0 (by rw [hg10, hg11]; simp)
  rw [hρ, conformalFactor_eq g (k := -1) (by norm_num) 0 (by rw [hg10, hg11]; simp)] at h1
  have h2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at h2
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3

/-- Covariance under translations, rotations and dilations is not enough: the constant field
`φ(z) = (1, 0)` of the defining representation transforms by the rule of weights `(1/2, 0)` under
every matrix with `c = 0`, but the special conformal map `z ↦ z / (z + 1)` moves it off the line
through `(1, 0)`, so it is not quasi-primary of these weights. -/
theorem not_isQuasiPrimary_const_of_affine :
    ∃ ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ),
      (∀ g : SL(2, ℂ), g 1 0 = 0 → ∀ z, ρ g ![1, 0] = conformalFactor g (1 / 2) 0 z • ![1, 0]) ∧
        ¬IsQuasiPrimary ρ (fun _ => ![1, 0]) (1 / 2) 0 := by
  obtain ⟨ρ, hρ⟩ := exists_standardRep
  refine ⟨ρ, fun g hc z => ?_, ?_⟩
  · have hdet : g 0 0 * g 1 1 = 1 := by
      have h := g.2
      rw [Matrix.det_fin_two] at h
      simp only [hc, mul_zero, sub_zero] at h
      exact h
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
    rw [hρ, conformalFactor_eq g (k := 1) (by norm_num) z (by simpa [hc] using hd)]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc, eq_inv_of_mul_eq_one_left hdet]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc]
  · rintro ⟨-, h⟩
    obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 1] :=
      ⟨⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
    have h1 := h g 0 (by simp [hg])
    rw [hρ] at h1
    have h2 := congrFun h1 1
    simp [Matrix.mulVec, hg] at h2

/-- The examples with the defining representation are not vacuous: the representation exists,
and under it the field `φ(z) = (z, 1)` is quasi-primary of weights `(-1/2, 0)` and of none of the
weights `(0, 0)`, `(1/2, 0)`, `(0, -1/2)`, `(0, 1/2)`. -/
theorem exists_isQuasiPrimary_spinor :
    ∃ ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ),
      (∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ), ρ g v = (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) ∧
        IsQuasiPrimary ρ (fun z => ![z, 1]) (-1 / 2) 0 ∧
        ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 0 ∧
        ¬IsQuasiPrimary ρ (fun z => ![z, 1]) (1 / 2) 0 ∧
        ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 (-1 / 2) ∧
        ¬IsQuasiPrimary ρ (fun z => ![z, 1]) 0 (1 / 2) := by
  obtain ⟨ρ, hρ⟩ := exists_standardRep
  exact ⟨ρ, hρ, isQuasiPrimary_spinor ρ hρ, not_isQuasiPrimary_spinor_zero ρ hρ,
    not_isQuasiPrimary_spinor_pos ρ hρ, not_isQuasiPrimary_spinor_swap ρ hρ,
    not_isQuasiPrimary_spinor_shift ρ hρ⟩

/-- The example with `h̄ ≠ 0` is not vacuous: the conjugate representation exists, and under it
the field `φ(z) = (z̄, 1)` is quasi-primary of weights `(0, -1/2)` and not of weights
`(-1/2, 0)`. -/
theorem exists_isQuasiPrimary_conjSpinor :
    ∃ ρ : Representation ℂ SL(2, ℂ) (Fin 2 → ℂ),
      (∀ (g : SL(2, ℂ)) (v : Fin 2 → ℂ),
        ρ g v = ((g : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).mulVec v) ∧
        IsQuasiPrimary ρ (fun z => ![starRingEnd ℂ z, 1]) 0 (-1 / 2) ∧
        ¬IsQuasiPrimary ρ (fun z => ![starRingEnd ℂ z, 1]) (-1 / 2) 0 := by
  obtain ⟨ρ, hρ⟩ := exists_conjRep
  exact ⟨ρ, hρ, isQuasiPrimary_conjSpinor ρ hρ, not_isQuasiPrimary_conjSpinor_swap ρ hρ⟩

end Examples

section Properties

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The matrix `-1` acts on a quasi-primary field by the sign `(-1)^(2(h - h̄))`: fields with
`h - h̄` a half-integer but not an integer change sign. -/
theorem neg_one_apply {ρ : Representation ℂ SL(2, ℂ) V} {φ : ℂ → V} {h hbar : ℝ}
    (hφ : IsQuasiPrimary ρ φ h hbar) {k : ℤ} (hk : 2 * (h - hbar) = k) (z : ℂ) :
    ρ (-1) (φ z) = ((-1 : ℂ) ^ k) • φ z := by
  have h1 := hφ.2 (-1) z (by simp)
  rw [conformalFactor_neg_one hk] at h1
  rw [h1]
  congr 1
  simp

/-- The sum of two quasi-primary fields of the same weights is quasi-primary of those weights. -/
theorem add {ρ : Representation ℂ SL(2, ℂ) V} {φ ψ : ℂ → V} {h hbar : ℝ}
    (hφ : IsQuasiPrimary ρ φ h hbar) (hψ : IsQuasiPrimary ρ ψ h hbar) :
    IsQuasiPrimary ρ (fun z => φ z + ψ z) h hbar :=
  ⟨hφ.1, fun g z hz => by rw [map_add, hφ.2 g z hz, hψ.2 g z hz, smul_add]⟩

end Properties

end CFT.Sanity

/-!
# Tests for conformal transformations

A conformal transformation of an open set of the plane is an injective holomorphic function with
nowhere vanishing derivative, and equally an injective map whose real differential rescales the
flat metric by a positive factor and preserves the orientation (the formulation of the source).
Its differential is multiplication by the non-zero number `f'(x)`, a rotation composed with a
dilatation; it keeps angles, rescales the metric by `|f'(x)|²` and has positive determinant.
Examples: `z ↦ a z + b` with `a ≠ 0` (and only then), `z ↦ 1 / z` off the origin, `z ↦ z²` on the
right half-plane.  Excluded: `z ↦ z²` on the punctured plane (not injective), complex conjugation
(orientation reversing), the identity of a closed disc (domain not open), a stretch in one
direction.  Restrictions and composites are conformal transformations.
-/

namespace IsConformalTransformation

open Complex

variable {U V : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}

/-- The real differential of a complex differentiable function is multiplication by its
complex derivative. -/
theorem fderiv_real_apply (h : DifferentiableAt ℂ f x) (v : ℂ) :
    fderiv ℝ f x v = deriv f x * v := by
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv,
    smul_eq_mul, mul_comm]

/-- A conformal transformation is an injective holomorphic function on an open set whose
derivative vanishes nowhere, and conversely. -/
theorem iff_deriv_ne_zero :
    IsConformalTransformation U f ↔
      IsOpen U ∧ Set.InjOn f U ∧ ∀ x ∈ U, DifferentiableAt ℂ f x ∧ deriv f x ≠ 0 := by
  constructor
  · rintro ⟨hU, hinj, h⟩
    refine ⟨hU, hinj, fun x hx => ⟨(h x hx).2, fun h0 => ?_⟩⟩
    have h1 := (conformalAt_iff_isConformalMap_fderiv.mp (h x hx).1).ne_zero
    apply h1
    ext v
    rw [fderiv_real_apply (h x hx).2, h0]
    simp
  · rintro ⟨hU, hinj, h⟩
    exact ⟨hU, hinj, fun x hx => ⟨(h x hx).1.conformalAt (h x hx).2, (h x hx).1⟩⟩

/-- The differential of a conformal transformation at a point is multiplication by the
non-zero complex number `f'(x)`: a rotation composed with a dilatation. -/
theorem fderiv_apply (h : IsConformalTransformation U f) (hx : x ∈ U) (v : ℂ) :
    fderiv ℝ f x v = deriv f x * v ∧ deriv f x ≠ 0 :=
  ⟨fderiv_real_apply (h.2.2 x hx).2 v, ((iff_deriv_ne_zero.mp h).2.2 x hx).2⟩

/-- A conformal transformation rescales the flat metric by the positive function
`ρ(x) = |f'(x)|²`. -/
theorem inner_fderiv (h : IsConformalTransformation U f) (hx : x ∈ U) (u v : ℂ) :
    inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = ‖deriv f x‖ ^ 2 * inner ℝ u v ∧
      0 < ‖deriv f x‖ ^ 2 := by
  obtain ⟨-, h0⟩ := h.fderiv_apply hx 0
  refine ⟨?_, by positivity⟩
  rw [(h.fderiv_apply hx u).1, (h.fderiv_apply hx v).1, Complex.inner, Complex.inner, map_mul,
    ← Complex.normSq_eq_norm_sq]
  have key : deriv f x * v * ((starRingEnd ℂ) (deriv f x) * (starRingEnd ℂ) u) =
      (Complex.normSq (deriv f x) : ℂ) * (v * (starRingEnd ℂ) u) := by
    rw [← Complex.mul_conj]
    ring
  rw [key, Complex.re_ofReal_mul]

/-- A conformal transformation keeps every angle between tangent vectors. -/
theorem angle_fderiv (h : IsConformalTransformation U f) (hx : x ∈ U) (u v : ℂ) :
    InnerProductGeometry.angle (fderiv ℝ f x u) (fderiv ℝ f x v) =
      InnerProductGeometry.angle u v :=
  InnerProductGeometry.ConformalAt.preserves_angle (h.2.2 x hx).1.differentiableAt.hasFDerivAt
    (h.2.2 x hx).1 u v

/-- The determinant of multiplication by a complex number, as a real linear map. -/
theorem det_mul (a : ℂ) : LinearMap.det (LinearMap.mul ℝ ℂ a) = Complex.normSq a :=
  (Algebra.norm_apply ℝ a).symm.trans (by rw [Algebra.norm_complex_eq]; rfl)

/-- A conformal transformation preserves the orientation: the determinant of its real
differential is `|f'(x)|² > 0`. -/
theorem det_fderiv_pos (h : IsConformalTransformation U f) (hx : x ∈ U) :
    0 < LinearMap.det (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ) := by
  have h1 : (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ) = LinearMap.mul ℝ ℂ (deriv f x) := by
    ext v
    simp [(h.fderiv_apply hx _).1]
  rw [h1, det_mul]
  exact Complex.normSq_pos.mpr (h.fderiv_apply hx 0).2

/-- The formulation of the source: an injective map on an open set is a conformal transformation
exactly when at each point its real differential rescales the flat metric by a positive factor
and preserves the orientation. -/
theorem iff_metric :
    IsConformalTransformation U f ↔
      IsOpen U ∧ Set.InjOn f U ∧ ∀ x ∈ U,
        (∃ ρ : ℝ, 0 < ρ ∧
          ∀ u v : ℂ, inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = ρ * inner ℝ u v) ∧
        0 < LinearMap.det (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun x hx =>
      ⟨⟨_, (h.inner_fderiv hx 0 0).2, fun u v => (h.inner_fderiv hx u v).1⟩, h.det_fderiv_pos hx⟩⟩
  · rintro ⟨hU, hinj, h⟩
    refine ⟨hU, hinj, fun x hx => ?_⟩
    obtain ⟨hρ, hdet⟩ := h x hx
    have hconf : ConformalAt f x := conformalAt_iff'.mpr hρ
    refine ⟨hconf, ?_⟩
    rcases (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hconf).1 with hd | hd
    · exact hd
    · exfalso
      have e : (f ∘ starRingEnd ℂ) ∘ (conjCLE : ℂ → ℂ) = f := by
        ext z
        simp
      have h2 : HasFDerivAt ((f ∘ starRingEnd ℂ) ∘ (conjCLE : ℂ → ℂ))
          ((fderiv ℝ (f ∘ starRingEnd ℂ) (starRingEnd ℂ x)).comp (conjCLE : ℂ →L[ℝ] ℂ)) x :=
        HasFDerivAt.comp x (hd.restrictScalars ℝ).hasFDerivAt conjCLE.hasFDerivAt
      rw [e] at h2
      have h1 : (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ) =
          LinearMap.mul ℝ ℂ (deriv (f ∘ starRingEnd ℂ) (starRingEnd ℂ x)) ∘ₗ
            conjAe.toLinearEquiv.toLinearMap := by
        ext v
        simp [h2.fderiv, fderiv_real_apply hd]
      rw [h1, LinearMap.det_comp, det_mul, Complex.det_conjAe] at hdet
      have := Complex.normSq_nonneg (deriv (f ∘ starRingEnd ℂ) (starRingEnd ℂ x))
      linarith

/-- A criterion with explicit derivatives: an injective function on an open set with a
complex derivative `f' x ≠ 0` at each point `x` is a conformal transformation. -/
theorem of_hasDerivAt (hU : IsOpen U) (hinj : Set.InjOn f U) {f' : ℂ → ℂ}
    (hf : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ U, f' x ≠ 0) :
    IsConformalTransformation U f :=
  iff_deriv_ne_zero.mpr ⟨hU, hinj, fun x hx =>
    ⟨(hf x hx).differentiableAt, by rw [(hf x hx).deriv]; exact hf' x hx⟩⟩

/-- The identity is a conformal transformation of every open set. -/
theorem identity (hU : IsOpen U) : IsConformalTransformation U (fun z => z) :=
  of_hasDerivAt hU (fun _ _ _ _ h => h) (fun x _ => hasDerivAt_id x) (fun _ _ => one_ne_zero)

/-- A rotation and dilatation followed by a translation, `z ↦ a z + b` with `a ≠ 0`, is a
conformal transformation of every open set. -/
theorem affine (hU : IsOpen U) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsConformalTransformation U (fun z => a * z + b) :=
  of_hasDerivAt hU (fun _ _ _ _ h => mul_left_cancel₀ ha (add_right_cancel h))
    (fun x _ => ((hasDerivAt_id x).const_mul a).add_const b) (fun _ _ => by simpa using ha)

/-- The map `z ↦ a z + b` is a conformal transformation of the plane exactly when `a ≠ 0`. -/
theorem affine_iff (a b : ℂ) :
    IsConformalTransformation Set.univ (fun z => a * z + b) ↔ a ≠ 0 := by
  refine ⟨fun h ha => ?_, fun ha => affine isOpen_univ ha b⟩
  have h1 := h.2.1 (Set.mem_univ 0) (Set.mem_univ 1) (by simp [ha])
  exact zero_ne_one h1

/-- The inversion `z ↦ 1 / z` is a conformal transformation of the punctured plane. -/
theorem inversion : IsConformalTransformation {z : ℂ | z ≠ 0} (fun z => z⁻¹) :=
  of_hasDerivAt isOpen_ne (fun _ _ _ _ h => inv_injective h) (fun _ hx => hasDerivAt_inv hx)
    (fun _ hx => neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hx)))

/-- The map `z ↦ z²` is a conformal transformation of the right half-plane. -/
theorem sq_halfPlane : IsConformalTransformation {z : ℂ | 0 < z.re} (fun z => z ^ 2) := by
  have hne : ∀ x ∈ {z : ℂ | 0 < z.re}, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  refine of_hasDerivAt (isOpen_lt continuous_const Complex.continuous_re) ?_
    (fun x _ => hasDerivAt_pow 2 x) (fun x hx => by simpa using hne x hx)
  intro z hz w hw h
  have hz' : 0 < z.re := hz
  have hw' : 0 < w.re := hw
  have h1 : (z - w) * (z + w) = 0 := by
    have h2 : z ^ 2 = w ^ 2 := h
    linear_combination h2
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · have h3 := congrArg Complex.re h2
    rw [Complex.add_re, Complex.zero_re] at h3
    linarith

/-- The map `z ↦ z²` keeps angles at every point of the punctured plane, where it is
holomorphic, but it is not a conformal transformation there: it is not a change of coordinates,
since `1` and `-1` have the same image. -/
theorem not_sq_punctured :
    (∀ x : ℂ, x ≠ 0 → ConformalAt (fun z : ℂ => z ^ 2) x ∧
        DifferentiableAt ℂ (fun z : ℂ => z ^ 2) x) ∧
      ¬ IsConformalTransformation {z : ℂ | z ≠ 0} (fun z => z ^ 2) := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · have h1 := hasDerivAt_pow 2 x
    exact ⟨h1.differentiableAt.conformalAt (by rw [h1.deriv]; simpa using hx),
      h1.differentiableAt⟩
  · have h1 := h.2.1 (show (1 : ℂ) ≠ 0 from one_ne_zero) (show (-1 : ℂ) ≠ 0 by norm_num)
      (by norm_num)
    norm_num at h1

/-- Complex conjugation keeps all angles and is injective, but it reverses the orientation: it
is not a conformal transformation. -/
theorem not_conj :
    (∀ x : ℂ, ConformalAt (starRingEnd ℂ) x) ∧ Function.Injective (starRingEnd ℂ) ∧
      ¬ IsConformalTransformation Set.univ (starRingEnd ℂ) := by
  have hf : ∀ x : ℂ, fderiv ℝ (starRingEnd ℂ) x = (conjCLE : ℂ →L[ℝ] ℂ) := fun x =>
    conjCLE.fderiv
  refine ⟨fun x => ?_, (starRingEnd ℂ).injective, fun h => ?_⟩
  · rw [conformalAt_iff_isConformalMap_fderiv, hf]
    exact isConformalMap_conj
  · have hd := (h.2.2 0 (Set.mem_univ 0)).2
    have h1 := fderiv_real_apply hd 1
    have hI := fderiv_real_apply hd I
    rw [hf] at h1 hI
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, mul_one, conj_I] at h1 hI
    rw [← h1, one_mul] at hI
    have h2 := congrArg Complex.im hI
    norm_num at h2

/-- The identity of the closed unit disc is not a conformal transformation: the domain must be
open. -/
theorem not_closedBall :
    ¬ IsConformalTransformation (Metric.closedBall (0 : ℂ) 1) (fun z => z) := by
  intro h
  rcases isClopen_iff.mp ⟨Metric.isClosed_closedBall, h.1⟩ with h1 | h1
  · exact (Metric.nonempty_closedBall.mpr zero_le_one).ne_empty h1
  · have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := h1 ▸ Set.mem_univ _
    norm_num at h2

/-- The map `x + i y ↦ x + 2 i y`, a smooth change of coordinates that stretches one direction,
is not a conformal transformation. -/
theorem not_stretch :
    ¬ IsConformalTransformation Set.univ (fun z : ℂ => (z.re : ℂ) + 2 * z.im * I) := by
  intro h
  set L : ℂ →L[ℝ] ℂ := ofRealCLM ∘L reCLM + (2 * I) • (ofRealCLM ∘L imCLM) with hL
  have hf : (fun z : ℂ => (z.re : ℂ) + 2 * z.im * I) = ⇑L := by
    ext z
    simp [hL, mul_right_comm]
  have e1 : L 1 = 1 := by simp [hL]
  have eI : L I = 2 * I := by simp [hL]
  rw [hf] at h
  have hd := (h.2.2 0 (Set.mem_univ 0)).2
  have h1 := fderiv_real_apply hd 1
  have hI := fderiv_real_apply hd I
  rw [L.fderiv, e1, mul_one] at h1
  rw [L.fderiv, eI, ← h1, one_mul] at hI
  have h2 := congrArg Complex.im hI
  norm_num at h2

/-- A conformal transformation restricts to a conformal transformation of every smaller open
set. -/
theorem mono (h : IsConformalTransformation U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsConformalTransformation V f :=
  ⟨hV, h.2.1.mono hVU, fun x hx => h.2.2 x (hVU hx)⟩

/-- Conformal transformations compose. -/
theorem comp (hg : IsConformalTransformation V g) (hf : IsConformalTransformation U f)
    (h : Set.MapsTo f U V) : IsConformalTransformation U (g ∘ f) :=
  ⟨hf.1, hg.2.1.comp hf.2.1 h, fun x hx =>
    ⟨(hg.2.2 (f x) (h hx)).1.comp x (hf.2.2 x hx).1,
      (hg.2.2 (f x) (h hx)).2.comp x (hf.2.2 x hx).2⟩⟩

/-- Whether `f` is a conformal transformation of `U` depends only on the values of `f` on
`U`. -/
theorem congr (h : IsConformalTransformation U f) (hfg : Set.EqOn g f U) :
    IsConformalTransformation U g :=
  ⟨h.1, h.2.1.congr hfg.symm, fun x hx =>
    ⟨(h.2.2 x hx).1.congr hx h.1 hfg,
      (h.2.2 x hx).2.congr_of_eventuallyEq (hfg.eventuallyEq_of_mem (h.1.mem_nhds hx))⟩⟩

end IsConformalTransformation

/-!
# Tests for the map from the cylinder to the plane

The map `w = σ + iτ ↦ z = e^{-iw} = e^{τ - iσ}` of radial quantization: `|z| = e^τ`, the period `2π`
of `σ` and no other identification, the image `ℂ \ {0}`, circles of constant time, the limits
`τ → ∓∞`, and three values fixing the orientation and the direction of time.
-/

namespace CFT.CylinderSanity

open Complex Filter Topology

/-- In the coordinates `w = σ + iτ`, the map is `z = e^{τ - iσ}`. -/
theorem cylinderToPlane_apply (σ τ : ℝ) :
    cylinderToPlane (σ + I * τ) = exp (τ - I * σ) := by
  unfold cylinderToPlane
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- `|z| = e^τ`: the modulus of `z` is the exponential of the Euclidean time `τ = Im w`. -/
theorem norm_cylinderToPlane (w : ℂ) : ‖cylinderToPlane w‖ = Real.exp w.im := by
  unfold cylinderToPlane
  rw [norm_exp]
  congr 1
  simp

/-- The Euclidean time is recovered from `z` as `log |z|`. -/
theorem radialTime_cylinderToPlane (w : ℂ) : radialTime (cylinderToPlane w) = w.im := by
  unfold radialTime
  rw [norm_cylinderToPlane, Real.log_exp]

/-- The spatial coordinate has period `2π`: `σ ∼ σ + 2π`. -/
theorem cylinderToPlane_add_two_pi (w : ℂ) :
    cylinderToPlane (w + 2 * Real.pi) = cylinderToPlane w := by
  unfold cylinderToPlane
  rw [mul_add, exp_add]
  have h : exp (-I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [show -I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * I) by ring, exp_neg, exp_two_pi_mul_I,
      inv_one]
  rw [h, mul_one]

/-- Two points of the `w`-plane have the same image exactly when they differ by a multiple of the
period `2π`: the map identifies the cylinder `S¹ × ℝ` (and nothing more) with its image. -/
theorem cylinderToPlane_eq_iff (w w' : ℂ) :
    cylinderToPlane w = cylinderToPlane w' ↔ ∃ n : ℤ, w' = w + n * (2 * Real.pi) := by
  unfold cylinderToPlane
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : I * (-I * w) = I * (-I * w' + n * (2 * Real.pi * I)) := congrArg (I * ·) hn
    have hI : I * I = -1 := I_mul_I
    linear_combination (-1 : ℂ) * h + (w' - w - 2 * n * Real.pi) * hI
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- The image is the punctured plane `ℂ \ {0}`. -/
theorem range_cylinderToPlane : Set.range cylinderToPlane = {z : ℂ | z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact exp_ne_zero _
  · intro hz
    refine ⟨I * log z, ?_⟩
    unfold cylinderToPlane
    rw [show -I * (I * log z) = -(I * I) * log z by ring, I_mul_I, neg_neg, one_mul, exp_log hz]

/-- Circles of constant time `τ` go onto the circles `|z| = e^τ`. -/
theorem image_time_slice (τ : ℝ) :
    cylinderToPlane '' {w : ℂ | w.im = τ} = Metric.sphere (0 : ℂ) (Real.exp τ) := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_cylinderToPlane, show w.im = τ from hw]
  · intro hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      exact (Real.exp_pos τ).ne hz
    obtain ⟨w, rfl⟩ : z ∈ Set.range cylinderToPlane := by
      rw [range_cylinderToPlane]
      exact hz0
    refine ⟨w, ?_, rfl⟩
    rw [norm_cylinderToPlane] at hz
    exact Real.exp_injective hz

/-- The infinite past `τ → -∞` corresponds to `z = 0`. -/
theorem tendsto_cylinderToPlane_atBot (σ : ℝ) :
    Tendsto (fun τ : ℝ => cylinderToPlane (σ + I * τ)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun τ : ℝ => ‖cylinderToPlane (σ + I * τ)‖) = Real.exp := by
    funext τ
    rw [norm_cylinderToPlane]
    congr 1
    simp
  rw [h]
  exact Real.tendsto_exp_atBot

/-- The infinite future `τ → +∞` corresponds to `z = ∞`: `|z| → ∞`. -/
theorem tendsto_norm_cylinderToPlane_atTop (σ : ℝ) :
    Tendsto (fun τ : ℝ => ‖cylinderToPlane (σ + I * τ)‖) atTop atTop := by
  have h : (fun τ : ℝ => ‖cylinderToPlane (σ + I * τ)‖) = Real.exp := by
    funext τ
    rw [norm_cylinderToPlane]
    congr 1
    simp
  rw [h]
  exact Real.tendsto_exp_atTop

/-- Values: the origin of the cylinder goes to `z = 1`; a quarter turn `σ = π/2` at time `0` goes
to `z = -i` (the orientation `z = e^{-iσ}`, not `e^{iσ}`); time `τ = 1` at `σ = 0` goes to `z = e`
(later times lie farther out, not nearer to the origin). -/
theorem cylinderToPlane_values :
    cylinderToPlane 0 = 1 ∧ cylinderToPlane (Real.pi / 2) = -I ∧
      cylinderToPlane I = Real.exp 1 := by
  unfold cylinderToPlane
  refine ⟨by rw [mul_zero, exp_zero], ?_, ?_⟩
  · rw [show -I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * I) by ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  · rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], ofReal_exp, ofReal_one]

section General

variable {Φ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : RadialQuantization Φ H)

/-- The empty correlation function is `⟨0|0⟩ = 1`. -/
theorem radialQuantization_corr_nil : R.corr [] = 1 := by
  rw [R.corr_eq [] (by simp) List.Pairwise.nil]
  simp [inner_self_eq_norm_sq_to_K, R.norm_vacuum]

/-- The two-point function in both orders of the arguments: for `|w| < |z|` the operator at `z`
stands to the left and the operator at `w` acts first on the vacuum. -/
theorem radialQuantization_corr_pair (a b : Φ) {z w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < ‖z‖) :
    R.corr [(a, z), (b, w)] = inner ℂ R.vacuum (R.op a z (R.op b w R.vacuum)) ∧
      R.corr [(b, w), (a, z)] = inner ℂ R.vacuum (R.op a z (R.op b w R.vacuum)) := by
  have hz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg w).trans_lt h)
  have ht : radialTime w < radialTime z := Real.log_lt_log (norm_pos_iff.2 hw) h
  constructor
  · rw [R.corr_eq _ (by simp [hz, hw]) (by simp [ht.ne']),
      List.mergeSort_of_pairwise (List.pairwise_pair.2 (by simpa using ht.le))]
    simp
  · rw [R.corr_eq _ (by simp [hz, hw]) (by simp [ht.ne])]
    simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, not_le.2 ht]

/-- The Hilbert space of a radial quantization is the completion of its state space: there the
vacuum is still a unit vector and the correlation functions are still the radially ordered vacuum
expectation values, the operators being applied on the dense subspace `H`. -/
theorem radialQuantization_completion (l : List (Φ × ℂ)) (h₀ : ∀ p ∈ l, p.2 ≠ 0)
    (h : l.Pairwise fun p q => radialTime p.2 ≠ radialTime q.2) :
    CompleteSpace (UniformSpace.Completion H) ∧
      ‖(R.vacuum : UniformSpace.Completion H)‖ = 1 ∧
      R.corr l = inner ℂ (R.vacuum : UniformSpace.Completion H)
        ((((l.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
          fun p => R.op p.1 p.2).prod R.vacuum : H) : UniformSpace.Completion H) :=
  ⟨inferInstance, (UniformSpace.Completion.norm_coe R.vacuum).trans R.norm_vacuum,
    (R.corr_eq l h₀ h).trans (UniformSpace.Completion.inner_coe _ _).symm⟩

/-- Not every family of correlation functions is radially quantized: the zero family is not. -/
theorem radialQuantization_corr_ne_zero : R.corr ≠ fun _ => 0 := fun h => by
  simpa [h] using (radialQuantization_corr_nil R).symm

end General

section Qubit

/-- On the two-dimensional state space the empty correlation function is `1`. -/
theorem radialQuantization_qubit_corr_nil
    (R : RadialQuantization Bool (EuclideanSpace ℂ (Fin 2))) : R.corr [] = 1 :=
  radialQuantization_corr_nil R

/-- On the two-dimensional state space the operator at the point of modulus `2` stands to the
left of the operator at the point of modulus `1`. -/
theorem radialQuantization_qubit_corr_pair
    (R : RadialQuantization Bool (EuclideanSpace ℂ (Fin 2))) :
    R.corr [(false, 2), (true, 1)] = inner ℂ R.vacuum (R.op false 2 (R.op true 1 R.vacuum)) :=
  (radialQuantization_corr_pair R false true one_ne_zero (by simp)).1

end Qubit

section TwoLevel

open TwoLevelSystem

/-- The fields of the two-level system `ℂ²`: `ψ(z) = z a` for `false` and `ψ†(z) = z⁻¹ a†` for
`true`, with the lowering and raising operators `a`, `a†`. -/
noncomputable def twoLevelField (b : Bool) (z : ℂ) : Module.End ℂ Space :=
  bif b then z⁻¹ • raise else z • lower

/-- The two-level system `ℂ²` in radial quantization: the vacuum is `e₀`, the fields are
`ψ(z) = z a` and `ψ†(z) = z⁻¹ a†`, and the correlation functions are their radially ordered
vacuum expectation values. -/
noncomputable def twoLevel : RadialQuantization Bool Space where
  vacuum := ground
  norm_vacuum := norm_ground
  op := twoLevelField
  corr l := inner ℂ ground (((l.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
    fun p => twoLevelField p.1 p.2).prod ground)
  corr_eq _ _ _ := rfl

/-- The two-level system on the cylinder, `ψ` at the later time: for `Im w₂ < Im w₁` the
two-point function `⟨ψ(z₁) ψ†(z₂)⟩` at the points `zᵢ = e^{-iwᵢ}` of the plane is
`z₁ / z₂ = e^{-i(w₁ - w₂)}`, a function of the difference of the cylinder coordinates. -/
theorem twoLevel_corr_cylinderToPlane {w₁ w₂ : ℂ} (h : w₂.im < w₁.im) :
    twoLevel.corr [(false, cylinderToPlane w₁), (true, cylinderToPlane w₂)] =
      cylinderToPlane (w₁ - w₂) := by
  have hs : [((false, cylinderToPlane w₁) : Bool × ℂ), (true, cylinderToPlane w₂)].mergeSort
      (fun p q => decide (radialTime q.2 ≤ radialTime p.2)) =
      [(false, cylinderToPlane w₁), (true, cylinderToPlane w₂)] :=
    List.mergeSort_of_pairwise (List.pairwise_pair.2 (by
      simpa [radialTime_cylinderToPlane] using h.le))
  change inner ℂ ground ((([((false, cylinderToPlane w₁) : Bool × ℂ),
    (true, cylinderToPlane w₂)].mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
    fun p => twoLevelField p.1 p.2).prod ground) = _
  rw [hs]
  simp [twoLevelField, inner_smul_right, cylinderToPlane, ← Complex.exp_neg, ← Complex.exp_add]
  ring_nf

/-- The two-level system on the cylinder, `ψ` at the earlier time: for `Im w₁ < Im w₂` the
operator `ψ(z₁)` acts first and kills the vacuum, so the two-point function vanishes. Time
ordering on the cylinder is ordering by `τ = Im w`. -/
theorem twoLevel_corr_cylinderToPlane_of_lt {w₁ w₂ : ℂ} (h : w₁.im < w₂.im) :
    twoLevel.corr [(false, cylinderToPlane w₁), (true, cylinderToPlane w₂)] = 0 := by
  have hs : [((false, cylinderToPlane w₁) : Bool × ℂ), (true, cylinderToPlane w₂)].mergeSort
      (fun p q => decide (radialTime q.2 ≤ radialTime p.2)) =
      [(true, cylinderToPlane w₂), (false, cylinderToPlane w₁)] := by
    simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, radialTime_cylinderToPlane,
      not_le.2 h]
  change inner ℂ ground ((([((false, cylinderToPlane w₁) : Bool × ℂ),
    (true, cylinderToPlane w₂)].mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
    fun p => twoLevelField p.1 p.2).prod ground) = _
  rw [hs]
  simp [twoLevelField]

end TwoLevel

end CFT.CylinderSanity
