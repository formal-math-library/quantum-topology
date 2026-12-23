/-
The cross-ratio of four points as the multiplier of a Möbius transformation.
-/
import Canon.Lemmas.Checks.IdealTetrahedra

/-!
# The cross-ratio as a multiplier

The Möbius transformations that fix two distinct points of `ℂ ∪ {∞}` form a copy of `ℂˣ`: moved to
`0` and `∞`, they are the multiplications by non-zero numbers.  The one that takes a third point to
a fourth is the multiplication by the cross-ratio of the four points, which is thus attached to the
edge between the first two vertices of an ideal tetrahedron.

## Main results

* `ChecksMultiplier.exists_smul_zero_infty`: two distinct points can be moved to `0` and `∞`.
* `ChecksMultiplier.smul_eq_shape_mul`: after this the last vertex is the shape times the third.
* `ChecksMultiplier.exists_multiplier`: the transformations that fix the first two vertices, and
  the one that takes the third to the fourth.
-/

namespace ChecksMultiplier

open PreBloch

open scoped OnePoint

variable [DecidableEq ℂ]

/-- A Möbius transformation that fixes `0` and `∞` is the multiplication by a number. -/
theorem exists_mul_of_fix {k : GL (Fin 2) ℂ}
    (k₀ : k • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) (k₁ : k • (∞ : OnePoint ℂ) = ∞) :
    ∃ u : ℂˣ, ∀ w : ℂ, k • (w : OnePoint ℂ) = ((u * w : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_self_iff] at k₁
  have hdet : k 0 0 * k 1 1 ≠ 0 := by
    have := k.det_ne_zero
    rwa [Matrix.det_fin_two, k₁, mul_zero, sub_zero] at this
  have h1 := right_ne_zero_of_mul hdet
  rw [OnePoint.smul_some_eq_ite, k₁, zero_mul, zero_add, if_neg h1, mul_zero, zero_add] at k₀
  have h01 : k 0 1 = 0 := by
    simpa [h1] using OnePoint.coe_injective k₀
  refine ⟨Units.mk0 (k 0 0 / k 1 1) (div_ne_zero (left_ne_zero_of_mul hdet) h1), fun w => ?_⟩
  rw [OnePoint.smul_some_eq_ite, k₁, zero_mul, zero_add, if_neg h1, h01, add_zero, Units.val_mk0,
    div_mul_eq_mul_div]

/-- Two distinct points can be moved to `0` and `∞`. -/
theorem exists_smul_zero_infty {a b : OnePoint ℂ} (h : a ≠ b) :
    ∃ g : GL (Fin 2) ℂ, g • a = ((0 : ℂ) : OnePoint ℂ) ∧ g • b = ∞ := by
  have hd : PreBloch.det a b ≠ 0 := fun e => h ((det_eq_zero_iff a b).1 e)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(coord a).2, -(coord a).1; (coord b).2, -(coord b).1] ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simpa [PreBloch.det, sub_eq_add_neg, add_comm, mul_comm] using hd
  · induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
      simp_all [coord, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, ← sub_eq_add_neg, sub_eq_zero]
  · induction b using OnePoint.rec <;>
      simp [coord, OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- If a Möbius transformation takes the first two vertices to `0` and `∞`, then it takes the last
one to the shape times the image of the third. -/
theorem smul_eq_shape_mul {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    {g : GL (Fin 2) ℂ} (g₀ : g • v 0 = ((0 : ℂ) : OnePoint ℂ)) (g₁ : g • v 1 = ∞) :
    ∃ w : ℂ, w ≠ 0 ∧ g • v 2 = (w : OnePoint ℂ) ∧
      g • v 3 = (((shape v hv).1 * w : ℂ) : OnePoint ℂ) := by
  have ne : ∀ i j, i ≠ j → g • v i ≠ g • v j := fun i j hij h => hij (hv (smul_left_cancel g h))
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (g₁ ▸ ne 2 1 (by decide))
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 (g₁ ▸ ne 3 1 (by decide))
  have a0 : a ≠ 0 := fun h => ne 2 0 (by decide) (by rw [g₀, ← ha, h])
  refine ⟨a, a0, ha.symm, ?_⟩
  have e : (shape v hv).1 = b / a := by
    show crossRatio (v 0) (v 1) (v 2) (v 3) = b / a
    rw [← Checks.IdealTetrahedra.crossRatio_smul g, g₀, g₁, ← ha, ← hb]
    simp [crossRatio, det, coord]
  rw [e, div_mul_cancel₀ b a0, hb]

/-- Let `g` take the first two of four distinct points to `0` and `∞`. A Möbius transformation
that fixes these two points is, in the coordinate `g`, the multiplication by a number, every
non-zero number occurs, and the transformation takes the third point to the fourth exactly when
this number is the shape of the four points. -/
theorem exists_multiplier {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    {g : GL (Fin 2) ℂ} (g₀ : g • v 0 = ((0 : ℂ) : OnePoint ℂ)) (g₁ : g • v 1 = ∞) :
    (∀ h : GL (Fin 2) ℂ, h • v 0 = v 0 → h • v 1 = v 1 → ∃ u : ℂˣ,
      (∀ w : ℂ, (g * h * g⁻¹) • (w : OnePoint ℂ) = ((u * w : ℂ) : OnePoint ℂ)) ∧
        (h • v 2 = v 3 ↔ (u : ℂ) = (shape v hv).1)) ∧
      ∀ u : ℂˣ, ∃ h : GL (Fin 2) ℂ, h • v 0 = v 0 ∧ h • v 1 = v 1 ∧
        ∀ w : ℂ, (g * h * g⁻¹) • (w : OnePoint ℂ) = ((u * w : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, a0, h₂, h₃⟩ := smul_eq_shape_mul hv g₀ g₁
  have i₀ : g⁻¹ • ((0 : ℂ) : OnePoint ℂ) = v 0 := by rw [← g₀, inv_smul_smul]
  have i₁ : g⁻¹ • (∞ : OnePoint ℂ) = v 1 := by rw [← g₁, inv_smul_smul]
  refine ⟨fun h f₀ f₁ => ?_, fun u => ?_⟩
  · obtain ⟨u, hu⟩ := exists_mul_of_fix (k := g * h * g⁻¹)
      (by rw [mul_smul, mul_smul, i₀, f₀, g₀]) (by rw [mul_smul, mul_smul, i₁, f₁, g₁])
    refine ⟨u, hu, ?_⟩
    have := hu a
    rw [← h₂, mul_smul, inv_smul_smul, mul_smul] at this
    rw [← smul_left_cancel_iff g, this, h₃]
    exact ⟨fun e => mul_right_cancel₀ a0 (OnePoint.coe_injective e), fun e => by rw [e]⟩
  · let k : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : ℂ), 0; 0, 1]
      (by simp [Matrix.det_fin_two])
    have k10 : k 1 0 = 0 := rfl
    have k11 : k 1 1 = 1 := rfl
    have k01 : k 0 1 = 0 := rfl
    have k00 : k 0 0 = u := rfl
    have hk : ∀ w : ℂ, k • (w : OnePoint ℂ) = ((u * w : ℂ) : OnePoint ℂ) := fun w => by
      rw [OnePoint.smul_some_eq_ite, k10, k11, k01, k00]
      simp
    refine ⟨g⁻¹ * k * g, ?_, ?_, fun w => ?_⟩
    · rw [mul_smul, mul_smul, g₀, hk, mul_zero, i₀]
    · rw [mul_smul, mul_smul, g₁, OnePoint.smul_infty_eq_self_iff.2 k10, i₁]
    · rw [← hk w]
      congr 1
      group

end ChecksMultiplier
