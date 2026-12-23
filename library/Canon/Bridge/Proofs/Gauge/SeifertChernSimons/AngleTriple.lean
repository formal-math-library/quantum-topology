import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.OuterGauge
import Canon.Lemmas.SU2Rep.SU2

/-!
# Three rotations with given angles that compose

If the cosines `c` of three angles satisfy `∑ c ^ 2 < 1 + 2 ∏ c` then rotations by two of the
angles about suitable axes compose to a rotation by the third.

## Main results

* `Gauge.exists_conjRotation_triple`.
-/

noncomputable section

open Matrix

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Gauge

/-- An element of `SU(2)` is a rotation by any angle with the cosine of its half trace. -/
theorem exists_eq_conjRotation (W : specialUnitaryGroup (Fin 2) ℂ) {θ : ℝ}
    (h : (W.1 0 0).re = Real.cos θ) :
    ∃ u ∈ specialUnitaryGroup (Fin 2) ℂ, (W : Matrix (Fin 2) (Fin 2) ℂ) = conjRotation u θ := by
  let R : specialUnitaryGroup (Fin 2) ℂ := ⟨diagonalRotation θ, diagonalRotation_mem θ⟩
  obtain ⟨g, hg⟩ := SU2Rep.exists_conj_eq_su2Diag W
  obtain ⟨k, hk⟩ := SU2Rep.exists_conj_eq_su2Diag R
  have he : SU2Rep.upperEigenvalue W = SU2Rep.upperEigenvalue R := by
    have : (R.1 0 0).re = (W.1 0 0).re := by simp [R, diagonalRotation, h]
    simp [SU2Rep.upperEigenvalue, this]
  have hWR : g * W * g⁻¹ = k * R * k⁻¹ := by
    rw [hg, hk]
    congr 1
  refine ⟨(g⁻¹ * k : specialUnitaryGroup (Fin 2) ℂ), (g⁻¹ * k).2, ?_⟩
  have e : W = (g⁻¹ * k) * R * (g⁻¹ * k)⁻¹ := by
    calc W = g⁻¹ * (g * W * g⁻¹) * g := by group
      _ = g⁻¹ * (k * R * k⁻¹) * g := by rw [hWR]
      _ = (g⁻¹ * k) * R * (g⁻¹ * k)⁻¹ := by group
  exact congrArg Subtype.val e

/-- **Rotations with three given angles that compose.** -/
theorem exists_conjRotation_triple {α₁ α₂ α₃ : ℝ}
    (h : Real.cos (2 * Real.pi * α₃) ^ 2 + Real.cos (2 * Real.pi * α₁) ^ 2 +
        Real.cos (2 * Real.pi * α₂) ^ 2 <
      1 + 2 * (Real.cos (2 * Real.pi * α₃) * Real.cos (2 * Real.pi * α₁) *
        Real.cos (2 * Real.pi * α₂))) :
    ∃ u₁ u₂ u₃ : Matrix (Fin 2) (Fin 2) ℂ, u₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      u₂ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ u₃ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      conjRotation u₃ (2 * Real.pi * α₃) = conjRotation u₂ (Real.pi * α₂) *
        conjRotation u₁ (2 * Real.pi * α₁) * conjRotation u₂ (Real.pi * α₂) := by
  set A := 2 * Real.pi * α₂
  set B := 2 * Real.pi * α₁
  set C := 2 * Real.pi * α₃
  set x := (Real.cos A * Real.cos B - Real.cos C) / (Real.sin A * Real.sin B)
  have hA := Real.sin_sq_add_cos_sq A
  have hB := Real.sin_sq_add_cos_sq B
  have hlt : (Real.cos A * Real.cos B - Real.cos C) ^ 2 < (Real.sin A * Real.sin B) ^ 2 := by
    nlinarith
  have hne : Real.sin A * Real.sin B ≠ 0 := fun h0 => by
    rw [h0] at hlt
    nlinarith [sq_nonneg (Real.cos A * Real.cos B - Real.cos C)]
  have hx : |x| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hne)]
    exact (sq_lt_sq.1 hlt).le
  set ψ := Real.arccos x / 2
  have hψ : Real.cos ψ ^ 2 - Real.sin ψ ^ 2 = x := by
    rw [← Real.cos_two_mul', show 2 * ψ = Real.arccos x by ring,
      Real.cos_arccos (abs_le.1 hx).1 (abs_le.1 hx).2]
  have hsum := Real.sin_sq_add_cos_sq ψ
  let u : specialUnitaryGroup (Fin 2) ℂ := SU2Rep.su2Mk (Real.cos ψ : ℂ) (-(Real.sin ψ : ℂ)) (by
    rw [Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_ofReal]
    exact_mod_cast by linarith)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := one_mem _
  let W : specialUnitaryGroup (Fin 2) ℂ :=
    ⟨_, mul_mem (mul_mem (conjRotation_mem h1 (Real.pi * α₂)) (conjRotation_mem u.2 B))
      (conjRotation_mem h1 (Real.pi * α₂))⟩
  have hA2 : Real.cos A = Real.cos (Real.pi * α₂) ^ 2 - Real.sin (Real.pi * α₂) ^ 2 ∧
      Real.sin A = 2 * Real.sin (Real.pi * α₂) * Real.cos (Real.pi * α₂) := by
    simp only [A, mul_assoc, Real.cos_two_mul', Real.sin_two_mul, and_self]
  have hW : (W.1 0 0).re = Real.cos C := by
    have hx' : x * (Real.sin A * Real.sin B) = Real.cos A * Real.cos B - Real.cos C :=
      div_mul_cancel₀ _ hne
    obtain ⟨eA, sA⟩ := hA2
    rw [← hψ, eA, sA] at hx'
    have e : u.1 = !![(Real.cos ψ : ℂ), -(Real.sin ψ : ℂ); Real.sin ψ, Real.cos ψ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, SU2Rep.su2Mk]
    simp [W, conjRotation, e, diagonalRotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.conjTranspose_apply]
    linear_combination -hx' + Real.cos B * (Real.cos (Real.pi * α₂) ^ 2 -
      Real.sin (Real.pi * α₂) ^ 2) * hsum
  obtain ⟨u₃, h₃, e₃⟩ := exists_eq_conjRotation W hW
  exact ⟨u, 1, u₃, u.2, h1, h₃, e₃.symm⟩

end Gauge

end
