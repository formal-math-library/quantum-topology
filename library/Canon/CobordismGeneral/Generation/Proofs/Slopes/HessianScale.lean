import Canon.CobordismGeneral.Generation.Proofs.Slopes.Axis

/-!
# Multiples of the Hessian

The conditions of the steps read the Hessian through the signs of its values, so they pass to data
with a positive multiple of the Hessian, the same cubic term and labels, and the same rows.

## Main results

* `CobordismGeneral.CriticalData.IsAllowed.of_smul_hessian`,
  `IsBirthSlope.of_smul_hessian`, `IsAxisSlope.of_smul_hessian`.
-/

open Matrix Set CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.CriticalData

variable {n j k : ℕ} {c : ℝ}

section Classes

variable {J J' : CriticalData n} (hc : 0 < c) (hH : ∀ u w, J'.hessian u w = c * J.hessian u w)
  (hl : J'.label = J.label)
include hc hH

/-- A splitting of a Hessian splits its positive multiples. -/
theorem IsSplitting.of_smul_hessian {P : Coord n →ₗ[ℝ] Coord n} (h : J.IsSplitting k P) :
    J'.IsSplitting k P where
  idempotent := h.idempotent
  symm := h.symm
  finrank_range := h.finrank_range
  orth u w := by simp only [hH, (h.orth u w).1, (h.orth u w).2, mul_zero, and_self]
  neg u hu := (hH _ _).trans_lt (mul_neg_of_pos_of_neg hc (h.neg u hu))

/-- The negative projections of a Hessian are those of its positive multiples. -/
theorem isNegativeProjection_of_smul_hessian {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsNegativeProjection J'.hessianMatrix k P) :
    IsNegativeProjection J.hessianMatrix k P := by
  have e : J'.hessianMatrix = c • J.hessianMatrix := by
    ext i i'
    simp [hessianMatrix, hH]
  rw [e] at h
  refine ⟨h.transpose_eq, h.mul_self, smul_right_injective _ hc.ne' ?_, h.trace_eq, fun v ↦ ?_,
    fun v ↦ ?_⟩
  · simpa only [Matrix.smul_mul, Matrix.mul_smul] using h.commute
  · have := h.nonpos v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right this hc
  · have := h.nonneg v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this hc

include hl

/-- The allowed data keep a positive multiple of their Hessian allowed. -/
theorem IsAllowed.of_smul_hessian (hC : J'.cubic = J.cubic) (h : J.IsAllowed k) :
    J'.IsAllowed k := by
  refine h.imp (fun ⟨i, hi, hk, P, hP, hpos, hlin⟩ ↦ ⟨i, hi, hk, P, hP.of_smul_hessian hc hH,
    fun u hu hu₀ ↦ (hH u u).symm ▸ mul_pos hc (hpos u hu hu₀), hl ▸ hlin⟩)
    fun ⟨i, hi, hk, P, v, z, hP, hPv, hv, hker, hpos, hlin, hz, hzero, hone, hcub⟩ ↦
      ⟨i, hi, hk, P, v, z, hP.of_smul_hessian hc hH, hPv, hv, fun w ↦ by rw [hH, hker w, mul_zero],
        fun u h₁ h₂ h₃ ↦ (hH u u).symm ▸ mul_pos hc (hpos u h₁ h₂ h₃), hl ▸ hlin, hz, hl ▸ hzero,
        hl ▸ hone, hC ▸ hcub⟩

end Classes

section Slopes

variable {J J' : CriticalData (n + 1)} (hc : 0 < c)
  (hH : ∀ u w, J'.hessian u w = c * J.hessian u w) (hl : J'.label = J.label)
  (hC : J'.cubic = J.cubic)
  (hS : ∀ u (i : Fin (j + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i))
include hc hH hl hC hS

omit hc hH in
/-- The pairing of a birth reads no Hessian. -/
private theorem birthPairing_eq (h : j ≤ n) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v u : Coord (n + 1)) : J'.birthPairing h P v u = J.birthPairing h P v u := by
  simp only [birthPairing, hS, hl, hC]

/-- The slope condition of a birth keeps positive multiples of the Hessian. -/
theorem IsBirthSlope.of_smul_hessian (hJ : J.IsBirthSlope j) : J'.IsBirthSlope j := by
  intro h hn P v hP hv h₁ hker
  have hker' : ∀ w, J.hessian v w = 0 := fun w ↦
    (mul_eq_zero.1 ((hH v w).symm.trans (hker w))).resolve_left hc.ne'
  obtain ⟨h₂, h₃⟩ := hJ h hn P v (isNegativeProjection_of_smul_hessian hc hH hP) hv h₁ hker'
  refine ⟨fun u hu hneg ht ↦ ?_, by rwa [hS, hC]⟩
  rw [hH] at hneg
  rw [birthPairing_eq hl hC hS]
  exact h₂ u hu (nonpos_of_mul_nonpos_right hneg hc) (by simpa only [IsTimed, hl] using ht)

/-- The condition along the axis keeps positive multiples of the Hessian. -/
theorem IsAxisSlope.of_smul_hessian (hJ : J.IsAxisSlope j) : J'.IsAxisSlope j := by
  intro h hn P v hP hv h₁ hker
  have hker' : ∀ w, J.hessian v w = 0 := fun w ↦
    (mul_eq_zero.1 ((hH v w).symm.trans (hker w))).resolve_left hc.ne'
  obtain ⟨h₂, h₃⟩ := hJ h hn P v (isNegativeProjection_of_smul_hessian hc hH hP) hv h₁ hker'
  refine ⟨fun u hu hneg ht hor ↦ ?_, by rwa [hS, hC]⟩
  rw [hH] at hneg
  rw [birthPairing_eq hl hC hS]
  simp only [hS, hl] at hor
  exact h₂ u hu (nonpos_of_mul_nonpos_right hneg hc) (by simpa only [IsTimed, hl] using ht) hor

end Slopes

end CobordismGeneral.CriticalData
