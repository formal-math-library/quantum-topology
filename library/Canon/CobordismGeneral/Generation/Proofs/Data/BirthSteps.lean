import Canon.CobordismGeneral.Generation.Proofs.Data.BirthJets
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps

/-!
# The jets of births on the lines of data are allowed for small second derivatives

A positive multiple of the Hessian keeps the conditions of a step of births, so a large multiple
of the form makes a given second derivative small.  Along the axis only the sign of the cubic
coefficient counts.

## Main results

* `CobordismGeneral.CriticalData.IsAllowed.smul_hessian`, `IsBirthSlope.smul_hessian`.
* `CobordismGeneral.Generation.birthStep_birthJet_smul`: large forms.
* `CobordismGeneral.Generation.continuous_birthJet`: the jets vary continuously with the data.
-/

open Set Matrix Filter
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.CriticalData

open Generation (Coord)

variable {n j k : ℕ} {r : ℝ}

section

variable {J : CriticalData n}

/-- A splitting is one for a positive multiple of the Hessian. -/
theorem IsSplitting.smul_hessian {P : Coord n →ₗ[ℝ] Coord n} (h : J.IsSplitting k P) (hr : 0 < r) :
    IsSplitting { J with hessian := r • J.hessian } k P where
  idempotent := h.idempotent
  symm := h.symm
  finrank_range := h.finrank_range
  orth u w := by simp [(h.orth u w).1, (h.orth u w).2]
  neg u hu := by simpa using mul_neg_of_pos_of_neg hr (h.neg u hu)

/-- Allowed points stay allowed when the Hessian is multiplied by a positive number. -/
theorem IsAllowed.smul_hessian (h : J.IsAllowed k) (hr : 0 < r) :
    IsAllowed { J with hessian := r • J.hessian } k := by
  rcases h with ⟨i, hi, hle, P, hP, hpos, hlin⟩ |
    ⟨i, hi, hlt, P, v, z, hP, hPv, hv, hker, hpos, hlin, hc, hzero, hone, hcub⟩
  · exact Or.inl ⟨i, hi, hle, P, hP.smul_hessian hr,
      fun u hu hu0 ↦ by simpa using mul_pos hr (hpos u hu hu0), hlin⟩
  · exact Or.inr ⟨i, hi, hlt, P, v, z, hP.smul_hessian hr, hPv, hv, fun w ↦ by simp [hker w],
      fun u hu hud hu0 ↦ by simpa using mul_pos hr (hpos u hu hud hu0), hlin, hc, hzero, hone,
      hcub⟩

/-- A negative projection of a positive multiple of the Hessian is one of the Hessian. -/
theorem isNegativeProjection_of_smul {P : Matrix (Fin n) (Fin n) ℝ} (hr : 0 < r)
    (h : IsNegativeProjection ({ J with hessian := r • J.hessian } : CriticalData n).hessianMatrix
      k P) : IsNegativeProjection J.hessianMatrix k P := by
  have e : ({ J with hessian := r • J.hessian } : CriticalData n).hessianMatrix =
      r • J.hessianMatrix := by
    ext a b
    simp [hessianMatrix]
  rw [e] at h
  refine ⟨h.transpose_eq, h.mul_self, ?_, h.trace_eq, fun v ↦ ?_, fun v ↦ ?_⟩
  · have := h.commute
    rw [Matrix.smul_mul, Matrix.mul_smul] at this
    exact smul_right_injective _ hr.ne' this
  · have := h.nonpos v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right this hr
  · have := h.nonneg v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this hr

end

variable {J : CriticalData (n + 1)}

/-- The slope condition of births stays when the Hessian is multiplied by a positive number. -/
theorem IsBirthSlope.smul_hessian (h : J.IsBirthSlope j) (hr : 0 < r) :
    IsBirthSlope { J with hessian := r • J.hessian } j := by
  intro hj hn P v hP hPv hv hker
  obtain ⟨h₁, h₂⟩ := h hj hn P v (isNegativeProjection_of_smul hr hP) hPv hv fun w ↦ by
    simpa [hr.ne'] using hker w
  refine ⟨fun u hu hneg ht ↦ h₁ u hu ?_ ht, h₂⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hneg
  exact nonpos_of_mul_nonpos_right hneg hr

/-- The condition along the axis stays when the Hessian is multiplied by a positive number. -/
theorem IsAxisSlope.smul_hessian (h : J.IsAxisSlope j) (hr : 0 < r) :
    IsAxisSlope j { J with hessian := r • J.hessian } := by
  intro hj hn P v hP hPv hv hker
  obtain ⟨h₁, h₂⟩ := h hj hn P v (isNegativeProjection_of_smul hr hP) hPv hv fun w ↦ by
    simpa [hr.ne'] using hker w
  refine ⟨fun u hu hneg ht hor ↦ h₁ u hu ?_ ht hor, h₂⟩
  simp only [Pi.smul_apply, smul_eq_mul] at hneg
  exact nonpos_of_mul_nonpos_right hneg hr

/-- The condition along the axis reads only the sign of the cubic term. -/
theorem IsAxisSlope.smul_cubic (h : J.IsAxisSlope j) (hr : 0 < r) :
    IsAxisSlope j { J with cubic := r • J.cubic } := by
  intro hj hn P v hP hPv hv hker
  obtain ⟨h₁, h₂⟩ := h hj hn P v hP hPv hv hker
  refine ⟨fun u hu hneg ht hor ↦ ?_, by simpa [mul_left_comm] using mul_pos hr h₂⟩
  have hb : 0 < J.birthPairing hj P v u := h₁ u hu hneg ht hor
  change 0 < birthPairing { J with cubic := r • J.cubic } hj P v u
  simp only [birthPairing, Pi.smul_apply, smul_eq_mul] at hb ⊢
  rcases hor with he | ⟨-, hrows⟩
  · replace he : J.slope u (Generation.rowDir (Fin.last j)) = 0 := he
    rw [he, zero_mul, add_zero] at hb ⊢
    exact hb
  · replace hrows : ∀ i : Fin j, P *ᵥ J.label (i.castLE (hj.trans n.le_succ)) ⬝ᵥ u = 0 := hrows
    simp only [hrows, mul_zero, Finset.sum_const_zero, zero_add] at hb ⊢
    rw [mul_left_comm _ r, mul_left_comm _ r]
    exact mul_pos hr hb

end CobordismGeneral.CriticalData

namespace CobordismGeneral.Generation

open CriticalData

variable {n j : ℕ} {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}
  {T : Coord (n + 1) →L[ℝ] Coord n} {L : Fin (n + 1) → Coord (n + 1)} {c d : ℝ}

/-- The jet of a multiple of the form is that of the form at the quotient of the second
derivative, with the Hessian multiplied. -/
theorem ofJet_birthJet_smul {r : ℝ} (hr : r ≠ 0) :
    ofJet (birthJet (r • H) T L c d) =
      { ofJet (birthJet H T L (c / r) d) with
        hessian := r • (ofJet (birthJet H T L (c / r) d)).hessian } := by
  simp only [ofJet, birthJet, CriticalData.mk.injEq, and_true]
  funext u w
  simp [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr]

/-- **Large forms make second derivatives small.** -/
theorem birthStep_birthJet_smul {r : ℝ} (hr : 0 < r)
    (h : (ofJet (birthJet H T L (c / r) d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L (c / r) d)).IsBirthSlope j) :
    (ofJet (birthJet (r • H) T L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet (r • H) T L c d)).IsBirthSlope j := by
  rw [ofJet_birthJet_smul hr.ne']
  exact ⟨h.1.smul_hessian hr, h.2.smul_hessian hr⟩

/-- Large forms make second derivatives small also for the condition along the axis. -/
theorem axisStep_birthJet_smul {r : ℝ} (hr : 0 < r)
    (h : (ofJet (birthJet H T L (c / r) d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet H T L (c / r) d)).IsAxisSlope j) :
    (ofJet (birthJet (r • H) T L c d)).IsAllowed (j + 1) ∧
      (ofJet (birthJet (r • H) T L c d)).IsAxisSlope j := by
  rw [ofJet_birthJet_smul hr.ne']
  exact ⟨h.1.smul_hessian hr, h.2.smul_hessian hr⟩

/-- The jets of data vary continuously with them. -/
theorem continuous_birthJet :
    Continuous fun z : (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ×
      (Coord (n + 1) →L[ℝ] Coord n) × (Fin (n + 1) → Coord (n + 1)) × ℝ × ℝ ↦
        birthJet z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have hπ : Continuous fun z : (Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) ×
      (Coord (n + 1) →L[ℝ] Coord n) × (Fin (n + 1) → Coord (n + 1)) × ℝ × ℝ ↦
        birthAxis z.2.1 := by
    unfold birthAxis
    fun_prop
  refine (continuous_fst.add ((continuous_snd.snd.snd.fst).smul ?_)).prodMk
    ((continuous_snd.snd.snd.snd.smul ?_).prodMk
      ((Continuous.clm_comp continuous_const continuous_snd.fst).prodMk continuous_snd.snd.fst))
  · exact continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun w ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
      fun_prop
  · exact continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun w ↦
      continuous_clm_apply.2 fun x ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
      fun_prop

end CobordismGeneral.Generation
