import Canon.CobordismGeneral.Generation.Proofs.Models.FoldData
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions

/-!
# The slope at the points of the axis of a fold

At a point of the axis of a fold over a framing of `i + 1` vectors whose values are timed by the
rows, the data are allowed at the end of the step of index `i + 1`.  A kernel of the Hessian forces
the second derivative to vanish; then the projection on the span of the framing is the only
negative projection of that rank and its framing rows are the vectors.  When the last vector is
orthogonal to the others the kernel is its line, and the slope condition asks squares of values
to be positive.

## Main results

* `CobordismGeneral.Generation.IsFoldData.isNegativeProjection`: the projection on the span.
* `CobordismGeneral.Generation.IsFoldData.isAllowed`, `isAllowed_and_isBirthSlope`: the conditions
  of the step of births.
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.Generation.IsFoldData

variable {n i : ℕ} {B : Fin (i + 1) → Coord (n + 1)} {c : ℝ} {J : CriticalData (n + 1)}
  (h : IsFoldData B c J)
  (hcub : ∀ v, frameProjection B v = v → (∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0) →
    0 < B (Fin.last i) ⬝ᵥ v → 0 < J.cubic v)
include h

/-- A kernel vector lies in the span with zero values on the first vectors, and then the second
derivative vanishes. -/
theorem kernel {v : Coord (n + 1)} (hv : v ≠ 0) (hker : ∀ w, J.hessian v w = 0) :
    frameProjection B v = v ∧ (∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0) ∧
      B (Fin.last i) ⬝ᵥ v ≠ 0 ∧ c = 0 := by
  have hfix : frameProjection B v = v := by
    have e := hker (v - frameProjection B v)
    simp only [h.hessian_apply, dotProduct_sub_frameProjection h.indep, mul_zero, zero_add,
      Finset.sum_const_zero, sub_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      dotProduct_self_eq_zero] at e
    exact (sub_eq_zero.1 e).symm
  obtain ⟨f, hf⟩ := exists_framingSection h.indep
  have hl : ∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0 := fun a ↦ by
    have e := hker (f (Pi.single a.castSucc 1))
    simpa [h.hessian_apply, hfix, (hf _).1, Pi.single_apply, (Fin.castSucc_ne_last a).symm] using e
  have hz : B (Fin.last i) ⬝ᵥ v ≠ 0 := fun hz ↦ hv (eq_zero_of_fixed hfix hz hl)
  refine ⟨hfix, hl, hz, ?_⟩
  have e := hker (f (Pi.single (Fin.last i) 1))
  simpa [h.hessian_apply, hfix, (hf _).1, Fin.castSucc_ne_last, hz] using e

/-- At zero second derivative the projection on the span is a negative projection, with the
Hessian positive off it. -/
theorem isNegativeProjection (hreg : J.IsRegular) (hc : c = 0) :
    IsNegativeProjection J.hessianMatrix (i + 1) (projectionMatrix B) ∧
      IsPositiveOff J.hessianMatrix (projectionMatrix B) := by
  have hP : ∀ u, projectionMatrix B *ᵥ u = frameProjection B u := fun _ ↦ rfl
  have hidem := frameProjection_idempotent h.indep
  have hblock : ∀ u w, J.hessian (frameProjection B u) (w - frameProjection B w) = 0 := fun u w ↦ by
    simp [h.hessian_apply, dotProduct_sub_frameProjection h.indep, hidem u]
  have hoff : ∀ u, frameProjection B u = 0 → J.hessian u u = 2 * (u ⬝ᵥ u) := fun u hu ↦ by
    rw [h.hessian_self_of_init fun a ↦
        congrFun ((frameProjection_eq_zero_iff h.indep).1 hu) a.castSucc,
      hc, hu, sub_zero, zero_mul, zero_add]
  refine ⟨⟨transpose_projectionMatrix B, ?_, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩, fun u hu hu0 ↦ ?_⟩
  · exact Matrix.ext_iff_mulVec.2 fun u ↦ by rw [← mulVec_mulVec, hP, hP, hidem]
  · refine Matrix.ext_iff_mulVec.2 fun u ↦ dotProduct_eq _ _ fun w ↦ ?_
    have h₁ : J.hessian (frameProjection B u) w =
        J.hessian (frameProjection B u) (frameProjection B w) := by
      have e := hblock u w
      simp only [hreg.hessian_eq, mulVec_sub, dotProduct_sub] at e ⊢
      linarith
    have h₂ : J.hessian (frameProjection B w) u =
        J.hessian (frameProjection B w) (frameProjection B u) := by
      have e := hblock w u
      simp only [hreg.hessian_eq, mulVec_sub, dotProduct_sub] at e ⊢
      linarith
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP, hP, dotProduct_frameProjection, dotProduct_comm,
      ← hreg.hessian_eq, dotProduct_comm, ← hreg.hessian_eq, h.symm w, h₁, h₂]
    exact h.symm _ _
  · rw [show projectionMatrix B = LinearMap.toMatrix' (frameProjection B) from
      (LinearMap.toMatrix'_toLin' _).symm, CriticalData.trace_eq_finrank_range hidem,
      finrank_range_frameProjection h.indep]
  · rw [hP, ← hreg.hessian_eq, h.hessian_self_of_fixed (hidem u), hc, zero_mul, zero_sub,
      Left.neg_nonpos_iff]
    positivity
  · rw [hP, ← hreg.hessian_eq, hoff _ (by rw [map_sub, hidem, sub_self])]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · rw [← hreg.hessian_eq, hoff u hu]
    exact mul_pos two_pos (CriticalData.dotProduct_self_pos hu0)

include hcub

/-- **The data are allowed at the end of the step.** -/
theorem isAllowed : J.IsAllowed (i + 1) := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact Or.inl ⟨i + 1, le_rfl, h.isMorse_of_neg hc⟩
  · exact Or.inr ⟨i, i.lt_succ_self, h.isBirth hc hcub⟩
  · exact Or.inl ⟨i, i.le_succ, h.isMorse_of_pos hc⟩

/-- **The data have the conditions of the step of births.** -/
theorem isAllowed_and_isBirthSlope (hreg : J.IsRegular)
    (hslope : ∀ (a : Fin (i + 1)) u, i + 1 ≤ n + a → J.slope u (rowDir a) = B a ⬝ᵥ u)
    (horth : ∀ a : Fin i, B a.castSucc ⬝ᵥ B (Fin.last i) = 0) :
    J.IsAllowed (i + 1) ∧ J.IsBirthSlope i := by
  refine ⟨h.isAllowed hcub, fun hi hn P v hP hPv hv1 hker ↦ ?_⟩
  have hv : v ≠ 0 := fun e ↦ by simp [e] at hv1
  obtain ⟨hfix, hl, hz, hc⟩ := h.kernel hv hker
  obtain ⟨hQ, hpos⟩ := h.isNegativeProjection hreg hc
  obtain rfl : P = projectionMatrix B := hQ.eq_of_isPositiveOff hP hpos
  have hlab : ∀ (a : Fin (i + 1)) (ha : (a : ℕ) < n + 1) (u : Coord (n + 1)),
      projectionMatrix B *ᵥ J.label ⟨a, ha⟩ ⬝ᵥ u = B a ⬝ᵥ u := fun a ha u ↦ by
    change frameProjection B _ ⬝ᵥ u = _
    rw [h.label_eq a ha, frameProjection_framing h.indep]
  have hlast : ∀ u, J.slope u (rowDir (Fin.last i)) = B (Fin.last i) ⬝ᵥ u := fun u ↦
    hslope _ u (by simp only [Fin.val_last]; omega)
  have hrise : 0 < B (Fin.last i) ⬝ᵥ v * J.cubic v := by
    rcases hz.lt_or_gt with hneg | hp
    · have e := hcub ((-1 : ℝ) • v) (by rw [map_smul, hfix])
        (fun a ↦ by rw [dotProduct_smul, hl, smul_zero]) (by
          rw [dotProduct_smul, smul_eq_mul]
          linarith)
      rw [hreg.cubic_smul] at e
      exact mul_pos_of_neg_of_neg hneg (by linarith)
    · exact mul_pos hp (hcub v hfix hl hp)
  refine ⟨fun u hu hneg ht ↦ ?_, by rwa [hlast]⟩
  have hterm : ∀ a : Fin i, J.slope u (rowDir a.castSucc) *
      (projectionMatrix B *ᵥ J.label (a.castLE (hi.trans n.le_succ)) ⬝ᵥ u) =
        (B a.castSucc ⬝ᵥ u) ^ 2 := fun a ↦ by
    rw [show projectionMatrix B *ᵥ J.label (a.castLE _) ⬝ᵥ u = B a.castSucc ⬝ᵥ u from
      hlab a.castSucc _ u]
    by_cases ha : i + 1 ≤ n + a
    · rw [hslope _ u ha, sq]
    · have e := ht a.castSucc (not_le.1 ha)
      rw [show projectionMatrix B *ᵥ J.label (Fin.castLE _ a.castSucc) ⬝ᵥ u = B a.castSucc ⬝ᵥ u
        from hlab a.castSucc _ u] at e
      rw [e, mul_zero, zero_pow two_ne_zero]
  simp only [CriticalData.birthPairing, hterm, hlast]
  -- the kernel is the line of the last vector
  have hlen : B (Fin.last i) ⬝ᵥ B (Fin.last i) ≠ 0 :=
    (CriticalData.dotProduct_self_pos (h.indep.ne_zero _)).ne'
  have hline : v = ((B (Fin.last i) ⬝ᵥ v) / (B (Fin.last i) ⬝ᵥ B (Fin.last i))) •
      B (Fin.last i) := sub_eq_zero.1 <| eq_zero_of_fixed (B := B)
    (by rw [map_sub, map_smul, hfix, frameProjection_framing h.indep])
    (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hlen, sub_self])
    (fun a ↦ by rw [dotProduct_sub, dotProduct_smul, hl, horth, smul_zero, sub_zero])
  have hvu : B (Fin.last i) ⬝ᵥ u * (v ⬝ᵥ u * J.cubic v) = (B (Fin.last i) ⬝ᵥ u) ^ 2 *
      (B (Fin.last i) ⬝ᵥ v * J.cubic v / (B (Fin.last i) ⬝ᵥ B (Fin.last i))) := by
    have e : v ⬝ᵥ u = (B (Fin.last i) ⬝ᵥ v) / (B (Fin.last i) ⬝ᵥ B (Fin.last i)) *
        (B (Fin.last i) ⬝ᵥ u) := by
      conv_lhs => rw [hline]
      rw [smul_dotProduct, smul_eq_mul]
    rw [e]
    ring
  rw [hvu]
  have hk : 0 < B (Fin.last i) ⬝ᵥ v * J.cubic v / (B (Fin.last i) ⬝ᵥ B (Fin.last i)) :=
    div_pos hrise (CriticalData.dotProduct_self_pos (h.indep.ne_zero _))
  rcases eq_or_ne (B (Fin.last i) ⬝ᵥ u) 0 with h0 | h0
  · rw [h0, zero_pow two_ne_zero, zero_mul, add_zero]
    refine (Finset.sum_nonneg fun a _ ↦ sq_nonneg _).lt_of_ne' fun e ↦ hneg.not_gt ?_
    have hall : ∀ a, B a ⬝ᵥ u = 0 := fun a ↦ by
      cases a using Fin.lastCases with
      | last => exact h0
      | cast a =>
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).1 e a (Finset.mem_univ a))
    rw [hreg.hessian_eq]
    exact hpos u (frameProjection_eq_zero_of_rows (funext hall)) hu
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero h0) hk)

end CobordismGeneral.Generation.IsFoldData
