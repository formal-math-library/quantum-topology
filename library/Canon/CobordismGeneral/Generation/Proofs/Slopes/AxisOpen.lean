import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Axis
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open

/-!
# The condition along the axis is open

As for the slope conditions, the witnesses against the condition along the axis run over a compact
set and form a closed condition in jet and witness.  So the condition asked by the forms of births
is open.

## Main results

* `CobordismGeneral.Generation.isOpen_isAxisSlope`.
* `CobordismGeneral.Generation.isOpenCondition_axisStep`.
-/

open Matrix Set Filter
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData

variable {n : ℕ}

/-- **The condition along the axis is open.** -/
theorem isOpen_isAxisSlope (j : ℕ) :
    IsOpen {z : CriticalJet (n + 1) | (ofJet z).IsAxisSlope j} := by
  by_cases h : j ≤ n ∧ 0 < n
  swap
  · convert isOpen_univ (X := CriticalJet (n + 1))
    exact eq_univ_of_forall fun z h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h
  obtain ⟨h, hn⟩ := h
  let C : Set (CriticalJet (n + 1) ×
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × Coord (n + 1) × Coord (n + 1)) :=
    ({p | IsNegativeProjection (ofJet p.1).hessianMatrix (j + 1) p.2.1} ∩
        {p | p.2.1 *ᵥ p.2.2.1 = p.2.2.1} ∩ ⋂ w, {p | (ofJet p.1).hessian p.2.2.1 w = 0}) ∩
      (({p | (ofJet p.1).hessian p.2.2.2 p.2.2.2 ≤ 0} ∩
          (⋂ (i : Fin (j + 1)) (_ : n + i < j + 1),
            {p | p.2.1 *ᵥ p.1.2.2.2 (i.castLE (Nat.succ_le_succ h)) ⬝ᵥ p.2.2.2 = 0}) ∩
          ({p | (ofJet p.1).slope p.2.2.2 (rowDir (Fin.last j)) = 0} ∪
            {p | p.2.1 *ᵥ p.2.2.2 = p.2.2.2} ∩ ⋂ i : Fin j,
              {p | p.2.1 *ᵥ p.1.2.2.2 (i.castLE (h.trans n.le_succ)) ⬝ᵥ p.2.2.2 = 0}) ∩
          {p | (ofJet p.1).birthPairing h p.2.1 p.2.2.1 p.2.2.2 ≤ 0}) ∪
        {p | (ofJet p.1).slope p.2.2.1 (rowDir (Fin.last j)) * (ofJet p.1).cubic p.2.2.1 ≤ 0})
  have hC : IsClosed C := by
    refine ((((isClosed_isNegativeProjection (j + 1)).preimage
        ((continuous_hessianMatrix_ofJet.comp continuous_fst).prodMk continuous_snd.fst)).inter
      (isClosed_eq (continuous_snd.fst.matrix_mulVec continuous_snd.snd.fst)
        continuous_snd.snd.fst)).inter
          (isClosed_iInter fun w ↦ isClosed_eq ?_ continuous_const)).inter
      (((((isClosed_le ?_ continuous_const).inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ?_ continuous_const)).inter ((isClosed_eq ?_ continuous_const).union
          ((isClosed_eq (continuous_snd.fst.matrix_mulVec continuous_snd.snd.snd)
            continuous_snd.snd.snd).inter (isClosed_iInter fun i ↦
              isClosed_eq ?_ continuous_const)))).inter (isClosed_le ?_ continuous_const)).union
          (isClosed_le ?_ continuous_const))
    all_goals (try simp only [birthPairing, ofJet]); fun_prop
  convert isOpen_setOf_forall_notMem
    (isCompact_smallMatrices.prod (isCompact_unitVectors.prod isCompact_unitVectors)) hC using 1
  refine Set.ext fun z ↦ ⟨fun hz q hq ⟨⟨⟨hP, hv⟩, hker⟩, hbad⟩ ↦ ?_,
    fun hz _ _ P v hP hv h₁ hker ↦ ⟨fun u hu hneg ht hor ↦ ?_, ?_⟩⟩
  · obtain ⟨hz₁, hz₂⟩ := hz h hn q.1 q.2.1 hP hv hq.2.1 fun w ↦ mem_iInter.1 hker w
    rcases hbad with ⟨⟨⟨hneg, ht⟩, hor⟩, hle⟩ | hle
    · exact (hz₁ q.2.2 (fun e ↦ by simpa [unitVectors, e] using hq.2.2) hneg
        (fun i hi ↦ mem_iInter₂.1 ht i hi)
        (hor.imp_right fun e ↦ ⟨e.1, fun i ↦ mem_iInter.1 e.2 i⟩)).not_ge hle
    · exact hz₂.not_ge hle
  · obtain ⟨c, hc, hcu⟩ := exists_smul_mem_unitVectors hu
    by_contra hle
    refine hz (P, v, c • u) ⟨mem_smallMatrices hP, h₁, hcu⟩
      ⟨⟨⟨hP, hv⟩, mem_iInter.2 hker⟩, Or.inl ⟨⟨⟨hessian_ofJet_smul_nonpos z hc u hneg,
        mem_iInter₂.2 fun i hi ↦ ?_⟩, hor.imp (fun e ↦ ?_)
          fun e ↦ ⟨?_, mem_iInter.2 fun i ↦ ?_⟩⟩, ?_⟩⟩
    · have := ht i hi
      simp only [ofJet] at this
      simp [dotProduct_smul, this]
    · simp only [ofJet] at e
      simp [ofJet, e]
    · change P *ᵥ (c • u) = c • u
      rw [mulVec_smul, e.1]
    · have := e.2 i
      simp only [ofJet] at this
      simp [dotProduct_smul, this]
    · simp only [mem_ofPred_eq, birthPairing_ofJet_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
  · by_contra hle
    exact hz (P, v, v) ⟨mem_smallMatrices hP, h₁, h₁⟩
      ⟨⟨⟨hP, hv⟩, mem_iInter.2 hker⟩, Or.inr (not_lt.1 hle)⟩

/-- The condition of the forms of births is open. -/
theorem isOpenCondition_axisStep (j : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1) ∧ J.IsAxisSlope j where
  isOpen := (isOpenCondition_isAllowed (j + 1)).isOpen.inter
    ((isOpen_isAxisSlope j).preimage continuous_subtype_val)
  isKernelDetermined := (isOpenCondition_isAllowed (j + 1)).isKernelDetermined.and
    (isKernelDetermined_isAxisSlope j)

end CobordismGeneral.Generation
