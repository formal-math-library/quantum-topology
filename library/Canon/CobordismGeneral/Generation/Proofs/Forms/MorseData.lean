import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions
import Canon.CobordismGeneral.Generation.Proofs.Steps.Local

/-!
# The data at the new points of the step of index `k`

A new point of the step of index `k` is a Morse point of index `k` with the slope of the step, so
its Hessian is positive on the common kernel of the rows.

## Main results

* `CobordismGeneral.Generation.exists_critical_and_isSignedData`: the data at a new point.
-/

open CategoryTheory Set Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismGeneral.Generation

variable {n k : ℕ} {J : CriticalData (n + 1)}

/-- A Morse point of index `k` with the slope of the step has signed data. -/
theorem _root_.CobordismGeneral.CriticalData.IsMorse.isSignedData_of_slope (hJ : J.IsRegular)
    (h : J.IsMorse k) (hs : J.IsMorseSlope k) : IsSignedData k J := by
  refine h.isSignedData fun hk u hu hu0 ↦ ?_
  obtain ⟨_, P, hP, -⟩ := (CriticalData.isMorse_iff hJ).1 h
  by_contra! hle
  have h₀ := hs hk P hP u hu0 hle
  simp [CriticalData.morsePairing, hu] at h₀

/-- Of the data of the middle of a step only the Morse points of its index are new. -/
theorem _root_.CobordismGeneral.CriticalData.IsBeforeBirths.isMorse_of_not (h : J.IsBeforeBirths k)
    (h₀ : ¬ CriticalData.IsInFiltration k J) : J.IsMorse k := by
  rcases h with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · rcases hi.eq_or_lt with rfl | hlt
    · exact hm
    · exact (h₀ ⟨k - 1, by omega, Or.inl ⟨i, by omega, hm⟩⟩).elim
  · exact (h₀ ⟨k - 1, by omega, Or.inr ⟨i, by omega, hb⟩⟩).elim

/-- A new point of the step of index `k` has a critical frame chart, and signed data in each. -/
theorem exists_critical_and_isSignedData {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a} {p : σ.family.total}
    (hQ : IsCriticalIn
      (fun J ↦ J.IsBeforeBirths k ∧ (CriticalData.IsInFiltration k J ∨ J.IsMorseSlope k)) σ p)
    (h₀ : ¬ IsCriticalIn (CriticalData.IsInFiltration k) σ p) :
    (∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) ∧
      IsCriticalIn (IsSignedData k) σ p := by
  obtain ⟨hex, hnew⟩ :=
    isCriticalIn_and_not_of_not (isOpenCondition_isInFiltration k).isKernelDetermined hQ h₀
  refine ⟨hex, fun c hc hcrit ↦ ?_⟩
  obtain ⟨⟨hb, hs⟩, hnot⟩ := hnew c hc hcrit
  refine (hb.isMorse_of_not hnot).isSignedData_of_slope ?_ (hs.resolve_left hnot)
  rw [criticalData_eq_ofJet hc.contDiffAt_snd]
  exact isRegular_ofJet ⟨_, chartJet_symm hc.contDiffAt_snd _⟩

end CobordismGeneral.Generation
