import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Values.Proofs.Reverse.Subdiagrams

/-!
# Classes of critical points with a lower time reversed

Reversing a time before the last changes the differential of the times at a critical point and
nothing else.  So it keeps every class of critical points whose condition does not read that
differential, in particular the filtration and the middles of its steps.

## Main definitions

* `CobordismGeneral.CriticalData.IsSlopeFree Q`: the condition does not read the differential.
* `CobordismGeneral.Generation.reversedCritical`: reversing a lower time on such a class.

## Main results

* `CobordismGeneral.CriticalData.isSlopeFree_isInFiltration`.
* `CobordismGeneral.Generation.hasCriticalPointsIn_timeReversal`: members keep their class.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral

namespace CriticalData

variable {n : ℕ} {J J' : CriticalData n}

/-- A condition on critical data which does not read the differential of the times. -/
def IsSlopeFree (Q : CriticalData n → Prop) : Prop :=
  ∀ (J : CriticalData n) (s : (Fin n → ℝ) → Fin n → ℝ), Q J → Q { J with slope := s }

/-- A splitting does not read the differential of the times. -/
theorem IsSplitting.of_slope {k : ℕ} {P : Generation.Coord n →ₗ[ℝ] Generation.Coord n}
    (h : J.IsSplitting k P) (s : (Fin n → ℝ) → Fin n → ℝ) :
    ({ J with slope := s } : CriticalData n).IsSplitting k P :=
  { h with }

/-- Neither does a Morse point. -/
theorem isSlopeFree_isMorse (k : ℕ) : IsSlopeFree (IsMorse (n := n) · k) := by
  rintro J s ⟨h, P, hP, hpos, hl⟩
  exact ⟨h, P, hP.of_slope s, hpos, hl⟩

/-- Neither does a birth. -/
theorem isSlopeFree_isBirth (k : ℕ) : IsSlopeFree (IsBirth (n := n) · k) := by
  rintro J s ⟨h, P, v, z, hP, hPv, hv, hker, hpos, hl, hz⟩
  exact ⟨h, P, v, z, hP.of_slope s, hPv, hv, hker, hpos, hl, hz⟩

/-- The conditions of the filtration do not read the differential. -/
theorem isSlopeFree_isInFiltration (k : ℕ) : IsSlopeFree (IsInFiltration (n := n) k) := by
  rintro J s ⟨i, hi, ⟨l, hl, h⟩ | ⟨l, hl, h⟩⟩
  exacts [⟨i, hi, Or.inl ⟨l, hl, isSlopeFree_isMorse l J s h⟩⟩,
    ⟨i, hi, Or.inr ⟨l, hl, isSlopeFree_isBirth l J s h⟩⟩]

end CriticalData

namespace Generation

open Values (reflectTimes timeReversal timeReversalSub revIndex reversePoint reverseStructured)

variable {n : ℕ} (i : Fin n)

/-- A frame chart reflected in a time is one of the reflected member. -/
theorem isFrameChart_reflectTimes {S : Set (Ambient n)} {x : Ambient n}
    {v : Fin n → Ambient n} {c : Coord n → Ambient n} (h : IsFrameChart S x v c) :
    IsFrameChart (reflectTimes i ⁻¹' S) (reflectTimes i x) (fun r ↦ reflectTimes i (v r))
      fun ξ ↦ reflectTimes i (c ξ) where
  apply_zero := by rw [h.apply_zero]
  eventually_mem := h.eventually_mem.mono fun ξ hξ ↦ by
    simpa using hξ
  contDiffAt_fst := h.contDiffAt_fst
  contDiffAt_snd := contDiffAt_pi.2 fun r ↦
    contDiffAt_const.mul (contDiffAt_pi.1 h.contDiffAt_snd r)
  fderiv_fst := h.fderiv_fst
  fderiv_snd w := funext fun r ↦ by
    have he : HasFDerivAt (fun ξ ↦ (reflectTimes i (c ξ)).2)
        (ContinuousLinearMap.pi fun r ↦ Values.timeSign i r •
          (ContinuousLinearMap.proj r).comp (fderiv ℝ (fun ξ ↦ (c ξ).2) 0)) 0 :=
      hasFDerivAt_pi.2 fun r ↦ (hasFDerivAt_pi'.1
        (h.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt r).const_mul _
    rw [he.fderiv]
    simp [h.fderiv_snd, Finset.mul_sum, mul_left_comm]

variable {n : ℕ} {i : Fin (n + 1)}

/-- **Members keep their class when a lower time is reversed.** -/
theorem hasCriticalPointsIn_timeReversal (hi : i ≠ Fin.last n)
    {Q : CriticalData (n + 1) → Prop} (hQ : CriticalData.IsSlopeFree Q)
    {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (labelType (n + 1))).obj d).obj L) (hz : (criticalSub Q).Mem z) :
    (criticalSub Q).Mem (((timeReversal i).app d).app L z) := by
  intro p c hc hcrit
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  let q : σ.family.total := ⟨reversePoint i p.1, (Values.mem_total_reverseFamily i).1 p.2⟩
  have hv : value (((timeReversal i).app d).app L z :
      StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p =
      ((fun r ↦ reflectTimes i ((value σ q).1 r)), (value σ q).2) := rfl
  rw [hv] at hc ⊢
  have hfib : reflectTimes i ⁻¹' fibre (((timeReversal i).app d).app L z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.total p.1.2 =
      fibre σ.family.total q.1.2 := by
    ext e
    change (reflectTimes i e, p.1.2) ∈ (Values.reverseFamily i σ.family).total ↔ _
    rw [Values.mem_total_reverseFamily]
    simp [reversePoint, q, fibre]
  have h₀ := isFrameChart_reflectTimes i hc
  simp only [Values.reflectTimes_reflectTimes] at h₀
  rw [hfib] at h₀
  have hlast : (fun ξ ↦ (reflectTimes i (c ξ)).2 (Fin.last n)) =
      fun ξ ↦ (c ξ).2 (Fin.last n) := funext fun ξ ↦ by
    simp [Values.timeSign_of_ne i hi.symm]
  have h := hQ _ (fun v ↦ fderiv ℝ (fun ξ ↦ (c ξ).2) 0 v) (hz q _ h₀ (hlast ▸ hcrit))
  simpa [criticalData, Values.timeSign_of_ne i hi.symm] using h

/-- **Reversing a lower time on a class which does not read the differential.** -/
def reversedCritical (hi : i ≠ Fin.last n) {Q : CriticalData (n + 1) → Prop}
    (hQ : CriticalData.IsSlopeFree Q) :
    (criticalSub Q).toDiagram ⟶ revIndex i ⋙ (criticalSub Q).toDiagram :=
  timeReversalSub i _ _ fun z hz ↦ hasCriticalPointsIn_timeReversal hi hQ z hz

end Generation

end CobordismGeneral
