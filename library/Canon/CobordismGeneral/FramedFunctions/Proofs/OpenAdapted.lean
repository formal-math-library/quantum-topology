import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen

/-!
# Adapted critical data form an open condition

Let a continuous map read a covector off a label.  Critical data are adapted when the Hessian, the
cubic term and the covector of the label are adapted to the coordinate flag.  A further condition
on the Hessian and the label may be imposed.  When the two together are open, they form an open
condition on critical data which reads the cubic term only on the kernel of the Hessian; on that
kernel the cubic term does not vanish, so such critical points are isolated on their members.

## Main definitions

* `CobordismGeneral.FramedFunctions.covectorEquiv`: coordinates as covectors, by the dot product.
* `CobordismGeneral.FramedFunctions.IsAdaptedWith π W`: adapted data whose Hessian and label
  satisfy `W`; `IsAdaptedData π`: with no further condition.

## Main results

* `CobordismGeneral.FramedFunctions.isAdaptedWith_ofJet_iff`: the condition on jets.
* `CobordismGeneral.FramedFunctions.isOpenCondition_isAdaptedWith`: it is open.
-/

open Set Canon.Bordism
open scoped ContDiff Matrix

noncomputable section

namespace CobordismGeneral.FramedFunctions

/-- A list of numbers as a covector, acting by the dot product. -/
def covectorEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

variable {n : ℕ} {L : Type}

/-- Adapted data with a further condition on the Hessian and the label: some linear Hessian and
third derivative give the data, are adapted with the covector of the label, and the Hessian and
the label satisfy the condition. -/
def IsAdaptedWith (π : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (W : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) → L → Prop)
    (J : CriticalData (n + 1) L) : Prop :=
  ∃ H T, (∀ v w, H v w = J.hessian v w) ∧ (∀ v, T v v v = J.cubic v) ∧
    IsAdapted H T (π J.label) ∧ W H J.label

/-- Adapted data: those with no further condition. -/
def IsAdaptedData (π : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (J : CriticalData (n + 1) L) : Prop :=
  IsAdaptedWith π (fun _ _ ↦ True) J

variable {π : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
  {W : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) → L → Prop}

/-- The condition on a jet. -/
theorem isAdaptedWith_ofJet_iff (z : CriticalJet (n + 1) L) :
    IsAdaptedWith π W (ofJet z) ↔ IsAdapted z.1 z.2.1 (π z.2.2.2) ∧ W z.1 z.2.2.2 := by
  refine ⟨fun ⟨H, T, hH, hT, ha, hW⟩ ↦ ?_,
    fun h ↦ ⟨_, _, fun _ _ ↦ rfl, fun _ ↦ rfl, h⟩⟩
  obtain rfl : H = z.1 := ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext (hH v)
  exact ⟨ha.congr_cubic fun u _ ↦ (hT u).symm, hW⟩

/-- The condition on a jet, without further condition. -/
theorem isAdaptedData_ofJet_iff (z : CriticalJet (n + 1) L) :
    IsAdaptedData π (ofJet z) ↔ IsAdapted z.1 z.2.1 (π z.2.2.2) :=
  (isAdaptedWith_ofJet_iff z).trans (and_iff_left trivial)

/-- Adapted data with a condition are adapted. -/
theorem IsAdaptedWith.isAdaptedData {J : CriticalData (n + 1) L} (h : IsAdaptedWith π W J) :
    IsAdaptedData π J :=
  let ⟨H, T, hH, hT, ha, _⟩ := h
  ⟨H, T, hH, hT, ha, trivial⟩

/-- Adapted data read the cubic term only on the kernel of the Hessian. -/
theorem isKernelDetermined_isAdaptedWith : IsKernelDetermined (IsAdaptedWith π W) := by
  intro z z' _ h₁ h₂ h₃ h
  rw [isAdaptedWith_ofJet_iff] at h ⊢
  rw [h₁, h₂]
  exact ⟨h.1.congr_cubic h₃, h.2⟩

variable [TopologicalSpace L]

set_option maxSynthPendingDepth 3 in
/-- **Adapted data are an open condition.** If adaptedness and the further condition together are
open in Hessian, third derivative and label, they form an open condition on critical data. -/
theorem isOpenCondition_isAdaptedWith
    (hW : IsOpen {z : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) × L |
      IsAdapted z.1 z.2.1 (π z.2.2) ∧ W z.1 z.2.2}) :
    IsOpenCondition (IsAdaptedWith π W) where
  isOpen := by
    simp only [isAdaptedWith_ofJet_iff]
    exact (hW.preimage (f := fun z : CriticalJet (n + 1) L ↦ (z.1, z.2.1, z.2.2.2))
      (by fun_prop)).preimage continuous_subtype_val
  isKernelDetermined := isKernelDetermined_isAdaptedWith

end CobordismGeneral.FramedFunctions
