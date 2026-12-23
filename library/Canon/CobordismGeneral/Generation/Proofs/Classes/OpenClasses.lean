import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting

/-!
# The classes of critical data are open conditions

The data of jets with symmetric Hessian form a continuous family.  So the conditions of the
filtration are open conditions on critical data, and hence conditions on points.

## Main results

* `CobordismGeneral.Generation.isRegular_ofJet`, `isContinuousFamily_ofJet`.
* `CobordismGeneral.Generation.isOpenCondition_isMorse`, `isOpenCondition_isAllowed`,
  `isOpenCondition_isBeforeBirths`, `isOpenCondition_isInFiltration`.
-/

open Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n : ℕ}

/-- The data of a jet with symmetric Hessian are regular. -/
theorem isRegular_ofJet (z : SymmetricJet n) : (ofJet z.1).IsRegular where
  hessian_eq u w := by
    change z.1.1 u w = u ⬝ᵥ (ofJet z.1).hessianMatrix *ᵥ w
    conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, CriticalData.hessianMatrix, Matrix.of_apply, ofJet,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  transpose_eq := by
    ext i j
    exact z.2 _ _
  cubic_smul t u := by
    change z.1.2.1 (t • u) (t • u) (t • u) = t ^ 3 * z.1.2.1 u u u
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring

/-- The data of jets with symmetric Hessian vary continuously. -/
theorem isContinuousFamily_ofJet :
    IsContinuousFamily fun z : SymmetricJet n ↦ ofJet z.1 where
  regular := isRegular_ofJet
  continuous_hessian := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous fun z : SymmetricJet n ↦ z.1.1 (Pi.single i 1) (Pi.single j 1)
    fun_prop
  continuous_cubic := by
    change Continuous fun p : SymmetricJet n × Coord n ↦ p.1.1.2.1 p.2 p.2 p.2
    fun_prop
  continuous_label := by
    change Continuous fun z : SymmetricJet n ↦ z.1.2.2.2
    fun_prop

/-- Jets which agree but for the cubic term off the kernel give data with the same Hessian, label,
and cubic term on the kernel. -/
theorem ofJet_agree {z z' : CriticalJet n} (h₁ : z'.1 = z.1) (h₂ : z'.2.2 = z.2.2)
    (h₃ : ∀ v, z.1 v = 0 → z'.2.1 v v v = z.2.1 v v v) :
    (ofJet z').hessian = (ofJet z).hessian ∧ (ofJet z').label = (ofJet z).label ∧
      ∀ v, (∀ w, (ofJet z).hessian v w = 0) → (ofJet z').cubic v = (ofJet z).cubic v :=
  ⟨funext fun v ↦ funext fun w ↦ by simp only [ofJet, h₁], show _ = _ by simp only [ofJet, h₂],
    fun v hv ↦ h₃ v (ContinuousLinearMap.ext hv)⟩

/-- The Morse points of an index are an open condition. -/
theorem isOpenCondition_isMorse (k : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsMorse k where
  isOpen := isContinuousFamily_ofJet.isOpen_setOf_isMorse k
  isKernelDetermined _ _ _ h₁ h₂ h₃ h :=
    let ⟨a, b, _⟩ := ofJet_agree h₁ h₂ h₃
    h.congr a b

/-- The allowed points are an open condition. -/
theorem isOpenCondition_isAllowed (k : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsAllowed k where
  isOpen := isContinuousFamily_ofJet.isOpen_setOf_isAllowed k
  isKernelDetermined _ _ _ h₁ h₂ h₃ h :=
    let ⟨a, b, c⟩ := ofJet_agree h₁ h₂ h₃
    h.congr a b c

/-- The middle of a step is an open condition. -/
theorem isOpenCondition_isBeforeBirths (k : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k where
  isOpen := isContinuousFamily_ofJet.isOpen_setOf_isBeforeBirths k
  isKernelDetermined _ _ _ h₁ h₂ h₃ h :=
    let ⟨a, b, c⟩ := ofJet_agree h₁ h₂ h₃
    h.congr a b c

/-- The conditions of the filtration are open. -/
theorem isOpenCondition_isInFiltration (k : ℕ) :
    IsOpenCondition (CriticalData.IsInFiltration k : CriticalData (n + 1) → Prop) where
  isOpen := isContinuousFamily_ofJet.isOpen_setOf_isInFiltration k
  isKernelDetermined _ _ _ h₁ h₂ h₃ h :=
    let ⟨a, b, c⟩ := ofJet_agree h₁ h₂ h₃
    h.congr a b c

end CobordismGeneral.Generation
