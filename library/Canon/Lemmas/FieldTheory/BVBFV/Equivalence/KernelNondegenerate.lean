/-
The functional of a kernel on the two parts of the boundary determines the kernel.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelExact
import Canon.Lemmas.Manifold.LocalCohomology.PairingDetection

/-!
# Nondegeneracy of kernels

A kernel on `∂₂M × ∂₁M` whose functional on the boundary fields vanishes is zero: it pairs to zero
with the products of forms on the two factors.

## Main results

* `BVBFV.eq_zero_of_kernelTermFunctional_eq_zero`: nondegeneracy.
* `BVBFV.extDeriv_eq_zero_of_support`: derivatives keep the support.
-/

open scoped Manifold ContDiff Topology
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {e : ℕ}
  {k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}

/-- The derivative of a kernel vanishes off the support. -/
theorem extDeriv_eq_zero_of_support (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) {z : P.N × P.N}
    (hz : z ∉ P.bPart ×ˢ P.aPart) : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k z = 0 := by
  have hopen : IsOpen ((P.bPart ×ˢ P.aPart)ᶜ) :=
    (P.isClopen_aPart.compl.isClosed.prod P.isClopen_aPart.isClosed).isOpen_compl
  rw [Manifold.extDeriv_congr_of_eqOn (η' := 0) hopen (fun w hw => hk0 w hw) hz]
  exact congrFun ((Manifold.extDerivLinear ((𝓡 n).prod (𝓡 n)) (P.N × P.N) e).map_zero) z

/-- A vanishing functional of a kernel has vanishing integrals on fields of the two parts. -/
theorem pairIntegral_eq_zero_of_kernelTermFunctional (h : kernelTermFunctional V k = 0) {p q : ℕ}
    (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) : pairIntegral k β.1 α.1 = 0 := by
  have h1 : (((-1 : ℝ) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q) + (n + e) * q) *
      pairIntegral k β.1 α.1 + koszulSign ℝ ((boundaryFields P).degree (Sum.inr p))
        ((boundaryFields P).degree (Sum.inl q)) * 0 : ℝ) : ℂ) = 0 :=
    congrFun h [(⟨Sum.inr (Sum.inr p), β⟩ :
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point), ⟨Sum.inr (Sum.inl q), α⟩]
  simpa using Complex.ofReal_eq_zero.1 h1

/-- **The functional of a kernel determines the kernel.** -/
theorem eq_zero_of_kernelTermFunctional_eq_zero
    (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) (h : kernelTermFunctional V k = 0) : k = 0 := by
  funext z
  by_cases hz : z ∈ P.bPart ×ˢ P.aPart
  · refine apply_eq_zero_of_forall_pairing_externalWedge P.boundaryOrientation P.boundaryOrientation
      hk (P.isClopen_aPart.compl.isOpen.mem_nhds hz.1) (P.isClopen_aPart.isOpen.mem_nhds hz.2)
      fun p q _ β α hβ hα hβ0 hα0 => ?_
    rw [pairing, externalWedge, integral_wedgeForms_left_comm]
    exact mul_eq_zero_of_right _
      (pairIntegral_eq_zero_of_kernelTermFunctional h ⟨β, hβ, hβ0⟩ ⟨α, hα, hα0⟩)
  · exact hk0 z hz

end BVBFV
