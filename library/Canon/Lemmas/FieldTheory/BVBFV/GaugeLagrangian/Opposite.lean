/-
The pairing of forms through the kernel with the two points exchanged.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BulkPermutation
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Opposite
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The pairing through the transposed kernel

The opposite gauge fixing has the transposed propagator, up to a sign.  Its pairing of two forms is
that of the propagator with the forms exchanged, up to the sign of reversing three factors.

## Main results

* `BVBFV.kernelPairing_opposite`: the pairing through the propagator of the opposite gauge fixing.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n) (η : P.PairForm n) {p q : ℕ}

/-- Three factors in the reversed order. -/
theorem wedgeValue_reverse_three {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : HomForm V) {N : ℕ} (w : Fin N → V) :
    wedgeValue [a, b, c] w =
      (-1) ^ (a.1 * b.1 + a.1 * c.1 + b.1 * c.1) * wedgeValue [c, b, a] w := by
  rw [wedgeValue_swap a b [c] w, wedgeValue_cons_congr b (degreeSum_perm (List.Perm.swap _ _ _))
    (fun M v => wedgeValue_swap a c [] v) w, wedgeValue_swap b c [a] w, pow_add, pow_add]
  ring

/-- **The pairing through the transposed kernel.** -/
theorem kernelPairing_opposite (b : P.PointForm q) (a : P.PointForm p) :
    kernelPairing P.opposite ((-1 : ℝ) ^ (n + 1) • transposeForm η) a b =
      (-1) ^ (p * n + p * q + n * q) * kernelPairing P η b a := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let F : (Fin 2 → P.M) → (Fin 0 → P.N) →
      (Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) → ℂ := fun x y w =>
    (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ)
  have hF := configurationIntegral_bulkPermute P.orientation P.boundaryOrientation σ F
    fun x y π w => by
      simp only [F, wedgeValue_comp_perm]
      push_cast
      rfl
  have hσ : (((Equiv.Perm.sign σ ^ (n + 1) : ℤˣ) : ℤ) : ℂ) = (-1) ^ (n + 1) := by
    rw [Equiv.Perm.sign_swap (by decide)]
    push_cast
    rfl
  have hval : ∀ x (y : Fin 0 → P.N) w, (wedgeValue (valueList (kernelData P.opposite
      ((-1 : ℝ) ^ (n + 1) • transposeForm η)) (kernelFactors P.opposite a b) x y) w : ℂ) =
      (-1) ^ (n + 1 + (p * n + p * q + n * q)) * F (x ∘ σ) y (bulkPermute n 0 σ ∘ w) := by
    intro x y w
    let A : Fin 2 → ConfigurationVector n 2 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v =>
      (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
    let α : HomForm (ConfigurationVector n 2 0) :=
      HomForm.comp (V := EuclideanSpace ℝ (Fin (n + 1))) ⟨p, a (x 0)⟩ (A 0)
    let β : HomForm (ConfigurationVector n 2 0) :=
      HomForm.comp (V := EuclideanSpace ℝ (Fin (n + 1))) ⟨q, b (x 1)⟩ (A 1)
    let ε : ConfigurationVector n 2 0 [⋀^Fin n]→L[ℝ] ℝ :=
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
        η (x 1, x 0)).compContinuousLinearMap ((A 1).prod (A 0))
    have h1 : wedgeValue (valueList (kernelData P.opposite
        ((-1 : ℝ) ^ (n + 1) • transposeForm η)) (kernelFactors P.opposite a b) x y) w =
        wedgeValue ([α] ++ ⟨n, (-1 : ℝ) ^ (n + 1) • ε⟩ :: [β]) w := by
      refine congrArg (fun Θ : ConfigurationVector n 2 0 [⋀^Fin n]→L[ℝ] ℝ =>
        wedgeValue ([α] ++ ⟨n, Θ⟩ :: [β]) w) (ContinuousAlternatingMap.ext fun v => ?_)
      exact congrArg ((-1 : ℝ) ^ (n + 1) * ·) (transposeForm_apply η (x 0, x 1) _)
    have h2 : wedgeValue (valueList (kernelData P η) (kernelFactors P b a) (x ∘ σ) y)
        (bulkPermute n 0 σ ∘ w) = wedgeValue [β, ⟨n, ε⟩, α] w := by
      rw [← wedgeValue_map_comp]
      rfl
    simp only [F]
    rw [h1, h2, wedgeValue_smul]
    have h3 := wedgeValue_reverse_three α ⟨n, ε⟩ β w
    rw [show [α] ++ ⟨n, ε⟩ :: [β] = [α, ⟨n, ε⟩, β] from rfl, h3]
    push_cast
    rw [pow_add (-1 : ℂ) (n + 1), mul_assoc]
    rfl
  refine (congrArg (configurationIntegral P.orientation P.boundaryOrientation)
    (funext fun x => funext fun y => funext fun w => hval x y w)).trans ?_
  rw [configurationIntegral_mul_left, hF, hσ]
  have hsq : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  rw [pow_add, show configurationIntegral P.orientation P.boundaryOrientation F =
    kernelPairing P η b a from rfl]
  linear_combination (-1) ^ (p * n + p * q + n * q) * kernelPairing P η b a * hsq

end BVBFV
