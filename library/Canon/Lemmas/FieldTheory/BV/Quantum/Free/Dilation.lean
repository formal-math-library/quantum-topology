/-
Dilations and the flow of the observables of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Families

/-!
# Dilations and the flow of a free theory

The exponential of `ħ ∂_P` of the dilates of observables is the dilate of the exponential for the
dilated kernel.

## Main results

* `BVTheory.expContract_dilateJet`: the exponential of dilates.
* `BVTheory.IsSmoothJetFamily.dilateJet`: dilates of smooth families.
-/

open scoped Manifold ContDiff Nat
open Set Finset

noncomputable section

namespace BVTheory

variable {n m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ}
  {P : Kernel E 2}

/-- Dilates of test kernels are test kernels. -/
theorem IsTestKernel.dilateKernel {s : Kernel E m} (hs : IsTestKernel s) (w : Fin E.size → ℕ)
    {t : ℝ} (ht : t ≠ 0) : IsTestKernel (dilateKernel w t s) :=
  ⟨hs.1.dilateKernel w t, (hs.2.comp_homeomorph (Homeomorph.smulOfNeZero t ht)).mono fun y hy h0 =>
    hy (funext fun α => mul_eq_zero_of_right _ (congrFun h0 α))⟩

theorem dilateKernel_insertKernel (t : ℝ) (P : Kernel E 2) (s : Kernel E m) :
    dilateKernel w t (insertKernel P s) =
      insertKernel (dilateKernel w t P) (dilateKernel w t s) := by
  funext y α
  have h : ∀ {k} (f : Fin k → Fin (2 + m)), (t • y) ∘ f = t • (y ∘ f) := fun f => rfl
  simp only [dilateKernel, insertKernel, h, Fin.sum_univ_add, pow_add, Function.comp_apply]
  ring

/-- The contraction of the dilate of an observable. -/
theorem observableContract_dilateJet (t : ℝ) (hP : IsSmoothKernel P) (A : Jet E) :
    observableContract P (dilateJet w t A) =
      dilateJet w t (observableContract (dilateKernel w t P) A) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · rw [observableContract, onSmooth_apply _ hs, contract, dilateJet_apply _ _ (hP.insertKernel hs),
      dilateJet_apply _ _ hs, observableContract, onSmooth_apply _ (hs.dilateKernel w t), contract,
      dilateKernel_insertKernel]
  · simp [observableContract, dilateJet, onSmooth_of_not _ hs]

/-- **The exponential of the dilates of observables.** -/
theorem expContract_dilateJet (t : ℝ) (hP : IsSmoothKernel P) (X : Series E) :
    expContract P (fun i => dilateJet w t (X i)) =
      fun i => dilateJet w t (expContract (dilateKernel w t P) X i) := by
  have h : ∀ j A, (observableContract P)^[j] (dilateJet w t A) =
      dilateJet w t ((observableContract (dilateKernel w t P))^[j] A) := fun j A => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        observableContract_dilateJet t hP]
  funext i
  simp only [expContract, map_sum, map_smul, h]

/-- The dilates of a smooth family form a smooth family. -/
theorem IsSmoothJetFamily.dilateJet {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {A : Q → Jet E} (hA : IsSmoothJetFamily A) {t : Q → ℝ} (ht : ContDiff ℝ ∞ t)
    (w : Fin E.size → ℕ) : IsSmoothJetFamily fun q => dilateJet w (t q) (A q) := by
  intro m Q' _ _ _ τ hτ s hs
  simp only [dilateJet_apply _ _ (isSmoothKernel_of_contDiff hs _)]
  exact hA m Q' τ hτ _ (contDiff_dilateKernel (ht.comp hτ) hs)

end BVTheory
