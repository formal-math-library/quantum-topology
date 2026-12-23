/-
The flow of the observables of a free theory along smooth families of propagators.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Sections
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Flow

/-!
# The flow of a free theory along smooth families of propagators

On `ℝⁿ` the exponentials of `ħ ∂_P` for a smooth family of propagators take smooth families of
observables to smooth families.  Where the propagator is zero only the first term of the
exponential counts for the derivative.

## Main results

* `BVTheory.IsSmoothJetFamily.expContract`: smoothness.
* `BVTheory.hasDerivAt_expContract`: the derivative.
-/

open scoped Manifold ContDiff Nat
open Set Finset

noncomputable section

namespace BVTheory

variable {n m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {d : ℤ} {A : Jet E}
  {X : Series E}

section Smooth

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The members of a smooth family of arrays are smooth. -/
theorem isSmoothKernel_of_contDiff {w : Q → Kernel E m}
    (hw : ContDiff ℝ ∞ fun p : Q × (Fin m → EuclideanSpace ℝ (Fin n)) => w p.1 p.2) (q : Q) :
    IsSmoothKernel (w q) :=
  isSmoothKernel_iff_contDiff.2 (hw.comp (contDiff_const.prodMk contDiff_id))

/-- A smooth family of kernels in front of a smooth family of arrays. -/
theorem contDiff_insertKernel {P : Q → Kernel E 2} {w : Q → Kernel E m}
    (hP : ContDiff ℝ ∞ fun p : Q × (Fin 2 → EuclideanSpace ℝ (Fin n)) => P p.1 p.2)
    (hw : ContDiff ℝ ∞ fun p : Q × (Fin m → EuclideanSpace ℝ (Fin n)) => w p.1 p.2) :
    ContDiff ℝ ∞ fun p : Q × (Fin (2 + m) → EuclideanSpace ℝ (Fin n)) =>
      insertKernel (P p.1) (w p.1) p.2 :=
  contDiff_pi.2 fun _ => ((contDiff_pi.1 hP _).comp (contDiff_fst.prodMk (contDiff_pi.2 fun _ =>
    (contDiff_apply ℝ _ _).comp contDiff_snd))).mul ((contDiff_pi.1 hw _).comp
      (contDiff_fst.prodMk (contDiff_pi.2 fun _ => (contDiff_apply ℝ _ _).comp contDiff_snd)))

variable {P : Q → Kernel E 2}
  (hP : ContDiff ℝ ∞ fun p : Q × (Fin 2 → EuclideanSpace ℝ (Fin n)) => P p.1 p.2)
include hP

/-- Contractions with a smooth family of kernels keep smooth families. -/
theorem IsSmoothJetFamily.observableContract {A : Q → Jet E} (hA : IsSmoothJetFamily A) :
    IsSmoothJetFamily fun q => observableContract (P q) (A q) := by
  intro m Q' _ _ _ τ hτ s hs
  have e : ∀ q, BVTheory.observableContract (P (τ q)) (A (τ q)) m (s q) =
      (1 / 2 : ℝ) * A (τ q) (2 + m) (insertKernel (P (τ q)) (s q)) := fun q => by
    rw [BVTheory.observableContract, onSmooth_apply _ (isSmoothKernel_of_contDiff hs q), contract]
  simp only [e]
  exact contDiff_const.mul (hA _ Q' τ hτ _ (contDiff_insertKernel (P := fun q => P (τ q))
    (hP.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)) hs))

/-- **The exponentials of a smooth family of kernels** keep smooth families. -/
theorem IsSmoothJetFamily.expContract {X : Q → Series E}
    (hX : ∀ i, IsSmoothJetFamily fun q => X q i) (i : ℕ) :
    IsSmoothJetFamily fun q => expContract (P q) (X q) i := by
  have h : ∀ j i, IsSmoothJetFamily fun q => (BVTheory.observableContract (P q))^[j] (X q i) :=
    fun j i => by
      induction j with
      | zero => exact hX i
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        exact ih.observableContract hP
  intro m Q' _ _ _ τ hτ s hs
  simp only [BVTheory.expContract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun p _ => contDiff_const.mul (h p.1 p.2 m Q' τ hτ s hs)

end Smooth

variable {P : ℝ → Kernel E 2} {P' : Kernel E 2} {w : ℝ → Kernel E m} {w' : Kernel E m} {t : ℝ}
  (hP : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → EuclideanSpace ℝ (Fin n)) => P p.1 p.2)
  (hw : ContDiff ℝ ∞ fun p : ℝ × (Fin m → EuclideanSpace ℝ (Fin n)) => w p.1 p.2)
  (h0 : P t = 0) (hP' : ∀ x, HasDerivAt (fun t => P t x) (P' x) t)
  (hw' : ∀ y, HasDerivAt (fun t => w t y) (w' y) t)
include hP hw h0 hP' hw'

/-- The derivative of iterated contractions where the kernel is zero. -/
theorem IsClassicalObservable.hasDerivAt_iterate_observableContract
    (hA : IsClassicalObservable univ d A) (j : ℕ) :
    HasDerivAt (fun t => (BVTheory.observableContract (P t))^[j] A m (w t))
      (if j = 0 then A m w' else if j = 1 then contract P' (A (2 + m)) (w t) else 0) t := by
  induction j generalizing m with
  | zero =>
    exact (hA.isDistribution m).hasDerivAt_apply (hA.hasCompactSupportIn m).isCompact_distSupport
      hw hw'
  | succ j ih =>
    have e : ∀ t, (BVTheory.observableContract (P t))^[j + 1] A m (w t) =
        (1 / 2 : ℝ) * (BVTheory.observableContract (P t))^[j] A (2 + m)
          (insertKernel (P t) (w t)) := fun t => by
      rw [Function.iterate_succ_apply', BVTheory.observableContract,
        onSmooth_apply _ (isSmoothKernel_of_contDiff hw t), contract]
    have hσ : ∀ y, HasDerivAt (fun t => insertKernel (P t) (w t) y)
        (insertKernel P' (w t) y) t := fun y => hasDerivAt_pi.2 fun α => by
      refine ((hasDerivAt_pi.1 (hP' _) _).mul (hasDerivAt_pi.1 (hw' _) _)).congr_deriv ?_
      simp [h0, insertKernel]
    have h1 : insertKernel (P t) (w t) = 0 := by
      rw [h0]
      exact funext₂ fun y α => zero_mul _
    simp only [e]
    refine ((ih (contDiff_insertKernel hP hw) hσ).const_mul _).congr_deriv ?_
    rcases j with _ | _ | j
    · simp [contract]
    · have h2 : insertKernel P' (0 : Kernel E (2 + m)) = 0 := funext₂ fun y α => mul_zero _
      simp [contract, h1, h2, (hA.isDistribution _).map_zero]
    · simp

/-- **The derivative of the exponentials** where the kernel is zero. -/
theorem hasDerivAt_expContract (hX : ∀ i, IsClassicalObservable univ d (X i)) (i : ℕ) :
    HasDerivAt (fun t => expContract (P t) X i m (w t))
      (X i m w' + hbarShift (fun _ => contract P') X i m (w t)) t := by
  simp only [expContract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (HasDerivAt.fun_sum fun p _ => ((hX p.2).hasDerivAt_iterate_observableContract hP hw h0 hP'
    hw' p.1).const_mul _).congr_deriv ?_
  rcases i with _ | _ | i
  · simp [hbarShift]
  · simp [hbarShift, Finset.Nat.sum_antidiagonal_succ]
  · simp [hbarShift, Finset.Nat.sum_antidiagonal_succ]

end BVTheory
