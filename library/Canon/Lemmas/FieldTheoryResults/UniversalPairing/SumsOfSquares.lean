/-
Sums of Hermitian squares in polynomial rings with an involution of the variables.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Basic

/-!
# Hermitian squares of polynomials

An involution of the variables, together with complex conjugation of the coefficients, is an
antilinear involution of a complex polynomial ring. A sum of products of polynomials with their
images vanishes only if every one of the polynomials vanishes: after a linear change of the
variables the involution is coefficientwise conjugation, and at a real point each product is the
square of an absolute value.

## Main results

* `FieldTheoryResults.UniversalPairing.eq_zero_of_sum_mul_conjRename_eq_zero`: the vanishing.
-/

open scoped ComplexConjugate
open MvPolynomial

noncomputable section

namespace FieldTheoryResults.UniversalPairing

variable {σ ι : Type*}

/-- At a real point the value of the coefficientwise conjugate is the conjugate of the value. -/
theorem eval_map_conj (p : MvPolynomial σ ℂ) {x : σ → ℂ} (hx : ∀ v, conj (x v) = x v) :
    eval x (MvPolynomial.map (starRingEnd ℂ) p) = conj (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, hx v]

/-- A vanishing sum of products of polynomials with their coefficientwise conjugates has all its
polynomials zero. -/
theorem eq_zero_of_sum_mul_map_conj_eq_zero {s : Finset ι} (Q : ι → MvPolynomial σ ℂ)
    (h : ∑ l ∈ s, Q l * MvPolynomial.map (starRingEnd ℂ) (Q l) = 0) :
    ∀ l ∈ s, Q l = 0 := by
  intro l hl
  refine funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
  have hreal : ∀ v, conj (x v) = x v := fun v => by
    obtain ⟨t, ht⟩ := hx v trivial
    rw [← ht, Complex.conj_ofReal]
  have h0 := congrArg (eval x) h
  simp only [map_sum, map_mul, eval_map_conj _ hreal, Complex.mul_conj, map_zero,
    ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _, Complex.normSq_eq_zero]
    at h0
  rw [h0 l hl, map_zero]

/-- The change of variables carrying an involution of the variables to conjugation. -/
def realForm (r : σ → σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun v => C (1 + Complex.I) * X v + C (1 - Complex.I) * X (r v)

/-- The change of variables is injective. -/
theorem realForm_injective {r : σ → σ} (hr : Function.Involutive r) :
    Function.Injective (realForm r) := by
  refine Function.LeftInverse.injective
    (g := aeval fun v => C ((1 - Complex.I) / 4) * (X v : MvPolynomial σ ℂ) +
      C ((1 + Complex.I) / 4) * X (r v)) fun p => ?_
  rw [← AlgHom.comp_apply]
  refine (DFunLike.congr_fun (algHom_ext fun v => ?_) p).trans (AlgHom.id_apply (R := ℂ) p)
  simp only [realForm, AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, hr v, AlgHom.id_apply]
  have h₁ : (1 + Complex.I) * ((1 - Complex.I) / 4) + (1 - Complex.I) * ((1 + Complex.I) / 4) = 1 :=
    by ring_nf; rw [Complex.I_sq]; ring
  have h₂ : (1 + Complex.I) * ((1 + Complex.I) / 4) + (1 - Complex.I) * ((1 - Complex.I) / 4) = 0 :=
    by ring_nf; rw [Complex.I_sq]; ring
  calc _
      = C ((1 + Complex.I) * ((1 - Complex.I) / 4) + (1 - Complex.I) * ((1 + Complex.I) / 4)) *
            X v +
          C ((1 + Complex.I) * ((1 + Complex.I) / 4) + (1 - Complex.I) * ((1 - Complex.I) / 4)) *
            X (r v) := by simp only [map_add, map_mul]; ring
    _ = X v := by rw [h₁, h₂, map_one, map_zero]; ring

/-- The change of variables carries the involution, with conjugated coefficients, to
coefficientwise conjugation. -/
theorem realForm_rename_map_conj {r : σ → σ} (hr : Function.Involutive r)
    (p : MvPolynomial σ ℂ) :
    realForm r (rename r (MvPolynomial.map (starRingEnd ℂ) p)) =
      MvPolynomial.map (starRingEnd ℂ) (realForm r p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realForm, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, map_X, rename_X]
    congr 1
    simp only [realForm, aeval_X, hr v, map_add, map_mul, map_C, map_X, map_one, map_sub,
      Complex.conj_I, map_neg]
    ring

/-- **Hermitian squares do not cancel.** For an involution `r` of the variables, a vanishing sum
of the products of `Q l` with its conjugate transported by `r` has every `Q l` zero. -/
theorem eq_zero_of_sum_mul_conjRename_eq_zero {r : σ → σ} (hr : Function.Involutive r)
    {s : Finset ι} (Q : ι → MvPolynomial σ ℂ)
    (h : ∑ l ∈ s, Q l * rename r (MvPolynomial.map (starRingEnd ℂ) (Q l)) = 0) :
    ∀ l ∈ s, Q l = 0 := by
  intro l hl
  apply realForm_injective hr
  rw [map_zero]
  refine eq_zero_of_sum_mul_map_conj_eq_zero (fun i => realForm r (Q i)) ?_ l hl
  simpa only [map_sum, map_mul, realForm_rename_map_conj hr, map_zero] using congrArg (realForm r) h

end FieldTheoryResults.UniversalPairing
