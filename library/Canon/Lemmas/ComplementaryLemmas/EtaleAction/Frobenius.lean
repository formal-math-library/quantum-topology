import Canon.Lemmas.ComplementaryLemmas.EtaleAction.FieldExtension
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Frobenius on the cohomology of a finite extension of a finite field

Let `E` be a finite extension of a finite field `K`, `E ≠ K`. The Frobenius of `K` moves every
embedding `E → K̄` over `K`, so it acts non-trivially on the functions on the embeddings.

## Main results

* `ComplementaryLemmas.EtaleAction.embeddingRep_frobenius_ne_one`
-/

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {K E : Type u} [Field K] [Fintype K] [Field E] [Algebra K E] [FiniteDimensional K E]

/-- The Frobenius moves every embedding. -/
theorem frobenius_comp_ne (h : Module.finrank K E ≠ 1) (e : E →ₐ[K] AlgebraicClosure K) :
    (FiniteField.frobeniusAlgHom K (AlgebraicClosure K)).comp e ≠ e := fun he ↦ by
  have : Finite E := Module.finite_of_finite K
  refine h ((FiniteField.orderOf_frobeniusAlgHom K E).symm.trans (orderOf_eq_one_iff.2 ?_))
  refine AlgHom.ext fun x ↦ e.injective ?_
  simpa using DFunLike.congr_fun he x

/-- The Frobenius acts non-trivially on the functions on the embeddings. -/
theorem embeddingRep_frobenius_ne_one (h : Module.finrank K E ≠ 1) (ℓ : ℕ) [Fact ℓ.Prime] :
    embeddingRep K E ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≠ 1 := by
  classical
  intro h1
  let e : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single e 1)) e
  have h3 : (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)).symm.toAlgHom.comp
      e = e := by
    by_contra h4
    exact zero_ne_one ((Pi.single_eq_of_ne h4 1).symm.trans (h2.trans (Pi.single_eq_same e 1)))
  refine frobenius_comp_ne h e (AlgHom.ext fun x ↦ ?_)
  have h5 : (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)).symm (e x) = e x :=
    DFunLike.congr_fun h3 x
  exact (AlgEquiv.symm_apply_eq _).1 h5 |>.symm

end ComplementaryLemmas.EtaleAction
