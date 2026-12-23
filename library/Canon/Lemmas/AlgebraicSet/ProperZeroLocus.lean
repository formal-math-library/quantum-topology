import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Zeros of a nonzero polynomial as a proper algebraic subset

Over an infinite field, the zeros of a nonzero polynomial form a proper algebraic subset of the
affine space: they are the zero locus of the ideal that the polynomial spans, and that zero locus
is not the whole space.
-/

open Polynomial in
/-- The zeros of a nonzero polynomial in several variables over an infinite field form a proper
algebraic subset: there is an ideal whose zero locus is not the whole space and outside of which
the polynomial does not vanish. -/
theorem MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero {σ K : Type*} [Field K]
    [Infinite K] {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I ≠ Set.univ ∧
      ∀ x : σ → K, x ∉ MvPolynomial.zeroLocus K I → MvPolynomial.eval x f ≠ 0 := by
  refine ⟨Ideal.span {f}, fun h => hf ?_, fun x hx h0 => hx ?_⟩
  · refine MvPolynomial.funext fun x => ?_
    have hx : x ∈ MvPolynomial.zeroLocus K (Ideal.span {f}) := h ▸ Set.mem_univ x
    rw [map_zero]
    exact (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval x) _).symm.trans (hx f (Ideal.subset_span rfl))
  · rw [MvPolynomial.zeroLocus_span]
    rintro p rfl
    exact (RingHom.congr_fun (MvPolynomial.coe_aeval_eq_eval x) _).trans h0

open Polynomial in
/-- The roots of a nonzero polynomial in one variable over an infinite field form a proper
algebraic subset of the line: there is an ideal of polynomials in one variable whose zero locus
is not the whole line and outside of which the polynomial does not vanish. -/
theorem Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero {K : Type*} [Field K]
    [Infinite K] {f : K[X]} (hf : f ≠ 0) :
    ∃ I : Ideal (MvPolynomial (Fin 1) K), MvPolynomial.zeroLocus K I ≠ Set.univ ∧
      ∀ τ : K, ![τ] ∉ MvPolynomial.zeroLocus K I → f.eval τ ≠ 0 := by
  have key : ∀ x : Fin 1 → K,
      MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f) = f.eval (x 0) := by
    intro x
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X]
    have : (MvPolynomial.eval x).comp (algebraMap K (MvPolynomial (Fin 1) K)) = RingHom.id K := by
      ext r
      simp
    rw [this, Polynomial.eval₂_id]
  have hg : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f ≠ (0 : MvPolynomial (Fin 1) K) := by
    intro h0
    refine hf (Polynomial.funext fun τ => ?_)
    have := key ![τ]
    rw [h0, map_zero] at this
    rw [Polynomial.eval_zero]
    exact this.symm
  obtain ⟨I, hI, h⟩ := MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hg
  refine ⟨I, hI, fun τ hτ => ?_⟩
  have := h ![τ] hτ
  rwa [key] at this
