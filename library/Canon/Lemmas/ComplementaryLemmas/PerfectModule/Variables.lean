import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Variables

open MvPolynomial

namespace ComplementaryLemmas

/-- The ideal of the variables of a polynomial ring in infinitely many variables is not finitely
generated. -/
theorem not_fg_idealOfVars (σ R : Type*) [Infinite σ] [CommRing R] [Nontrivial R] :
    ¬ (idealOfVars σ R).FG := by
  classical
  rintro ⟨S, hS⟩
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (S.biUnion vars)
  have h0 : idealOfVars σ R ≤ RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => constantCoeff_X R i)
  have h : idealOfVars σ R ≤ RingHom.ker (eval (Pi.single N 1) : MvPolynomial σ R →+* R) := by
    rw [← hS]
    refine Ideal.span_le.2 fun p hp => ?_
    have h1 : eval (Pi.single N 1) p = constantCoeff p :=
      eval₂Hom_eq_constantCoeff_of_vars _ fun i hi => Pi.single_eq_of_ne (fun h : i = N => hN
        (Finset.mem_biUnion.2 ⟨p, hp, h ▸ hi⟩)) _
    exact h1.trans (h0 (hS ▸ Ideal.subset_span hp))
  have h1 := h (Ideal.subset_span ⟨N, rfl⟩)
  rw [RingHom.mem_ker, eval_X, Pi.single_eq_same] at h1
  exact one_ne_zero h1

end ComplementaryLemmas
