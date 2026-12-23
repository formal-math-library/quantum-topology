/-
The step from the cyclotomic quotient of one strand less.
-/
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.CyclotomicResolution
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Retract

/-!
# The step of the induction on the number of strands

A finite-dimensional module of weight `μ` killed by a cyclotomic polynomial whose loop of colour
`i` has negative degree is a retract of the cokernel in the short resolution, so its projective
dimension exceeds that of the modules of one strand less by one at most.

## Main statements

* `FloerLinks.Webster.QuiverHecke.hasProjectiveDimensionLT_of_bottom`
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon Canon.KLR Canon.KLR.SizeAlgebra CategoryTheory
open scoped TensorProduct

universe u v

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {n : ℕ} {a : I → Polynomial k} {i : I}

/-- **The step**: a module killed by a cyclotomic polynomial with a loop of negative degree has
projective dimension at most one more than the modules of one strand less. -/
theorem hasProjectiveDimensionLT_of_bottom (ha : ∀ j, ∃ N, a j = Polynomial.X ^ N)
    (μ : SizeWeight I (n + 1)) (hd : loopDegree D a i μ.1 < 0) {S : Type (max u v)} [Ring S]
    [Algebra k S] (Z : Set S) (b : ℕ)
    (hY : HasNilpotentBound k (S ⊗[k] SizeAlgebra P n) (withDots P Z n) (b + 1))
    (M : Type (max u v)) [AddCommGroup M] [Module (S ⊗[k] SizeAlgebra P (n + 1)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) M] [FiniteDimensional k M]
    (hM : ∀ z ∈ withDots P Z (n + 1), IsNilpotent (Algebra.lsmul k k M z))
    (hμ : ∀ x : M, ((1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ) • x = x)
    (hbot : ∀ x : M, ((1 : S) ⊗ₜ[k] bottom (n := n + 1) P a) • x = 0) :
    HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P (n + 1)) M) (b + 2) := by
  have hY' := hY (restricted (rightStrand P S n i) M) (by
    rintro _ (⟨z, hz, rfl⟩ | ⟨c, rfl⟩)
    · refine isNilpotent_lsmul_restricted (b := z ⊗ₜ[k] (1 : SizeAlgebra P (n + 1))) ?_
        (hM _ (Or.inl ⟨z, hz, rfl⟩))
      rw [baseChangeMap_tmul, show rightStrand P S n i 1 = 1 ⊗ₜ lastColour P n i 1 from rfl,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    · rcases lt_or_ge c n with hc | hc
      · refine isNilpotent_lsmul_restricted (b := (1 : S) ⊗ₜ[k] X P c) ?_ (hM _ (Or.inr ⟨c, rfl⟩))
        rw [baseChangeMap_tmul, show rightStrand P S n i 1 = 1 ⊗ₜ lastColour P n i 1 from rfl,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, lastColour_one, lastColour_apply,
          addStrand_X hc]
      · dsimp only
        rw [X_out hc, TensorProduct.tmul_zero, map_zero]
        exact IsNilpotent.zero)
  obtain ⟨C, _, _, _, _, r, f, hC, hCbot, hr, hf, hfS⟩ :=
    exists_resolution_of_bottom (P := P) (a := a) ha i hbot b hY'
  have hmonic : (a i).Monic := by
    obtain ⟨N, hN⟩ := ha i
    rw [hN]
    exact Polynomial.monic_X_pow N
  obtain ⟨s, hs⟩ := exists_section_of_loopDegree_neg hmonic μ hd hμ hbot hCbot r f hr hf hfS
  exact hasProjectiveDimensionLT_of_retract s r hs _ hC

end FloerLinks.Webster.QuiverHecke

end
