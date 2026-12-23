/-
The proof that a homogeneous semisimple cohomological field theory is fixed by its genus-zero part.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT.Statements
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Proofs.Classification
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Givental.Target

/-!
# Semisimple cohomological field theories: Givental's conjecture

## Main results

* `UnitalCohFT.omega_eq_of_isHomogeneous_of_genusZero_eq_proved`.
-/

namespace UnitalCohFT

open ModuliIntersectionData StableMappingClass.Recon

/-- **Givental's conjecture.**

Route: that of Teleman.  Both theories are reconstructed from their common part of degree zero,
which is his Theorem 1 (`exists_rMatrix_of_gluingCalculus` with `forgetFacts_of_isDeligneMumford`,
`gluingBaseChange_of_isDeligneMumford` and `gluingCalculus_of_isDeligneMumford`).  What he takes for
it from Harer, Madsen and Weiss, and Looijenga, namely that the classes `κ` and `ψ` generate freely
in low degrees on smooth curves of large genus, is `exists_isFreeUpTo_of_isDeligneMumford`.
Departure: he quotes from Dubrovin and Givental that the differential equation for the `R`-matrix
has only one solution invariant under the Euler field.  Here the two matrices are compared at the
least power where they differ: genus zero makes the difference diagonal in the frame of idempotents
and homogeneity makes it vanish, read off on smooth curves with two points in large genus
(`omega_eq_of_facts`, `strataFacts_of_isDeligneMumford`), where the powers of `ψ₁` are independent
of the other monomials. -/
theorem omega_eq_of_isHomogeneous_of_genusZero_eq_proved :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (F F' : UnitalCohFT M V) (grading : ℂ → Submodule ℂ V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
        F'.pairing = F.pairing → F'.unit = F.unit → IsGradingOperator grading μ →
        F.IsEven → F'.IsEven → F.IsHomogeneous μ δ r → F'.IsHomogeneous μ δ r →
        F.IsSemisimple → (∀ n, 3 ≤ n → F.omega 0 n = F'.omega 0 n) →
        ∀ g n, 2 < 2 * g + n → F.omega g n = F'.omega g n :=
  have hfree := hasFreeClasses_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford) fun _ => gluingCalculus_of_isDeligneMumford
  have hrec := exists_rMatrix_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford) fun _ => gluingCalculus_of_isDeligneMumford
  have h := omega_eq_of_exists_rMatrix (fun _ => psiGluingFacts_of_isDeligneMumford)
    (fun _ => forgetFacts_of_isDeligneMumford) (fun M hM => (hfree M hM).exists_free) hrec.2
  ⟨h.1, fun M hM V _ _ _ F F' grading μ δ r hp hu hg =>
    h.2 M hM V F F' grading μ δ r hp hu hg.1 hg.2⟩

end UnitalCohFT
