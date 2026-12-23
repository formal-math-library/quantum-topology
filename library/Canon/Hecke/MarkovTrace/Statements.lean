import Canon.Hecke.MarkovTrace
import Mathlib.Analysis.Complex.Basic

/-!
# Existence and uniqueness of Markov traces on the tower of Hecke algebras
-/

namespace HeckeAlgebraB

/-- For every complex `q` with `1 + q ≠ 0` and every complex `η` there is exactly one Markov
trace on the inductive limit of the tower of type `A` Hecke algebras with parameter `q` (the
direct limit of the algebras `HeckeAlgebraB ℂ (q - 1) q n` along the standard maps) whose value on
the first idempotent generator is `η`: a Markov trace exists for every `η` and is determined by
`η`, its value on the first idempotent generator.

Catalogue: qt-thm-existence-of-markov-traces-on-the-hecke-algebra-tower-jones
First proved or stated (we believe): Ocneanu (1985), in A new polynomial invariant of knots and links; Jones (1987), Hecke algebra representations of braid groups and link polynomials. -/
theorem existsUnique_isMarkovTrace (q : ℂ) (hq : 1 + q ≠ 0) (η : ℂ) :
    ∃! Tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q Tr ∧
        Tr (DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) 2
          (idem q 0)) = η := sorry

end HeckeAlgebraB
