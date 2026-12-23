import Canon.HandleCalculus.Cosemisimple
import Canon.Hopf.Irreducible
import Canon.FurtherTheorems.HopfFrobeniusSchur
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Frobenius–Schur theorem for semisimple Hopf algebras in positive characteristic

Linchenko and Montgomery prove their theorem over every algebraically closed field whose
characteristic is not two. In positive characteristic the Hopf algebra has to be cosemisimple as
well.

* `frobeniusSchurIndicator_two_classification`: the values of the second indicator of an irreducible
  module.
* `trace_antipode_eq_sum_frobeniusSchurIndicator`: the trace of the antipode as a sum over the
  irreducible characters.
-/

namespace FurtherTheorems.HopfFrobeniusSchur

open Hopf

/-- Let `H` be a finite-dimensional semisimple Hopf algebra over an algebraically closed field `k`.
If `k` has positive characteristic `p`, suppose that `p ≠ 2` and that `H` is cosemisimple, which
says that the dual algebra `H*` is semisimple. An irreducible `H`-module `V` is finite-dimensional,
and its second indicator is `0`, `1` or `-1`. It is not zero exactly when `V` is isomorphic to the
dual module `V*`. It is `1` exactly when `V` has a non-degenerate symmetric invariant bilinear form,
and `-1` exactly when `V` has a non-degenerate skew-symmetric one.

Catalogue: qt-thm-w-part-hopf-frobenius-schur-2 -/
theorem frobeniusSchurIndicator_two_classification {k H V : Type*} [Field k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H)
    [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional k V ∧
      (frobeniusSchurIndicator 2 ρ = 0 ∨ frobeniusSchurIndicator 2 ρ = 1 ∨
        frobeniusSchurIndicator 2 ρ = -1) ∧
      (frobeniusSchurIndicator 2 ρ ≠ 0 ↔
        ∃ e : V ≃ₗ[k] Module.Dual k V, IsRepHom ρ (dualRep ρ) e.toLinearMap) ∧
      (frobeniusSchurIndicator 2 ρ = 1 ↔
        ∃ β : LinearMap.BilinForm k V,
          β.Nondegenerate ∧ (∀ v w, β w v = β v w) ∧ IsInvariantForm ρ β) ∧
      (frobeniusSchurIndicator 2 ρ = -1 ↔
        ∃ β : LinearMap.BilinForm k V,
          β.Nondegenerate ∧ (∀ v w, β w v = -β v w) ∧ IsInvariantForm ρ β) := sorry

/-- Let `H` be a finite-dimensional semisimple Hopf algebra over an algebraically closed field `k`.
If `k` has positive characteristic `p`, suppose that `p ≠ 2` and that `H` is cosemisimple, which
says that the dual algebra `H*` is semisimple. Then `H` has finitely many irreducible characters,
and the trace of the antipode, as a linear map from `H` to `H`, is the sum of `ν₂ χ * χ 1` over
them. Here `ν₂ χ` is the second indicator of a module `ρ χ` with character `χ`, whichever is chosen;
there is one by the definition of an irreducible character.

Catalogue: qt-thm-w-part-hopf-frobenius-schur-1 -/
theorem trace_antipode_eq_sum_frobeniusSchurIndicator {k H : Type*} [Field k] [IsAlgClosed k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H) :
    (irreducibleCharacters k H).Finite ∧
      ∀ (n : irreducibleCharacters k H → ℕ) (ρ : ∀ χ, H →ₐ[k] Module.End k (Fin (n χ) → k)),
        (∀ χ h, χ.1 h = LinearMap.trace k (Fin (n χ) → k) (ρ χ h)) →
          LinearMap.trace k H (HopfAlgebra.antipode k) =
            ∑ᶠ χ, frobeniusSchurIndicator 2 (ρ χ) * χ.1 1 := sorry

end FurtherTheorems.HopfFrobeniusSchur
