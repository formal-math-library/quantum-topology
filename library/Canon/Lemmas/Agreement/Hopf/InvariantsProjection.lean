/-
The action of a normalised integral projects a representation onto its invariants.
-/
import Canon.Agreement.Hopf.FirstFormula
import Canon.Hopf.Integral
import Mathlib.LinearAlgebra.Projection

/-!
# The projection onto the invariants

Let `Λ` be a left integral of counit `1` in a bialgebra `A`. In every representation `ρ` of `A`
the operator `ρ Λ` has the invariants as its image and is the identity on them.

* `RefAgreement.Hopf.isProj_invariants_of_isLeftIntegral`: `ρ Λ` is a projection onto the
  invariants of `ρ`.
-/

open Coalgebra

namespace RefAgreement.Hopf

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V]

/-- A left integral of counit `1` acts on every representation as a projection onto the
invariants. -/
theorem isProj_invariants_of_isLeftIntegral (ρ : A →ₐ[R] Module.End R V) {Λ : A}
    (hΛ : _root_.Hopf.IsLeftIntegral R Λ) (h1 : counit (R := R) Λ = 1) :
    LinearMap.IsProj (invariants ρ) (ρ Λ) where
  map_mem x h := by
    rw [← Module.End.mul_apply, ← map_mul, hΛ h, map_smul, LinearMap.smul_apply]
  map_id x hx := by rw [hx Λ, h1, one_smul]

end RefAgreement.Hopf
