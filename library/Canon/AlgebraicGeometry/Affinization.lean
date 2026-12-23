import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# The affine closure of a scheme

The affine closure of a scheme `Y` is the spectrum of its ring of regular functions
`O(Y) = Γ(Y, O_Y)`.  It is an affine scheme, it receives the canonical morphism
`Y.toSpecΓ : Y ⟶ Spec Γ(Y, ⊤)`, and every morphism from `Y` to an affine scheme factors through
it in exactly one way.
-/

universe u

namespace AlgebraicGeometry.Scheme

/-- The *affine closure* of a scheme `Y`: the affine scheme `Spec O(Y)`, the prime spectrum of the
ring `O(Y) = Γ(Y, O_Y)` of regular functions on `Y`, that is, of the global sections of its
structure sheaf.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-cluster-ensembles p.4 -/
noncomputable def affinization (Y : Scheme.{u}) : Scheme.{u} :=
  Spec Γ(Y, ⊤)

end AlgebraicGeometry.Scheme
