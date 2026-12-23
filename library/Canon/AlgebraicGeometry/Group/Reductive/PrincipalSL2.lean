import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.AlgebraicGeometry.Group.Reductive.RootDatum
import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.AlgebraicGeometry.Group.Representation
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.RootSystem.Base


noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Fintype ι]

def coxeterNumber (b : P.Base) : ℕ :=
  1 + Finset.univ.sup fun i => (b.height i).toNat

def IsCharZeroOrGtTwiceCoxeter (b : P.Base) (k : Type*) [Field k] : Prop :=
  ringChar k = 0 ∨ 2 * b.coxeterNumber < ringChar k

end RootPairing.Base

section PrincipalSl2

variable {k 𝔤 : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] {Δ : Type*}

/-- The vectors `x i` are the root vectors of a pinning with Cartan subalgebra `𝔱`: each is a
nonzero vector in the root space of a linear form `α i` on `𝔱`, and the `α i` are a system of simple
roots, that is, they are linearly independent and every root of `𝔱` in `𝔤` is a sum of them or the
negative of such a sum. In characteristic `p` the coefficients of such a sum are read modulo `p`, so
that there this clause bounds the number of the `x i` but does not order the roots. -/
structure ComplementaryLemmas.IsLiePinning (𝔱 : LieSubalgebra k 𝔤) (x : Δ → 𝔤) : Prop where
  isCartanSubalgebra : 𝔱.IsCartanSubalgebra
  ne_zero : ∀ i, x i ≠ 0
  exists_simple : ∃ α : Δ → Module.Dual k 𝔱, LinearIndependent k α ∧
    (∀ (t : 𝔱) (i : Δ), ⁅(t : 𝔤), x i⁆ = α i t • x i) ∧
    ∀ (β : Module.Dual k 𝔱) (y : 𝔤), y ≠ 0 → (∀ t : 𝔱, ⁅(t : 𝔤), y⁆ = β t • y) →
      β ∈ AddSubmonoid.closure (Set.range α) ∨ -β ∈ AddSubmonoid.closure (Set.range α)

/-- The principal `sl₂`-triple `(h, x₊, x₋) = (h, e, f)` of a pinning `x` of the finite-dimensional
Lie algebra `𝔤` with Cartan subalgebra `𝔱`: the element `e` is the sum of the simple root vectors,
it is a principal nilpotent, `h` lies in `𝔱`, and the three satisfy the relations of `sl₂`. For the
Lie algebra of a reductive group in characteristic `0`, or `p > 2h`, the sum of the simple root
vectors is always a principal nilpotent; in characteristic `p` asking for it excludes those families
of root vectors that are simple modulo `p` only. The element `h = ⁅e, f⁆` lies in the derived
algebra.
See more: standard textbooks -/
structure IsPrincipalSl2Triple [Fintype Δ] (𝔱 : LieSubalgebra k 𝔤) (x : Δ → 𝔤) (h e f : 𝔤) :
    Prop where
  finiteDimensional : FiniteDimensional k 𝔤
  isLiePinning : ComplementaryLemmas.IsLiePinning 𝔱 x
  isPrincipalNilpotent : LieAlgebra.IsPrincipalNilpotent k e
  sum_eq : ∑ i, x i = e
  mem_cartan : h ∈ 𝔱
  lie_e_f : ⁅e, f⁆ = h
  lie_h_e_nsmul : ⁅h, e⁆ = 2 • e
  lie_h_f_nsmul : ⁅h, f⁆ = -(2 • f)

end PrincipalSl2
