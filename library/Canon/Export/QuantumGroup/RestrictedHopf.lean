/-
The Hopf algebra structure of the restricted quantum group over any commutative ring.
-/
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.IntegralHopf

/-!
# The restricted quantum group as a Hopf algebra over any commutative ring

For a Cartan datum of finite type, Lusztig's integral form `U_A` of the generic quantum group over
`ℚ(X)` is a free module over `A = ℤ[X, X⁻¹]`, and the coproduct, the counit and the antipode of
the quantum group restrict to it.  Its base change along `X ↦ ζ` is therefore a Hopf algebra over
every commutative ring, of any characteristic.

## Main definitions

* `Export.restrictedHopfAlgebra R B ζ hC`: this Hopf algebra structure on
  `QuantumGroup.RestrictedUq R B ζ`.
-/

namespace Export

open QuantumGroup

/-- The Hopf algebra structure of the restricted quantum group `U_ζ = B ⊗_A U_A` of a Cartan datum
of finite type, at a unit `ζ` of any commutative ring `B`: the base change along `X ↦ ζ` of the
Hopf algebra `U_A` over `A = ℤ[X, X⁻¹]`, whose coproduct, counit and antipode are the restrictions
of those of the generic quantum group.  So `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`
and `S K_μ = K_(-μ)`.

See more: sawin-roots-of-unity p.6
See more: sawin-roots-of-unity p.9
Convention: the coproduct of the cited page, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`; the datum is of finite type, any lattice datum, commutative ring and unit are allowed, and the structure is an argument to be supplied, not an instance. -/
@[reducible]
noncomputable def restrictedHopfAlgebra {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    {C : CartanDatum I} (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)
    (hC : C.IsFiniteType) : HopfAlgebra B (RestrictedUq R B ζ) :=
  RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC

end Export
