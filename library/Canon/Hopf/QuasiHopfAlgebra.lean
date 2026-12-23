import Canon.Hopf.QuasiBialgebra

/-!
# Quasi-Hopf algebras

A quasi-Hopf algebra is a quasi-bialgebra that admits an antipode `(S, α, β)` with `S`
bijective. This file bundles the structure, with the axioms of an antipode written out; the
tests treat Hopf algebras, function algebras of finite groups with a 3-cocycle, and function
algebras of monoids that are not groups.
-/

namespace Hopf

universe u v

/-- A quasi-Hopf algebra structure on a `k`-algebra `H`: a quasi-bialgebra structure
`(Δ, ε, Φ)` on `H` that admits at least one antipode `(S, α, β)` whose map `S` is bijective.
An antipode consists of a unital antihomomorphism `S : H → H` and elements `α`, `β` of `H` with
`∑ S a₁ * α * a₂ = ε a • α`, `∑ a₁ * β * S a₂ = ε a • β`, `∑ Φ¹ * β * S Φ² * α * Φ³ = 1` and
`∑ S Φ̄¹ * α * Φ̄² * β * S Φ̄³ = 1`, where `Δ a = ∑ a₁ ⊗ a₂`, `Φ = ∑ Φ¹ ⊗ Φ² ⊗ Φ³` and
`Φ⁻¹ = ∑ Φ̄¹ ⊗ Φ̄² ⊗ Φ̄³`. The antipode is not part of the structure: only its existence is
asked.

The ground ring `k` may be any commutative ring; over a field this is the usual notion.
See more: egno-tensor-categories p.130
See more: egno-tensor-categories p.129 -/
structure QuasiHopfAlgebra (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H]
    extends QuasiBialgebra k H where
  /-- There is an antipode `(S, α, β)` with `S` bijective. -/
  exists_antipode : ∃ (S : H →ₗ[k] H) (α β : H),
    S 1 = 1 ∧ (∀ a b : H, S (a * b) = S b * S a) ∧
    (∀ a : H, mulInsertTwo S α LinearMap.id (comul a) = counit a • α) ∧
    (∀ a : H, mulInsertTwo LinearMap.id β S (comul a) = counit a • β) ∧
    mulInsertThree LinearMap.id β S α LinearMap.id associator.val = 1 ∧
    mulInsertThree S α LinearMap.id β S associator⁻¹.val = 1 ∧
    Function.Bijective S

end Hopf
