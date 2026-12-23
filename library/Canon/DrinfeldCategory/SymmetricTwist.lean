import Canon.Lie.LegPair

/-!
# Twisting a series of `U(g)^{⊗ 3}[[ℏ]]` by a symmetric invariant element

For a Lie algebra `g`, a symmetric invariant twist is a series `J` in `U(g)^{⊗ 2}[[ℏ]]` that
starts with `1`, is fixed by the exchange of the two tensor factors, commutes with the
coproducts of the elements of `g` and becomes `1` when the counit is applied in either factor.  It twists a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`, a Drinfeld
associator for example, into `Φ^J = J₂₃ · (id ⊗ Δ)(J) · Φ · (Δ ⊗ id)(J)⁻¹ · J₁₂⁻¹`.

## Main definitions

* `LieAlgebra.associatorTwist k g J Φ`: the twist `Φ^J` of `Φ` by `J`.
* `LieAlgebra.IsSymmTwistOf k g Φ' Φ`: the series `Φ'` is the twist of `Φ` by some symmetric
  invariant twist `J`, a condition spelled out by `LieAlgebra.IsSymmInvariantTwist k g J`.
-/

open scoped TensorProduct

namespace LieAlgebra

open UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The series `J` in `U(g)^{⊗ 2}[[ℏ]]` is a symmetric invariant twist: its constant term is
`1 ⊗ 1`, so that `J` is invertible; it is symmetric, `J₂₁ = J`, where `J₂₁` is `J` with its two
tensor factors exchanged; it is `g`-invariant, that is, it commutes with the coproduct
`Δ(x) = x ⊗ 1 + 1 ⊗ x` of every element `x` of `g`, taken as a constant series; and it is
counital, `(ε ⊗ id)(J) = 1 = (id ⊗ ε)(J)`.  These are the elements by which
`LieAlgebra.IsSymmTwistOf` twists. -/
def IsSymmInvariantTwist
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) : Prop :=
  PowerSeries.coeff 0 J = 1 ∧
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom J = J ∧
    (∀ x : g, Commute J (PowerSeries.C (comul k g (ι k x)))) ∧
    ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom J = 1

/-- The twist `Φ^J = J₂₃ · (id ⊗ Δ)(J) · Φ · (Δ ⊗ id)(J)⁻¹ · J₁₂⁻¹` of a series `Φ` in
`U(g)^{⊗ 3}[[ℏ]]` by a series `J` in `U(g)^{⊗ 2}[[ℏ]]`, where `J₁₂ = J ⊗ 1`, `J₂₃ = 1 ⊗ J` and
the coproduct `Δ` of `U(g)` acts on the coefficients.  In the source `Φ` is a Drinfeld
associator and `J` is a symmetric invariant twist.

Convention: the inverses are `Ring.inverse`, which is `0` on a series that is not invertible, so for such `J`, outside the source's domain, the twist is `0`; a series with constant term `1`, as every symmetric invariant twist, is invertible. The formula is taken for every series `Φ`.

See more: le-murakami-universal-vk p.13
See more: le-murakami-universal-vk p.14
See more: egno-tensor-categories p.285
See more: le-murakami-universal-vk p.13 -/
noncomputable def associatorTwist
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J *
    PowerSeries.map (comulAt k g 1).toRingHom J * Φ *
    Ring.inverse (PowerSeries.map (comulAt k g 0).toRingHom J) *
    Ring.inverse (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J)

/-- The series `Φ'` differs from the series `Φ` by a symmetric invariant twist: `Φ'` is the
twist `Φ^J = J₂₃ · (id ⊗ Δ)(J) · Φ · (Δ ⊗ id)(J)⁻¹ · J₁₂⁻¹` of `Φ` by some symmetric invariant
twist `J`: a series with constant term `1 ⊗ 1` that is symmetric, invariant and counital in
each factor.  The source says this of two Drinfeld associators.

Convention: `J` is counital in each factor, as Le and Murakami require; the relation is taken for all series of `U(g)^{⊗ 3}⟦ℏ⟧`, not only for Drinfeld associators; it is an equivalence relation, so "one is the twist of the other" does not depend on the order.

See more: le-murakami-universal-vk p.13
See more: le-murakami-universal-vk p.14
See more: egno-tensor-categories p.285
See more: le-murakami-universal-vk p.13 -/
def IsSymmTwistOf (Φ' Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    Prop :=
  ∃ J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
    IsSymmInvariantTwist k g J ∧ Φ' = associatorTwist k g J Φ

end LieAlgebra
