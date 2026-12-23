import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Algebra.Rat
import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Monoidal
import Canon.Lie.InvariantTensor
import Canon.Lie.PolynomialFormula

/-!
# Drinfeld associators of a Lie algebra with a symmetric invariant tensor

For a Lie algebra `g` with a symmetric invariant tensor `t`, a Drinfeld associator is an
invariant series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` that starts with `1 + (ℏ² / 24) [t₁₂, t₂₃]`, satisfies
the pentagon relation, and makes the category of topologically free `g`-modules over `k[[ℏ]]`
a braided monoidal category, with `Φ` as associativity constraint and with the exchange of
factors composed with `exp(ℏ t / 2)` as braiding.

## Main definitions

* `LieAlgebra.IsDrinfeldAssociator k g t Φ`: the series `Φ` is a Drinfeld associator of
  `(g, t)`.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LieAlgebra

/-- The series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` is a Drinfeld associator of the Lie algebra `g` with the
symmetric invariant tensor `t`: the tensor `t` in `g ⊗ g` is symmetric and invariant under the
adjoint action of `g`; the coefficients of `Φ` are invariant under the diagonal adjoint action
of `g`; `Φ` is `1 + (ℏ² / 24) [t₁₂, t₂₃]` modulo `ℏ³`; it satisfies the pentagon relation
`Φ₂₃₄ · (id ⊗ Δ ⊗ id)(Φ) · Φ₁₂₃ = (id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ)` in `U(g)^{⊗ 4}[[ℏ]]`; and the
category of topologically free `g`-modules over `k[[ℏ]]` has a monoidal structure in which the
action of `Φ` is the associativity constraint, in the sense of
`TopologicallyFreeLieModule.IsDrinfeldMonoidal k g Φ`, and is braided with the braiding
morphisms `TopologicallyFreeLieModule.braidHom k g t`, the exchange of the two factors composed
with the action of `exp(ℏ t / 2)`.

See more: egno-tensor-categories p.285 -/
structure IsDrinfeldAssociator (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type u) [LieRing g]
    [LieAlgebra k g] (t : g ⊗[k] g)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The tensor `t` is symmetric and invariant. -/
  symmInvariant : IsSymmInvariantTensor k t
  /-- The coefficients of `Φ` are invariant. -/
  invariant :
    ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3
  /-- The constant term of `Φ` is `1`. -/
  coeff_zero : PowerSeries.coeff 0 Φ = 1
  /-- The coefficient of `ℏ` in `Φ` is `0`. -/
  coeff_one :
    PowerSeries.coeff 1 Φ = 0
  /-- The coefficient of `ℏ²` in `Φ` is `[t₁₂, t₂₃] / 24`. -/
  coeff_two :
    PowerSeries.coeff 2 Φ = algebraMap ℚ k (1 / 24) •
      (UniversalEnvelopingAlgebra.legPair k g 3 0 1 t *
          UniversalEnvelopingAlgebra.legPair k g 3 1 2 t -
        UniversalEnvelopingAlgebra.legPair k g 3 1 2 t *
          UniversalEnvelopingAlgebra.legPair k g 3 0 1 t)
  /-- The pentagon relation. -/
  pentagon :
    PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ
  /-- The constraints of `Φ` and the braiding of `t` make the category of topologically free
  modules a braided monoidal category. -/
  braided :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      TopologicallyFreeLieModule.IsDrinfeldMonoidal k g Φ M ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (TopologicallyFreeLieModule.braidHom k g t X Y)

end LieAlgebra
