import Canon.GarsideBaxter.CategoryO

/-!
# Limits of normalised characters

The normalised character of an object `V` of category `O` with a unique ℓ-weight of maximal weight
`λ` is `[-λ] χ(V)`: its coefficient at a weight `ω` is the dimension of the weight space of
`λ + ω`. A sequence of normalised characters has a limit, as formal series, when each coefficient
is eventually constant.

## Main definition

* `GarsideBaxter.Borel.IsLimitOfNormalizedCharacters`: the limit of a sequence of normalised
  characters.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- `χ` is the **limit of the normalised characters** `[-top k] χ(V k)` as `k → ∞`: each `V k` is
an object of category `O`, `top k` is the weight of exactly one of its ℓ-weights and every weight
of `V k` lies below it; and for every weight `ω`, the dimension of the weight space of `V k` of
weight `top k + ω` is `χ ω` for all large enough `k`.

See more: frenkel-hernandez-baxter-s-relations p.11 ; frenkel-hernandez-baxter-s-relations p.17
Convention: weights are written multiplicatively; the unique maximal weight of an object of `O` is its greatest one; the normalised character is asked for at every `k`; the limit is that of formal series, taken coefficient by coefficient. -/
def IsLimitOfNormalizedCharacters (V : ℕ → ModuleCat.{0} (borel C q)) (top : ℕ → I → ℂˣ)
    (χ : (I → ℂˣ) → ℤ) : Prop :=
  (∀ k, IsCategoryO C q (V k) ∧
    (∃! Ψ : I → PowerSeries ℂ, lWeightSpace C q (V k) Ψ ≠ ⊥ ∧
      ∀ i, PowerSeries.constantCoeff (Ψ i) = (top k i : ℂ)) ∧
    ∀ ω : I → ℂˣ, weightSpace C q (V k) ω ≠ ⊥ → ω ∈ weightsBelow C q (top k)) ∧
  ∀ ω : I → ℂˣ, ∃ K : ℕ, ∀ k ≥ K, character C q (V k) (top k * ω) = χ ω

end Borel

end GarsideBaxter
