/-
The double bracket and the self-intersection map transferred to series.
-/
import Canon.GoldmanTuraev.CyclicSeries
import Canon.GoldmanTuraev.Expansion.BasedOperations

/-!
# Transferred operations of based loops

An expansion turns the operations of based loops into operations on series in the letters
`x₁, …, xₙ`.

## Main definitions

* `FurtherTheory.CarriesDoubleBracket θ T`: the transferred double bracket `κ_θ` is `T`.
* `FurtherTheory.CarriesSelfIntersectionMap θ T`: the transferred self-intersection map `μ_θ`
  is `T`.
-/

noncomputable section

namespace FurtherTheory

open GoldmanTuraev GradedCompletion KV

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n}

/-- The homomorphism `θ` **carries the double bracket** `κ` of based loops to `T`: the bilinear map
`T` of series is continuous and takes the pair of `θ(x)` and `θ(y)` to `(θ ⊗ θ)(κ(x, y))`, for all
loops `x`, `y`.  So `T` is the transferred double bracket `κ_θ` of an expansion `θ`.

See more: akkn-goldman-turaev-lie p.27
Convention: `κ_θ = T` as a predicate; an element of the completed square of series is its family of coefficients at pairs of words, and a map of it is continuous if each coefficient of a value depends on finitely many coefficients of either argument. -/
def CarriesDoubleBracket (θ : P.Pi →* Ass K (Fin n))
    (T : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)) : Prop :=
  ∃ κ, IsDoubleBracket K κ ∧
    (∀ x y u v, T (θ x) (θ y) (u, v) =
      (κ x y).sum fun z r => r * (Ass.coeff u (θ z.1) * Ass.coeff v (θ z.2))) ∧
    ∀ u v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, ∀ b,
      T a b (u, v) = 0 ∧ T b a (u, v) = 0

/-- The homomorphism `θ` **carries the self-intersection map** `μ` of based loops to `T`: the linear
map `T` of series is continuous and takes `θ(x)` to `(|θ| ⊗ θ)(μ(x))`, for all loops `x`.  So `T`
is the transferred map `μ_θ` of an expansion `θ`.

See more: akkn-goldman-turaev-lie p.27
Convention: `μ_θ = T` as a predicate; the free loops of `μ(x)` are read on based loops, whose choice does not matter, and continuity is as for `κ_θ`. -/
def CarriesSelfIntersectionMap (θ : P.Pi →* Ass K (Fin n))
    (T : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)) : Prop :=
  ∃ μ, IsSelfIntersectionMap K μ ∧
    (∀ x (l : P.Pi × P.Pi →₀ K), l.mapDomain (Prod.map P.classOf id) = μ x → ∀ c v,
      T (θ x) (c, v) = l.sum fun z r => r * (Ass.cyclicClass (θ z.1) c * Ass.coeff v (θ z.2))) ∧
    ∀ c v, ∃ m, ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) m, T a (c, v) = 0

end FurtherTheory

end
