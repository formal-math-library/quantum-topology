import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# ∞-groupoids

An ∞-groupoid, or `(∞, 0)`-category, is a space in the sense of a Kan complex: a simplicial set in
which every horn has a filler.
-/

universe u

open CategoryTheory Simplicial

/-- An ∞-groupoid, or `(∞, 0)`-category: a space, understood as a Kan complex, that is, a
simplicial set `X` such that for all `n ≥ 1` and all `0 ≤ k ≤ n` every map from the horn
`Λ[n, k]` to `X` extends to the standard simplex `Δ[n]`. (Below `n` stands for `n - 1`.)

See more: calaque-scheimbauer-infinity-n-cobordisms p.4
See more: calaque-scheimbauer-infinity-n-cobordisms p.3 -/
def SSet.IsInfinityGroupoid (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)) (σ₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ X),
    ∃ σ : Δ[n + 1] ⟶ X, σ₀ = Λ[n + 1, k].ι ≫ σ
