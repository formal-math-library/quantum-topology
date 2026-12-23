import Canon.InfinityCat.Simplices

/-!
# Strongly initial vertices of a simplicial set

A vertex `x` of a simplicial set `X` is strongly initial when every map `∂Δ[n] ⟶ X` with
`n ≥ 1` whose vertex `0` is `x` extends over `Δ[n]`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A vertex `x` of a simplicial set `X` is *strongly initial* if, for every `n ≥ 1`, each map
`∂Δ[n] ⟶ X` sending the vertex `0` to `x` extends to a map `Δ[n] ⟶ X`.  This is the dual of
the lifting form of strong finality.

See more: lurie-htt p.63 -/
def IsStronglyInitial {X : SSet.{u}} (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X), σ.app _ (boundaryVertex n 0) = x →
    ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = σ

end InfinityCat
