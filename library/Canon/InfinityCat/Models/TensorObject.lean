/-
Tensor products of two objects of a symmetric monoidal infinity-category, through coCartesian
edges.
-/
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Tensor products of two objects

For a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)`, an object `t` of `V` over `⟨1⟩`
is a tensor product of two objects `x` and `y` when some object of `V` over `⟨2⟩` is the source
of three `q`-coCartesian edges: one to `x` over `ρ¹`, one to `y` over `ρ²`, and one to `t` over
the map `⟨2⟩ → ⟨1⟩` that sends both points to the point.  Tests use this relation to say that a
functor sends a disjoint union to a tensor product.

* `InfinityCat.IsTensorProductOf q x y t`: the object `t` is a tensor product of `x` and `y`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- For a map `q : V ⟶ N(Fin_*)`, read as a symmetric monoidal infinity-category: the object
`t` of `V` is a tensor product of the objects `x` and `y`.  That is, some object of `V` over
`⟨2⟩` is the source of three `q`-coCartesian edges: `e₁` to `x` over the edge `ρ¹` from `⟨2⟩` to
`⟨1⟩`, `e₂` to `y` over `ρ²`, and `e` to `t` over the edge of the map `⟨2⟩ → ⟨1⟩` that sends
both points to the point.  This is a relation between three objects and not a function of `x`
and `y`: in a symmetric monoidal infinity-category they determine `t` up to equivalence
only. -/
def IsTensorProductOf {V : SSet.{u}} (q : V ⟶ NFin.{u}) (x y t : V _⦋0⦌) : Prop :=
  ∃ e e₁ e₂ : V _⦋1⦌,
    IsCoCartesianEdge q e ∧ IsCoCartesianEdge q e₁ ∧ IsCoCartesianEdge q e₂ ∧
    V.δ 1 e₁ = V.δ 1 e ∧ V.δ 1 e₂ = V.δ 1 e ∧
    q.app _ e = (NFin.fold 2).edge ∧ q.app _ e₁ = (NFin.rho 2 0).edge ∧
    q.app _ e₂ = (NFin.rho 2 1).edge ∧ V.δ 0 e = t ∧ V.δ 0 e₁ = x ∧ V.δ 0 e₂ = y

end InfinityCat
