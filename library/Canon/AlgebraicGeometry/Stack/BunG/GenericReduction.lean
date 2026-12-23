import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Comma.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The complement `X × Spec R ∖ Γ_x` of the graph of `x = {x_1, …, x_n} ⊆ X(R)`: the subfunctor of
`S`-points `(y, r)` such that at every field point `φ : S → K`, `y|_K ≠ x_i|_K` for all `i` (the
`S`-points of the open complement, `Γ_x` closed). For `x = ∅` it is all of `X × Spec R`.
See more: glc-ii-kac-moody-fle, §10.1.2, diagrams (10.2)-(10.3).
Catalogue: rt-con-global-hecke-groupoid. -/
def awayFromPoints (X : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) (xs : Finset (X.obj R)) :
    Subfunctor (relativePrestack (𝟭 _) X R) where
  obj S := {q | ∀ (K : CommAlgCat.{u} k) (φ : S ⟶ K), IsField K → ∀ x ∈ xs,
    X.map φ q.1 ≠ X.map (q.2 ≫ φ) x}
  map {S T} f q hq := by
    intro K φ hK x hx
    have h := hq K (f ≫ φ) hK x hx
    change X.map φ (X.map f q.1) ≠ X.map ((q.2 ≫ f) ≫ φ) x
    simpa only [Functor.map_comp_apply, Category.assoc] using h

/-- The global Hecke groupoid `Hecke^glob_{G,Ran}` at `x ∈ Ran(R)`: triples `(P₁, P₂, β)` of
`G`-bundles on `X × Spec R` and an isomorphism `β : P₁|_{X × Spec R ∖ Γ_x} ≅ P₂|_{X × Spec R ∖ Γ_x}`
(a morphism of torsors over the complement, automatically invertible); `h^← = Comma.fst`,
`h^→ = Comma.snd`. Morphisms are pairs of morphisms of bundles intertwining the `β`s.
See more: glc-ii-kac-moody-fle, §10.1.2, diagrams (10.2)-(10.3).
Catalogue: rt-con-global-hecke-groupoid. -/
abbrev GlobalHecke (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u)
    (R : CommAlgCat.{u} k) (xs : Finset (X.obj R)) : Type (u + 1) :=
  Comma (PrestackTorsor.pullbackFunctor (G := G) (awayFromPoints X R xs).ι)
    (PrestackTorsor.pullbackFunctor (G := G) (awayFromPoints X R xs).ι)

end AlgebraicGeometry
