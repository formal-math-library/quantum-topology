import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The mapping space of two objects of an ∞-category

For two objects `x` and `y` of an ∞-category `X`, the simplicial set `X(x, y)` of maps from `x`
to `y` is the fibre over `(x, y)` of the source and target map from the simplicial set of arrows
of `X` to `X × X`.

## Main definitions

* `SSet.mapSpace X x y`: the mapping space `X(x, y)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- The mapping space `X(x, y)` of maps from the object `x` to the object `y` of the
∞-category `X`: the fibre product `Δ⁰ ×_{X × X} Hom(Δ¹, X)` of the map
`(s, t) : Hom(Δ¹, X) ⟶ X × X`, whose components evaluate an arrow at the vertices `0` and `1`
of `Δ¹`, with the map `(x, y) : Δ⁰ ⟶ X × X`. Here `Hom(Δ¹, X)` is the internal hom of
simplicial sets, and evaluation at a vertex `v` of `Δ¹` is the evaluation map
`Δ¹ × Hom(Δ¹, X) ⟶ X` of the internal hom restricted to `{v} × Hom(Δ¹, X)`. The projections to
`Δ⁰` and to `Hom(Δ¹, X)` are those of the fibre product.

See more: Lurie, Kerodon, Construction 4.6.1.1 (Tag 01J5); Riehl–Verity, The comprehension construction,
arXiv:1706.10023, Definition 7.1.1
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.133.
See more: Lurie, Kerodon, Construction 4.6.1.1 (Tag 01J5); Riehl–Verity, The comprehension construction,
arXiv:1706.10023, Definition 7.1.1
Original citation: Riehl (2014), Categorical homotopy theory, p.230.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2, after Remark 1.2.2.5; Riehl–Verity,
The comprehension construction, arXiv:1706.10023, Definition 7.1.1
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.132.
See more: Lurie, Kerodon, Construction 4.6.1.1 (Tag 01J5); Riehl–Verity, The comprehension construction,
arXiv:1706.10023, Definition 7.1.1
Convention: defined for every simplicial set `X`, as the chosen fibre product of simplicial sets; for a quasi-category `X` it is the source's `X(x, y)`. -/
noncomputable def mapSpace (X : SSet.{u}) (x y : X _⦋0⦌) : SSet.{u} :=
  pullback
    (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X) :
      (ihom Δ[1]).obj X ⟶ X ⊗ X)
    (lift (const x) (const y) : Δ[0] ⟶ X ⊗ X)

end SSet
