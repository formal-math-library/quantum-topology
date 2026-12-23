import Canon.InfinityCat.Adjunction

/-!
# Exchange maps of squares of left adjoints

A square of functors between infinity-categories whose horizontal functors have right adjoints,
filled by a natural transformation, gives a natural transformation between the two composites
through the right adjoints: its exchange map, also called the base change map or the mate.

## Main definitions

* `InfinityCat.IsExchangeMap`: a natural transformation is the exchange map of a square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- Let `F` be left adjoint to `G`, let `F'` be left adjoint to `G'`, and let `α` be a natural
transformation from `a` followed by `F'` to `F` followed by `b`.  A natural transformation `d`
from `G` followed by `a` to `b` followed by `G'` is the *exchange map* of this square if it
corresponds under the second adjunction to the composite of `α` with the first counit: as natural
transformations from `G ≫ a ≫ F'` to `b`, the composite of `α` whiskered with `G` and the counit
of the first adjunction whiskered with `b` is homotopic to the composite of `d` whiskered with
`F'` and the counit of the second adjunction whiskered with `b`.  The composites are exhibited by
two prisms with a common side.  For pullbacks along a commutative square of spaces, with their
right adjoints the pushforwards, this is the base change map `g^* f_* → f'_* g'^*`.

See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: the square is filled by any natural transformation, which in the source is the equivalence of the two composite pullbacks; the map is given as a condition on a natural transformation, which determines it up to homotopy. -/
def IsExchangeMap (adj : Adjunction F G) (adj' : Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (α : C.obj ⊗ Δ[1] ⟶ D'.obj) (d : D.obj ⊗ Δ[1] ⟶ C'.obj) : Prop :=
  ι₀ ≫ α = a.hom ≫ F'.hom ∧ ι₁ ≫ α = F.hom ≫ b.hom ∧
    ι₀ ≫ d = G.hom ≫ a.hom ∧ ι₁ ≫ d = b.hom ≫ G'.hom ∧
    ∃ σ τ : D.obj ⊗ Δ[2] ⟶ D'.obj,
      (D.obj ◁ stdSimplex.δ 2) ≫ σ = (G.hom ▷ Δ[1]) ≫ α ∧
        (D.obj ◁ stdSimplex.δ 0) ≫ σ = adj.counit ≫ b.hom ∧
        (D.obj ◁ stdSimplex.δ 2) ≫ τ = d ≫ F'.hom ∧
        (D.obj ◁ stdSimplex.δ 0) ≫ τ = (b.hom ▷ Δ[1]) ≫ adj'.counit ∧
        (D.obj ◁ stdSimplex.δ 1) ≫ σ = (D.obj ◁ stdSimplex.δ 1) ≫ τ

end InfinityCat
