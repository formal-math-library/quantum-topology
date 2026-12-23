/-
Natural equivalences between maps of simplicial sets over a common base.
-/
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence

/-!
# Natural equivalences over a base

Two maps `F, G : C ⟶ D` of simplicial sets are equivalent over a base `S`, for an inner
fibration `q : D ⟶ S`, when there is a natural transformation from `F` to `G` that lies over
the identity transformation of the base and each of whose components is an equivalence in the
fibre of `q` that contains it.  For symmetric monoidal ∞-categories over the nerve of pointed
finite sets this is the equivalence of symmetric monoidal functors, and of algebras over an
∞-operad.

## Main definition

* `InfinityCat.AreNaturallyEquivalentOver q F G`: the maps `F` and `G` from `C` to `D` are
  naturally equivalent over the base of the inner fibration `q : D ⟶ S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- The maps `F` and `G` from `C` to `D` are *naturally equivalent over `S`*: the map
`q : D ⟶ S` is an inner fibration and there is a natural equivalence from `F` to `G` over `S`.
That is, there is a map `h : C ⊗ Δ[1] ⟶ D` that restricts to `F` over the vertex `0` of `Δ[1]`
and to `G` over the vertex `1`, whose composite with `q` does not depend on the factor `Δ[1]`,
and all of whose component edges are equivalences in the fibres: for every vertex `k` of `C`
the component at `k` is an edge of the ∞-category `fibre q (q (F k))` and is invertible there.

As `q` is an inner fibration, each fibre is an ∞-category, so that an edge of it is invertible
exactly when it is an isomorphism of its homotopy category, and the maps over `S` from `C` to
`D` form an ∞-category.  A transformation over `S` whose components are equivalences in the
fibres is an equivalence of that ∞-category (Cisinski, Corollary 3.5.12), whose full
subcategories include the symmetric monoidal functors and the algebras over an ∞-operad when
`S` is the nerve of pointed finite sets.  Over a point `F` and `G` are naturally equivalent as
maps to an ∞-category.

See more: standard textbooks
Convention: equivalence in the ∞-category Fun_S(C, D) of maps over S for an inner fibration q (Lurie HA 2.1.2.7), expressed by its pointwise criterion, equivalences in the fibres (Cisinski 3.5.12); for q not an inner fibration, outside that domain, it is false. -/
def AreNaturallyEquivalentOver (q : D ⟶ S) (F G : C ⟶ D) : Prop :=
  InnerFibration q ∧
    ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
      ∀ k : C _⦋0⦌, ∃ e : (fibre q ((F ≫ q).app _ k) : SSet.{u}) _⦋1⦌,
        e.1 = yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h) ∧ IsInvertibleEdge (Edge.mk' e)

end InfinityCat
