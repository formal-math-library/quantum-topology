/-
The homotopy coherent diagrams that are spatial refinements of a diagram in the Burnside
category.
-/
import Canon.Burnside.SpatialRefinement

/-!
# Homotopy coherent diagrams that refine a diagram in the Burnside category

Let `F` be a strictly unitary lax 2-functor from a small category `C`, seen as a 2-category
with only identity 2-morphisms, to the Burnside category, and let `k` be a natural number. A
homotopy coherent diagram of pointed spaces on `C` whose space at `u` is the wedge
`⋁_{x ∈ F u} S^k` is a `k`-dimensional spatial refinement of `F` when its maps are disjoint box
maps that refine the correspondences of `F`: the map of a morphism `f` refines `F f`, and the
maps of a sequence `f₁, …, fₙ`, which depend on `n - 1` parameters, are the box maps of a
continuous family of collections of little boxes labelled by `F (fₙ ∘ ⋯ ∘ f₁)`.

The collections of the different sequences have to fit together: where the diagram composes two
maps, the boxes of the composite are labelled through the bijections that are the structure
2-morphisms of `F`. A choice of such collections is a `Burnside.SpatialRefinement`. The
condition here is that the diagram has one.

## Main definitions

* `Burnside.IsSpatialRefinement F k G`: the homotopy coherent diagram `G` of wedges of
  `k`-dimensional spheres is a `k`-dimensional spatial refinement of `F`.
-/

universe v₁ u₁ u

open CategoryTheory

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- The homotopy coherent diagram `G` on `C`, whose space at an object `u` is the wedge
`⋁_{x ∈ F u} S^k = (∐_{x ∈ F u} B_x)/∂` with its base point, is a **`k`-dimensional spatial
refinement** of the strictly unitary lax 2-functor `F` from `C` to the Burnside category.

This means: for every sequence `p` of `n ≥ 1` composable morphisms `f₁, …, fₙ` of `C`, from
`u₀` to `uₙ`, there is a continuous map `e` from the cube `[0, 1]^(n - 1)` of parameters to the
space `E({B_x}_{x ∈ F u₀}, s)` of collections of little boxes, where `s` is the source map of
the correspondence `F (fₙ ∘ ⋯ ∘ f₁)`, such that the map of `p` at every parameter `t` is the
disjoint box map `Φ(e(t), F (fₙ ∘ ⋯ ∘ f₁))`. For `n = 1` there is no parameter, and the
condition says that the map of a morphism `f` is a disjoint box map that refines `F f`.

See more: lawson-lipshitz-sarkar-burnside p.44
See more: lawson-lipshitz-sarkar-burnside p.45
See more: lawson-lipshitz-sarkar-burnside p.45
Convention: the diagram has the wedges `⋁_{x ∈ F u} S^k` as its spaces by its type; a sequence of composable morphisms is a `Quiver.Path`, and the parameter `tᵢ` between `fᵢ` and `fᵢ₊₁` is the coordinate `i - 1`, as in `HomotopyCoherentDiagram`. -/
def IsSpatialRefinement (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})
    (k : ℕ)
    (G : HomotopyCoherentDiagram (fun c : C => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
      fun _ => BoxMap.Wedge.base) : Prop :=
  ∃ R : SpatialRefinement F k, R.diagram = G

end Burnside
