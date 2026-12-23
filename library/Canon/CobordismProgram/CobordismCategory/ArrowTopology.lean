import Canon.CobordismProgram.CobordismCategory.Embedded
import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The topology of the cobordism category

The objects and the morphisms of the cobordism category `C_θ` of Galatius, Madsen, Tillmann and
Weiss are submanifolds of `ℝ × ℝ^{d-1+∞}` with a `θ`-structure. Such a submanifold is the image of
an abstract compact manifold `M` under an embedding, and embeddings with the same image differ by a
diffeomorphism of `M`. The embeddings of `M` in `ℝ × ℝ^N` have the Whitney `C^∞` topology, so the
images form a quotient space; in the end `N` goes to infinity and the width of the collars to zero.

## Main definitions

* `ComparisonTheorems.CobordismCategory.ObjectParam`, `ComparisonTheorems.CobordismCategory.CobordismParam`: the
  embeddings that parametrise objects and cobordisms.
* `ComparisonTheorems.CobordismCategory.arrowTopology θ`: the topology on the morphisms of `C_θ`.
-/

open CategoryTheory Manifold Set TopologicalSpace
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] (θ : C(B, TopCat.infiniteGrassmannian d))

/-- The space on which manifolds of dimension `d` with boundary are modelled: a half space of `ℝ^d`,
and a point if `d = 0`. -/
def BoundaryModel : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin 0)
  | d + 1 => EuclideanHalfSpace (d + 1)

instance : (d : ℕ) → TopologicalSpace (BoundaryModel d)
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 0)))
  | d + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (d + 1)))

/-- The model of the manifolds of dimension `d` with boundary. -/
def boundaryModel : (d : ℕ) → ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) (BoundaryModel d)
  | 0 => 𝓡 0
  | d + 1 => 𝓡∂ (d + 1)

/-- The parameters of the objects of `C_θ` that are diffeomorphic to the closed `(d-1)`-manifold `M`
and lie in `ℝ × ℝ^N`: such an object `x`, an embedding `j` of `M` onto it and the map `l : M → B`
that is its `θ`-structure. -/
def ObjectParam (N : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] : Type :=
  (x : Obj θ) × (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 (d - 1)) M) × {l : C(M, B) //
    (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = x.graph}

/-- The parameters have the topology of the time, the embedding and the lift. -/
instance (N : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] :
    TopologicalSpace (ObjectParam θ N M) :=
  .induced (fun q ↦ (q.1.time, q.2.1, q.2.2.1)) inferInstance

/-- The parameters of the cobordisms that are diffeomorphic to the compact `d`-manifold `M` with
boundary, lie in `ℝ × ℝ^N` and have collars of width `ε`: such a cobordism `f`, an embedding `j` of
`M` onto it and the map `l : M → B` that is its `θ`-structure. -/
def CobordismParam (N : ℕ) (ε : ℝ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] : Type :=
  (x : Obj θ) × (y : Obj θ) × (f : Cobordism x y) ×
    (j : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M) × {l : C(M, B) //
      (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (j.1 m), l m)) = f.graph ∧
      HasCollars x.time y.time ε (Prod.fst '' f.graph)}

/-- The parameters have the topology of the two times, the embedding and the lift. -/
instance (N : ℕ) (ε : ℝ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] :
    TopologicalSpace (CobordismParam θ N ε M) :=
  .induced (fun q ↦ ((q.1.time, q.2.1.time), q.2.2.2.1, q.2.2.2.2.1)) inferInstance

/-- The **topology on the morphisms of the cobordism category `C_θ`**. The identities are a summand,
with the topology of the space of objects: a set of objects is open when, for every closed manifold
`M` and every `N`, the times `a`, the embeddings `M → {a} × ℝ^N` and the lifts `M → B` that give a
member of it are open among all that give objects. In the other summand a set of cobordisms is open
when, for every compact manifold `M` with boundary, every `N` and every `ε > 0`, the times
`a₀ < a₁`, the embeddings `M → [a₀, a₁] × ℝ^N` and the lifts `M → B` that give a member of it are
open among all that give cobordisms with collars of width `ε`. Embeddings have the Whitney `C^∞`
topology, maps to `B` the compact-open topology. Here `θ` is any continuous map; for the source it
is a Serre fibration.

See more: gmtw-homotopy-type-cobordism p.5
See more: gmtw-homotopy-type-cobordism p.6
See more: gmtw-homotopy-type-cobordism p.20
Convention: M runs over all compact manifolds, which gives the same topology as one in each diffeomorphism class; the cobordisms are embedded directly in the slab between the times a₀ and a₁, not by way of the unit interval, and their collars are not parametrised. -/
@[instance_reducible]
def arrowTopology : TopologicalSpace (Arrow (Obj θ)) :=
  (⨆ (N : ℕ) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
    (_ : CompactSpace M),
    coinduced (fun q : ObjectParam θ N M ↦ Arrow.mk (𝟙 q.1)) inferInstance) ⊔
  ⨆ (N : ℕ) (ε : {ε : ℝ // 0 < ε}) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (BoundaryModel d) M) (_ : IsManifold (boundaryModel d) ∞ M)
    (_ : CompactSpace M),
    coinduced (fun q : CobordismParam θ N ε.1 M ↦
      Arrow.mk (Hom.cobordism q.2.2.1 : q.1 ⟶ q.2.1)) inferInstance

end ComparisonTheorems.CobordismCategory
