import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finitary topological manifolds and spaces of embeddings

The objects and the mapping spaces of the category of manifolds on which factorization homology
of topological manifolds is defined.

## Main definitions

* `FactorizationHomology.IsFinitaryManifold n M`: the space `M` is a finitary topological
  manifold of dimension `n`: a Hausdorff space with a finite open cover all of whose non-empty
  finite intersections are homeomorphic to `ℝ^n`.
* `FactorizationHomology.Emb X Y`: the space of topological embeddings of `X` in `Y`, with the
  compact-open topology.
* `FactorizationHomology.Mfld n`: the type of finitary topological manifolds of dimension `n`,
  with the category structure whose morphisms are the embeddings.
-/

universe u v w

open TopologicalSpace Topology CategoryTheory

namespace FactorizationHomology

/-- A topological space `M` is a finitary topological manifold of dimension `n` when it is
Hausdorff and has a finite open cover `U 0, …, U (m - 1)` such that every non-empty intersection
of a non-empty finite subfamily of the cover is homeomorphic to the Euclidean space `ℝ^n`.
The cover may be empty, so that the empty space is a finitary manifold of every dimension.
Such a space is second countable and locally Euclidean, since it is a finite union of open
copies of `ℝ^n`.

See more: ayala-francis-factorization-homology p.6
Convention: Hausdorff is required explicitly (second countability follows from the finite cover); the model of ℝ^n is Mathlib's `EuclideanSpace ℝ (Fin n)`. -/
def IsFinitaryManifold (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  T2Space M ∧ ∃ (m : ℕ) (U : Fin m → Opens M), (⨆ i, U i) = ⊤ ∧
    ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, (U i : Set M)).Nonempty →
      Nonempty ((⋂ i ∈ s, (U i : Set M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))

/-- The space of topological embeddings of `X` in `Y`: its points are the continuous maps
`X → Y` that are homeomorphisms onto their image, and its topology is induced by the
compact-open topology on the space of all continuous maps from `X` to `Y`.

See more: ayala-francis-factorization-homology p.6 -/
def Emb (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : TopCat.{max u v} :=
  @TopCat.of {f : C(X, Y) // IsEmbedding f}
    (TopologicalSpace.induced Subtype.val ContinuousMap.compactOpen)

namespace Emb

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

instance instFunLike : FunLike (Emb X Y) X Y where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- The identity embedding. -/
protected def id (X : Type u) [TopologicalSpace X] : Emb X X :=
  Subtype.mk (ContinuousMap.id X) IsEmbedding.id

/-- The composite of two embeddings. -/
def comp (g : Emb Y Z) (f : Emb X Y) : Emb X Z :=
  Subtype.mk (g.1.comp f.1) (g.2.comp f.2)

end Emb

/-- The type of finitary topological manifolds of dimension `n`: the topological spaces of the
universe `u` that are finitary manifolds of dimension `n`. -/
def Mfld (n : ℕ) : Type (u + 1) :=
  {M : TopCat.{u} // IsFinitaryManifold n M}

namespace Mfld

variable {n : ℕ}

instance instCoeSort : CoeSort (Mfld.{u} n) (Type u) :=
  ⟨fun M => M.1⟩

/-- The category of finitary topological manifolds of dimension `n` and topological embeddings. -/
instance instCategory : Category.{u} (Mfld.{u} n) where
  Hom M N := Emb M N
  id M := Emb.id M
  comp f g := Emb.comp g f

end Mfld

end FactorizationHomology
