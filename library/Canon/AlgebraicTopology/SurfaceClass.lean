/-
Homology classes carried by closed surfaces in a space.
-/
import Canon.Lemmas.SingularHomology.SimplexChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The second homology classes carried by a closed surface

A closed surface `S` inside a topological space `X` that is triangulated by finitely many
triangles defines, once the triangles are coherently oriented, a singular 2-cycle of `X`: the
signed sum of the triangles.  Its class in `H₂(X; ℤ)` is the class of the oriented surface, the image of
its fundamental class.  This file states, for a subset `S` of `X` and a class `α`, that `S` is
a closed surface and that `α` arises from it in this way.

Singular homology is Mathlib's `AlgebraicTopology.singularHomologyFunctor`, in the category of
`ℤ`-modules.

## Main definition

* `AlgebraicTopology.IsSurfaceClass S α`: the class `α` in `H₂(X; ℤ)` is carried by the closed
  surface `S`.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- `IsSurfaceClass S α` says that the subset `S` of the space `X` is a closed surface and that
the class `α` in the second singular homology group of `X` with integer coefficients is carried
by it.  First, `S` is a surface: it is a Hausdorff space and each of its points has a
neighbourhood in `S` that is homeomorphic to an open subset of the plane.  Second, there are
finitely many singular triangles `σ i` in `X` and signs `ε i = ±1` such that

* every `σ i` is a topological embedding, and the union of the images of the `σ i` is `S`;
* the image under `σ i` of the open triangle (no barycentric coordinate vanishes) meets no
  other triangle `σ j`, `j ≠ i`;
* any two edges `σ i ∘ stdFace a` and `σ j ∘ stdFace b` of the triangles either are the same
  path or the image of the open edge of the first misses the second;
* the chain `∑ i, ε i • σ i` is a cycle, and `α` is its homology class.

So two triangles meet only along common edges, parametrised in the same way, and at common
vertices; the signs orient the triangles coherently, and the chain is a fundamental cycle
of `S`.

See more: standard textbooks
Convention: the triangulation is a Δ-complex structure with embedded triangles (two triangles may share several edges or vertices) and `α` is the class of the signed sum of its triangles; no orientation of `S` is fixed, so `-α` is carried whenever `α` is; the empty surface carries `0`. -/
def IsSurfaceClass (S : Set X)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) : Prop :=
  T2Space S ∧
  (∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source) ∧
  ∃ (k : ℕ) (σ : Fin k → C(stdSimplex ℝ (Fin 3), X)) (ε : Fin k → ℤˣ),
    (∀ i, Topology.IsEmbedding (σ i)) ∧ (⋃ i, Set.range (σ i)) = S ∧
    (∀ i j, i ≠ j → Disjoint (σ i '' {x | ∀ a, x.1 a ≠ 0}) (Set.range (σ j))) ∧
    (∀ (i j : Fin k) (a b : Fin 3), (σ i).comp (stdFace a) = (σ j).comp (stdFace b) ∨
      Disjoint ((σ i).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((σ j).comp (stdFace b)))) ∧
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 2,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles _).hom z =
          ∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ _).hom z = α

end AlgebraicTopology
