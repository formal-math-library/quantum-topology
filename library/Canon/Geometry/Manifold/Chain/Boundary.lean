/-
The boundary of a geometric chain.
-/
import Canon.Geometry.Manifold.Chain.Intersection
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary of a geometric chain

A geometric chain of a manifold `X` is a rational combination of pieces: smooth maps to `X` from
compact oriented manifolds with corners. The boundary of a piece is a union of faces, each of which
is again a piece, of one dimension less; the boundary of a chain is the combination of the faces of
its pieces. How a boundary is cut into faces is a matter of choice, so being a boundary of a chain
is a relation. Faces that two pieces have in common may be chosen to be equal, and then they cancel.

## Main definitions

* `ComplementaryLemmas.IsPieceBoundary σ b`: the chain `b` is a boundary of the piece `σ`.
* `ComplementaryLemmas.IsChainBoundary b c`: the chain `b` is a boundary of the chain `c`.
-/

open Set
open scoped Manifold ContDiff

universe u

noncomputable section

namespace ComplementaryLemmas

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}

/-- The chain `b` is a **boundary of the piece** `σ` of a geometric chain, a smooth map to `X` from
a compact oriented manifold with corners `M`. For some way of cutting the boundary of `M` into
finitely many faces `τ j`, the chain `b` is the sum of the faces, with signs `s j`. Each face is a
piece of one dimension less with a smooth map `ι j` to `M`, and its map to `X` is the restriction of
`σ`. The images of the faces cover the boundary of `M`, and a point of it comes from at most one
interior point of the faces. The sign of a face is `1` when its orientation, after an outward
vector, is that of `M`, and `-1` when it is the opposite one; an interior point of a face lies on a
single wall `x_i = 0` of the chart of `M`, where `-e_i` points outward. -/
def IsPieceBoundary (σ : OrientedCornerMap.{u} I X (n + 1)) (b : GeometricChain.{u} I X n) :
    Prop :=
  ∃ (m : ℕ) (τ : Fin m → OrientedCornerMap.{u} I X n) (s : Fin m → ℤˣ)
    (ι : ∀ j, (τ j).carrier → σ.carrier), b = ∑ j, Finsupp.single (τ j) ((s j : ℤ) : ℚ) ∧
    (∀ j, ContMDiff (modelWithCornersEuclideanQuadrant n)
      (modelWithCornersEuclideanQuadrant (n + 1)) ∞ (ι j) ∧ σ.toFun ∘ ι j = (τ j).toFun) ∧
    ⋃ j, range (ι j) = (modelWithCornersEuclideanQuadrant (n + 1)).boundary σ.carrier ∧
    InjOn (fun q : Σ j, (τ j).carrier ↦ ι q.1 q.2)
      {q | q.2 ∈ (modelWithCornersEuclideanQuadrant n).interior (τ q.1).carrier} ∧
    ∀ j, ∀ p ∈ (modelWithCornersEuclideanQuadrant n).interior (τ j).carrier, ∀ i,
      (chartAt (EuclideanQuadrant (n + 1)) (ι j p) (ι j p)).1 i = 0 →
        ∀ v : Fin n → EuclideanSpace ℝ (Fin n),
          (0 < Module.Ray.someVector (σ.orientation (ι j p)) (Matrix.vecCons
              (-EuclideanSpace.single i 1) fun a ↦ (mfderiv (modelWithCornersEuclideanQuadrant n)
                (modelWithCornersEuclideanQuadrant (n + 1)) (ι j) p (v a) :
                  EuclideanSpace ℝ (Fin (n + 1)))) ↔
            0 < ((s j : ℤ) : ℝ) * Module.Ray.someVector ((τ j).orientation p) v)

/-- The chain `b` is a **boundary** of the geometric chain `c`: it is the sum of boundaries of the
pieces of `c`, with the coefficients of the pieces. -/
def IsChainBoundary (b : GeometricChain.{u} I X n) (c : GeometricChain.{u} I X (n + 1)) : Prop :=
  ∃ φ : OrientedCornerMap.{u} I X (n + 1) → GeometricChain.{u} I X n,
    (∀ σ ∈ c.support, IsPieceBoundary σ (φ σ)) ∧ b = Finsupp.linearCombination ℚ φ c

end ComplementaryLemmas
