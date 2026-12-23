import Canon.Combinatorics.FiniteSimplicialComplex
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Geometric realizations of finite simplicial complexes

Let `K` be a finite simplicial complex with vertex set `V` and let `f` be a map of the vertices
into a real vector space. For a simplex `σ` of `K` the geometric simplex `f(σ)` is the convex hull
of the points `f v` with `v ∈ σ`. When `f` places `K` without overlaps, the union of the geometric
simplices is the geometric realization of `K` determined by `f`. The standard geometric
realization `|K|` in `ℝ^V` is the one determined by the basis vectors, `v ↦ e_v`.

## Main definitions

* `FiniteSimplicialComplex.IsGeometricRealization`: a subset of a real vector space is the
  geometric realization of `K` determined by a map of the vertices.
-/

/-- `K.IsGeometricRealization f X` says that the subset `X` of the real vector space `E` is the
geometric realization of the finite simplicial complex `K` determined by the map `f` of its
vertices into `E`. For a simplex `σ` of `K` write `f(σ)` for the convex hull of the points `f v`
with `v ∈ σ`, and call the sets `f(ρ)` with `ρ ⊆ σ`, the empty set among them, the faces of
`f(σ)`. The map `f` has to be injective, the points `f v` with `v ∈ σ` have to be affinely
independent for every simplex `σ`, and for any two simplices `σ`, `τ` the intersection
`f(σ) ∩ f(τ)` has to be a face of `f(σ)` and a face of `f(τ)`; the set `X` is then the union of
the `f(σ)` over the simplices `σ` of `K`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59; douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: the vertices are placed in any real vector space `E`, not only in `ℝⁿ`, the case `E = Fin n → ℝ`; the standard geometric realization `|K|` is the realization determined by the basis vectors `v ↦ e_v` of `ℝ^V`. -/
def FiniteSimplicialComplex.IsGeometricRealization {V : Type*} [Finite V]
    (K : FiniteSimplicialComplex V) {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V → E)
    (X : Set E) : Prop :=
  Function.Injective f ∧
    (∀ σ ∈ K.simplices, AffineIndependent ℝ fun v : σ => f v) ∧
    (∀ σ ∈ K.simplices, ∀ τ ∈ K.simplices,
      (∃ ρ ⊆ σ, convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' ρ)) ∧
        ∃ ρ ⊆ τ, convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' ρ)) ∧
    X = ⋃ σ ∈ K.simplices, convexHull ℝ (f '' σ)
