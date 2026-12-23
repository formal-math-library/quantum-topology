import Canon.Lemmas.SimplicialComplex.OrderedFace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The simplicial chain complex of a simplicial complex

For an abstract simplicial complex `K` whose vertices are totally ordered and a ring `R`, the
module of simplicial `q`-chains is free on the `q`-simplices of `K`, and the boundary of a
simplex is the alternating sum of its faces, a face being obtained by deleting one vertex from
the increasing list of vertices.

## Main definitions

* `AbstractSimplicialComplex.Simplex K q`: the `q`-simplices of `K`.
* `AbstractSimplicialComplex.Simplex.vertex s m`: the `m`-th vertex of `s` in increasing order.
* `AbstractSimplicialComplex.Simplex.deleteVertex s m`: the face of `s` opposite to its `m`-th
  vertex.
* `AbstractSimplicialComplex.simplicialBoundaryMap K R q`: the boundary from `(q + 1)`-chains to
  `q`-chains.
* `AbstractSimplicialComplex.simplicialChainComplex K R`: the simplicial chain complex.
-/

universe u v

open Finset

namespace AbstractSimplicialComplex

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- A **`q`-simplex** of an abstract simplicial complex `K`: a simplex of `K` with exactly `q + 1`
vertices; its dimension is `q`.

Convention: a simplicial complex is Mathlib's `AbstractSimplicialComplex V`: a set of nonempty finite sets of points of `V`, its simplices, that contains every singleton and is closed under nonempty subsets. A `q`-simplex is given by its set of `q + 1` vertices.

See more: standard textbooks -/
@[ext]
structure Simplex (q : ℕ) where
  /-- The set of vertices of the simplex. -/
  vertices : Finset V
  /-- The set of vertices is a simplex of `K`. -/
  mem : vertices ∈ K
  /-- The number of vertices is `q + 1`. -/
  card_eq : vertices.card = q + 1

variable {K}

/-- The vertices `v₀ < v₁ < ⋯ < v_q` of a `q`-simplex, in increasing order. -/
def Simplex.vertex {q : ℕ} (s : K.Simplex q) : Fin (q + 1) ↪o V :=
  s.vertices.orderEmbOfFin s.card_eq

/-- Each vertex of a simplex lies in its set of vertices. -/
theorem Simplex.vertex_mem {q : ℕ} (s : K.Simplex q) (m : Fin (q + 1)) :
    s.vertex m ∈ s.vertices :=
  orderEmbOfFin_mem _ _ _

/-- The face of a `(q + 1)`-simplex `⟨v₀, …, v_{q+1}⟩`, with its vertices in increasing order,
obtained by deleting the vertex `v_m`. -/
def Simplex.deleteVertex {q : ℕ} (s : K.Simplex (q + 1)) (m : Fin (q + 2)) : K.Simplex q where
  vertices := s.vertices.erase (s.vertex m)
  mem := (K.isRelLowerSet_faces s.mem).2 (erase_subset _ _) (card_pos.1 (by
    rw [card_erase_of_mem (s.vertex_mem m), s.card_eq]
    exact Nat.succ_pos q))
  card_eq := by rw [card_erase_of_mem (s.vertex_mem m), s.card_eq, Nat.add_sub_cancel]

variable (K)

/-- The boundary map from simplicial `(q + 1)`-chains to simplicial `q`-chains: the `R`-linear
map with `∂⟨v₀, …, v_{q+1}⟩ = ∑ m, (-1) ^ m ⟨v₀, …, v̂_m, …, v_{q+1}⟩`. -/
noncomputable def simplicialBoundaryMap (q : ℕ) :
    (K.Simplex (q + 1) →₀ R) →ₗ[R] (K.Simplex q →₀ R) :=
  Finsupp.linearCombination R fun s =>
    ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : R)

/-- The boundary of a boundary vanishes. -/
theorem simplicialBoundaryMap_comp (q : ℕ) :
    simplicialBoundaryMap K R q ∘ₗ simplicialBoundaryMap K R (q + 1) = 0 := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, ← pow_add]
  refine Fin.sum_sum_neg_one_pow_smul_eq_zero
    (fun j i => Finsupp.single ((s.deleteVertex j).deleteVertex i) (1 : R)) fun j i hji => ?_
  congr 1
  exact Simplex.ext (erase_erase_orderEmbOfFin s.vertices s.card_eq j i hji _ _)

/-- The **simplicial chain complex** `(Δ_*(K; R), ∂)` of an abstract simplicial complex `K`, whose
set of vertices carries a total order, with coefficients in a ring `R`.  The module `Δ_q(K; R)`
of simplicial `q`-chains is the free `R`-module with basis the `q`-simplices of `K`, the
simplices with exactly `q + 1` vertices; a `q`-simplex is written `⟨v₀, …, v_q⟩` with its
vertices in increasing order.  The differential `∂ : Δ_q(K; R) → Δ_{q-1}(K; R)` is the
`R`-linear map with `∂⟨v₀, …, v_q⟩ = ∑ m, (-1) ^ m ⟨v₀, …, v̂_m, …, v_q⟩`, where the `m`-th
vertex is deleted; it is zero on `0`-chains.  The complex is indexed by the natural numbers:
there are no chains in negative degrees.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.18.
See more: Friedl, Algebraic Topology I–VI, §63.1, Definition before Lemma 63.2; Lemma 63.2 -/
noncomputable def simplicialChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun q => ModuleCat.of R (K.Simplex q →₀ R))
    (fun q => ModuleCat.ofHom (simplicialBoundaryMap K R q))
    (fun q => ModuleCat.hom_ext (simplicialBoundaryMap_comp K R q))

end AbstractSimplicialComplex
