import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.LocallyFinite

/-!
# Rational homology manifolds, their orientations and fundamental classes

A simplicial complex `K` in a real vector space is a rational homology `n`-manifold when it is
locally finite and its local homology with rational coefficients at every point is that of an
`n`-manifold.  When `K` is finite, an orientation of `K` in dimension `n` orients every
`n`-simplex so that the sum of the oriented `n`-simplices is a simplicial cycle; the class of
this cycle in the simplicial homology `H_n(K; ℤ)` is the fundamental class.

A complex `K` of dimension `n` has a boundary `∂K`, spanned by the `(n - 1)`-simplices that are
a face of only one `n`-simplex.  An orientation relative to the boundary orients every
`n`-simplex so that the sum of the oriented `n`-simplices is a cycle modulo `∂K`, and its
fundamental class lies in the relative simplicial homology `H_n(K, ∂K; ℤ)`.  Without boundary
these are the orientations and the fundamental class of the first paragraph.

Simplicial chains are those of `AbstractSimplicialComplex.simplicialChainComplex`, taken for
the abstract complex of `K` on its set of vertices; they need a total order of the vertices.

## Main definitions

* `Geometry.SimplicialComplex.IsRationalHomologyManifold`: rational homology manifolds.
* `Geometry.SimplicialComplex.CycleOrientation`: the orientations of a finite complex.
* `Geometry.SimplicialComplex.CycleOrientation.fundamentalClass`: the fundamental class of an
  orientation, in `H_n(K; ℤ)`.
* `AbstractSimplicialComplex.boundary`, `AbstractSimplicialComplex.relativeChainComplex`: the
  boundary of a complex of dimension `n` and the simplicial chain complex modulo the boundary.
* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary`: the orientations of a finite
  complex relative to its boundary.
* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary.fundamentalClass`: the fundamental
  class of an orientation relative to the boundary, in `H_n(K, ∂K; ℤ)`.
* `Geometry.SimplicialComplex.IsOrientedRationalHomologyManifold`: the compact rational homology
  manifolds that can be oriented.
-/

open CategoryTheory Limits AlgebraicTopology

namespace AbstractSimplicialComplex

section Boundary

universe u

variable {V : Type u} (A : AbstractSimplicialComplex V)

/-- The **boundary** `∂A` of an abstract simplicial complex `A` of dimension `n`: the subcomplex
of the simplices of `A` that lie in an `(n - 1)`-simplex which is a face of exactly one
`n`-simplex. -/
def boundary (n : ℕ) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ A ∧ ∃ t ∈ A, s ⊆ t ∧ t.card = n ∧ ∃! u, u ∈ A ∧ t ⊆ u ∧ u.card = n + 1}
  isRelLowerSet_faces := fun _ hs => ⟨(A.isRelLowerSet_faces hs.1).1, fun _ hba hb =>
    ⟨(A.isRelLowerSet_faces hs.1).2 hba hb, by
      obtain ⟨t, ht, hst, h⟩ := hs.2
      exact ⟨t, ht, hba.trans hst, h⟩⟩⟩

variable [LinearOrder V]

/-- The simplicial `q`-chains of the boundary `∂A` of a complex `A` of dimension `n`, among the
`q`-chains of `A` with integer coefficients: the chains in which only `q`-simplices of the
boundary have a coefficient other than `0`. -/
def boundaryChains (n q : ℕ) : Submodule ℤ ((A.simplicialChainComplex ℤ).X q) :=
  Finsupp.supported ℤ ℤ {s : A.Simplex q | s.vertices ∈ A.boundary n}

/-- The boundary of a chain of `∂A` is a chain of `∂A`. -/
theorem boundaryChains_le_comap (n q : ℕ) :
    A.boundaryChains n (q + 1) ≤
      (A.boundaryChains n q).comap ((A.simplicialChainComplex ℤ).d (q + 1) q).hom := by
  have hd : ((A.simplicialChainComplex ℤ).d (q + 1) q).hom = simplicialBoundaryMap A ℤ q :=
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun q => ModuleCat.of ℤ (A.Simplex q →₀ ℤ))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap A ℤ q)) q)
  have key : ∀ c : A.Simplex (q + 1) →₀ ℤ,
      c ∈ Finsupp.supported ℤ ℤ {s : A.Simplex (q + 1) | s.vertices ∈ A.boundary n} →
      simplicialBoundaryMap A ℤ q c ∈
        Finsupp.supported ℤ ℤ {s : A.Simplex q | s.vertices ∈ A.boundary n} := by
    intro c hc
    rw [simplicialBoundaryMap, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported ℤ _ ?_
    exact ((A.boundary n).isRelLowerSet_faces ((Finsupp.mem_supported ℤ c).1 hc hs)).2
      (Finset.erase_subset _ _) (A.isRelLowerSet_faces (s.deleteVertex m).mem).1
  intro c hc
  rw [Submodule.mem_comap, hd]
  exact key c hc

/-- The **relative simplicial chain complex** `Δ_*(A, ∂A; ℤ) = Δ_*(A; ℤ) / Δ_*(∂A; ℤ)` of an
abstract simplicial complex `A` of dimension `n` modulo its boundary: in each degree, the
simplicial chains of `A` with integer coefficients modulo the chains of the boundary, with the
differential induced by that of the simplicial chain complex of `A`. -/
noncomputable def relativeChainComplex (n : ℕ) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of
    (fun q => ModuleCat.of ℤ ((A.simplicialChainComplex ℤ).X q ⧸ A.boundaryChains n q))
    (fun q => ModuleCat.ofHom ((A.boundaryChains n (q + 1)).mapQ (A.boundaryChains n q)
      ((A.simplicialChainComplex ℤ).d (q + 1) q).hom (A.boundaryChains_le_comap n q)))
    (fun q => ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h : ((A.simplicialChainComplex ℤ).d (q + 1) q).hom
          (((A.simplicialChainComplex ℤ).d (q + 1 + 1) (q + 1)).hom c) = 0 :=
        congrArg (fun f => f.hom c) ((A.simplicialChainComplex ℤ).d_comp_d (q + 1 + 1) (q + 1) q)
      exact (congrArg Submodule.Quotient.mk h).trans (Submodule.Quotient.mk_zero _)))

end Boundary

end AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section Chains

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The abstract simplicial complex underlying `K`: its vertices are the vertices of `K`, and a
finite set of vertices is a simplex when it is the set of vertices of a face of `K`. -/
def abstractComplex (K : SimplicialComplex ℝ E) : AbstractSimplicialComplex K.vertices where
  faces := {s | s.map (Function.Embedding.subtype _) ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.map_nonempty.1 (K.isRelLowerSet_faces hs).1,
    fun _ hts ht => K.down_closed hs (Finset.map_subset_map.2 hts) ht.map⟩
  singleton_mem v := by
    change ({v} : Finset K.vertices).map _ ∈ K.faces
    rw [Finset.map_singleton]
    exact v.2

variable (K : SimplicialComplex ℝ E) [LinearOrder K.vertices]

/-- The sum of all the `n`-simplices of `K`, the simplex `s` being counted with the sign `ε s`:
a simplicial `n`-chain with integer coefficients. -/
noncomputable def signedSum (n : ℕ) (ε : K.abstractComplex.Simplex n → ℤˣ) :
    K.abstractComplex.Simplex n →₀ ℤ :=
  ∑ᶠ s, Finsupp.single s (ε s : ℤ)

/-- An **orientation** of a finite simplicial complex `K` in dimension `n`: a choice of an
orientation of every `n`-simplex of `K` such that the sum of all the `n`-simplices, each with
its chosen orientation, is a simplicial `n`-cycle, that is, has boundary zero.  An orientation
of a simplex is given by a sign: `1` for the orientation of the increasing order of its
vertices, `-1` for the other one.

Convention: the vertices of `K` are totally ordered, simplices are written with increasing vertices as in `AbstractSimplicialComplex.simplicialChainComplex` (integer coefficients), and an orientation of a simplex is the sign by which it differs from the orientation of the increasing order.

The complex has finitely many simplices and need not be a rational homology manifold.  In
dimension `0` every choice of signs is an orientation.

See more: standard textbooks -/
@[ext]
structure CycleOrientation (n : ℕ) where
  /-- The complex has finitely many simplices: it is compact. -/
  finite : K.faces.Finite
  /-- The orientation of each `n`-simplex, as a sign. -/
  sign : K.abstractComplex.Simplex n → ℤˣ
  /-- The sum of the `n`-simplices with their orientations is a cycle. -/
  d_signedSum :
    ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom (K.signedSum n sign) = 0

variable {K}

/-- The sum of the oriented `n`-simplices of an orientation is killed by the differential that
leaves degree `n`. -/
theorem CycleOrientation.g_signedSum {n : ℕ} (o : K.CycleOrientation n) :
    ((K.abstractComplex.simplicialChainComplex ℤ).sc n).g.hom (K.signedSum n o.sign) = 0 := by
  have h : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ m => exact ChainComplex.next_nat_succ m
  have hd : ∀ j, j = n - 1 →
      ((K.abstractComplex.simplicialChainComplex ℤ).d n j).hom (K.signedSum n o.sign) = 0 := by
    rintro j rfl
    exact o.d_signedSum
  exact hd _ h

/-- The **fundamental class** `μ ∈ H_n(K; ℤ)` of a finite simplicial complex `K` with an
orientation in dimension `n`: the class, in the simplicial homology of `K` with integer
coefficients, of the cycle which is the sum of all the `n`-simplices of `K`, each taken with
its chosen orientation.

Convention: `H_n(K; ℤ)` is the homology in degree `n` of `AbstractSimplicialComplex.simplicialChainComplex` of `K` with integer coefficients, the simplices being written with increasing vertices for a total order of the vertices of `K`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.314.
See more: Friedl, Algebraic topology I–VI; Miller, Lectures on Algebraic Topology -/
noncomputable def CycleOrientation.fundamentalClass {n : ℕ} (o : K.CycleOrientation n) :
    (K.abstractComplex.simplicialChainComplex ℤ).homology n :=
  ((K.abstractComplex.simplicialChainComplex ℤ).homologyπ n).hom
    (((K.abstractComplex.simplicialChainComplex ℤ).sc n).moduleCatCyclesIso.inv.hom
      ⟨K.signedSum n o.sign, o.g_signedSum⟩)

variable (K)

/-- An **orientation relative to the boundary** of a finite simplicial complex `K` of
dimension `n`: a choice of an orientation of every `n`-simplex of `K`, given by a sign as in
`Geometry.SimplicialComplex.CycleOrientation`, such that the sum of all the `n`-simplices, each
with its chosen orientation, is a cycle modulo the boundary `∂K` of `K`: its boundary is a
chain of `∂K`.  The complex has finitely many simplices. -/
def CycleOrientation.RelBoundary (n : ℕ) : Type u :=
  {ε : K.abstractComplex.Simplex n → ℤˣ // K.faces.Finite ∧
    ((K.abstractComplex.relativeChainComplex n).d n (n - 1)).hom
      ((K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n ε)) = 0}

variable {K}

/-- The orientation of each `n`-simplex in an orientation relative to the boundary, as a
sign. -/
def CycleOrientation.RelBoundary.sign {n : ℕ} (o : CycleOrientation.RelBoundary K n) :
    K.abstractComplex.Simplex n → ℤˣ :=
  o.1

/-- The sum of the oriented `n`-simplices of an orientation relative to the boundary is killed,
modulo the boundary, by the differential that leaves degree `n`. -/
theorem CycleOrientation.RelBoundary.g_mkQ_signedSum {n : ℕ}
    (o : CycleOrientation.RelBoundary K n) :
    ((K.abstractComplex.relativeChainComplex n).sc n).g.hom
      ((K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign)) = 0 := by
  have h : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ m => exact ChainComplex.next_nat_succ m
  have hd : ∀ j, j = n - 1 →
      ((K.abstractComplex.relativeChainComplex n).d n j).hom
        ((K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign)) = 0 := by
    rintro j rfl
    exact o.2.2
  exact hd _ h

/-- The **fundamental class** `μ ∈ H_n(K, ∂K; ℤ)` of a finite simplicial complex `K` of
dimension `n`, with or without boundary, for an orientation of `K` relative to its boundary
`∂K`: the class, in the simplicial homology of `K` modulo `∂K` with integer coefficients, of the
sum of all the `n`-simplices of `K`, each taken with its chosen orientation, which is a cycle
modulo `∂K`.

Convention: `H_n(K, ∂K; ℤ)` is the homology in degree `n` of `AbstractSimplicialComplex.simplicialChainComplex` of `K` (integer coefficients) modulo the chains on `∂K`, the simplices of `K` lying in an `(n - 1)`-simplex that is a face of exactly one `n`-simplex; if there are none, this is `H_n(K; ℤ)`.

When `K` has no boundary, the orientations relative to the boundary are the orientations
`Geometry.SimplicialComplex.CycleOrientation`, whose sum is a cycle, and the class corresponds
to the class `Geometry.SimplicialComplex.CycleOrientation.fundamentalClass` of that cycle in
`H_n(K; ℤ)`.  The complex need not be a homology manifold.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.314.
See more: Friedl, Algebraic topology I–VI; Miller, Lectures on Algebraic Topology -/
noncomputable def CycleOrientation.RelBoundary.fundamentalClass {n : ℕ}
    (o : CycleOrientation.RelBoundary K n) :
    (K.abstractComplex.relativeChainComplex n).homology n :=
  ((K.abstractComplex.relativeChainComplex n).homologyπ n).hom
    (((K.abstractComplex.relativeChainComplex n).sc n).moduleCatCyclesIso.inv.hom
      ⟨(K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign), o.g_mkQ_signedSum⟩)

end Chains

section Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- `K` is locally finite: its closed simplices form a locally finite family in `|K|` (at every
point of `|K|`, not of `E`).
Each point of `|K|` has a neighbourhood in `|K|` meeting only finitely many closed simplices: the
neighbourhood form that Milnor–Stasheff use for a family of sets (§5, in the definition of a
paracompact space).
It is equivalent to each vertex lying in only finitely many faces together with the
topology of `|K|` being coherent with the closed simplices; for complexes in `E` it is strictly
stronger than the first condition alone (the vertices `0` and `1 / (k + 1)` in `ℝ`: each lies in
one face only, and they accumulate at `0`).
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
Catalogue: ht-def-rational-homology-manifold. -/
def IsLocallyFinite [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (K : SimplicialComplex ℝ E) : Prop :=
  LocallyFinite fun s : K.faces => {p : K.space | (p : E) ∈ convexHull ℝ (s.1 : Set E)}

/-- The local homology `H_i(|K|, |K| - x; ℚ)`: Canon's relative singular homology of the pair
`(|K|, |K| - x)` with coefficients in `ℚ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Wikipedia, Homology manifold.
Catalogue: ht-def-rational-homology-manifold. -/
noncomputable def localHomology [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (K : SimplicialComplex ℝ E) (x : E) (i : ℕ) : ModuleCat.{0} ℚ :=
  (TopCat.relativeSingularHomologyFunctor ℚ (i : ℤ)).obj
    (TopCat.pair (TopCat.of K.space) {p : K.space | (p : E) ≠ x})

/-- At `x`, `K` has the local rational homology of an `n`-manifold: `H_n(|K|, |K| - x; ℚ) ≅ ℚ`
and `H_i(|K|, |K| - x; ℚ) = 0` for `i ≠ n`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Wikipedia, Homology manifold.
Catalogue: ht-def-rational-homology-manifold. -/
def IsRationalManifoldPoint [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (K : SimplicialComplex ℝ E) (x : E) (n : ℕ) : Prop :=
  Nonempty (K.localHomology x n ≅ ModuleCat.of ℚ ℚ) ∧ ∀ i ≠ n, IsZero (K.localHomology x i)

/-- An `n`-dimensional rational homology manifold: a locally finite simplicial complex `K` such
that `H_i(|K|, |K| - x; ℚ)` is `ℚ` for `i = n` and `0` otherwise, at every point `x` of `|K|`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Wikipedia, Homology manifold.
Catalogue: ht-def-rational-homology-manifold. -/
structure IsRationalHomologyManifold [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (K : SimplicialComplex ℝ E) (n : ℕ) : Prop where
  /-- `K` is locally finite. -/
  locallyFinite : K.IsLocallyFinite
  /-- The local homology condition at every point of `|K|`. -/
  isRationalManifoldPoint : ∀ x ∈ K.space, K.IsRationalManifoldPoint x n

/-- `K` is an **oriented rational homology `n`-manifold**, more precisely one that can be
oriented: `K` is a rational homology `n`-manifold with finitely many simplices, and an
orientation can be chosen for each `n`-simplex of `K` such that the sum of all the
`n`-simplices, each with its chosen orientation, is a simplicial `n`-cycle
(`Geometry.SimplicialComplex.CycleOrientation`, which also records that `K` is finite).

Convention: orientations are those of `Geometry.SimplicialComplex.CycleOrientation`, signs relative to a total order of the vertices of `K`; the definition asks for an orientation with respect to some total order of the vertices.

See more: standard textbooks -/
def IsOrientedRationalHomologyManifold [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (K : SimplicialComplex ℝ E) (n : ℕ) : Prop :=
  K.IsRationalHomologyManifold n ∧
    ∃ _ : LinearOrder K.vertices, Nonempty (K.CycleOrientation n)

end Topology

end Geometry.SimplicialComplex
