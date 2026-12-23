/-
Bifolds: orbifold atlases with local groups of sign changes, and Riemannian metrics on them.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bifolds

A bifold is an orbifold whose local groups are elementary abelian 2-groups, made of sign changes
of an even number of coordinates among at most four axes, and whose singular set has codimension
two.  In dimension three the singular set is a web: the group is of order two along an edge and is
the Klein four-group at a vertex.  In dimension four it is a foam: order two on a facet, the Klein
four-group on a seam and the group of order eight at a tetrahedral point.

Here a bifold structure is given on a manifold `M` with a subset `S`, by orbifold charts that are
local diffeomorphisms away from the points over `S`.

## Main definitions

* `InstantonWeb.signGroup`: the group of even sign changes of a set of axes.
* `InstantonWeb.BifoldAtlas`: a bifold atlas of a pair `(M, S)`.
* `InstantonWeb.BifoldMetric`: a Riemannian metric on a bifold.
-/

open scoped Manifold ContDiff Matrix
open Set

noncomputable section

namespace InstantonWeb

/-- Euclidean `n`-space, the domain of the orbifold charts. -/
abbrev Coord (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The even sign changes of the axes in `S`: the sign vectors that are `1` outside `S` and have
product `1`. -/
def signGroup (S : Finset (Fin n)) : Set (Fin n → ℤˣ) :=
  {s | (∀ k, k ∉ S → s k = 1) ∧ ∏ k, s k = 1}

/-- A sign vector acting on Euclidean space. -/
def signAct (s : Fin n → ℤˣ) (x : Coord n) : Coord n :=
  WithLp.toLp 2 fun k => ((s k : ℤ) : ℝ) * x k

/-- The point `x` is fixed by no even sign change of the axes in `S` but the identity. -/
def IsFree (S : Finset (Fin n)) (x : Coord n) : Prop :=
  ∀ s ∈ signGroup S, signAct s x = x → s = 1

/-- The Jacobian matrix of a map of Euclidean space. -/
def jacobian (ψ : Coord n → Coord n) (x : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun ν μ => fderiv ℝ ψ x (EuclideanSpace.single μ 1) ν

/-- A bifold atlas of the pair `(M, S)`.  A chart has an open domain in Euclidean space which is
stable under a group of even sign changes of some axes, at most four; it identifies the orbit
space with an open subset of `M`, so that the points of `S` come exactly from the points with a
non-trivial stabiliser, and off these points it is a local diffeomorphism to `M`.  Two points of
chart domains over one point of `M` are matched by a smooth map between neighbourhoods that lies
over the identity.

See more: kronheimer-mrowka-tait-colorings-instanton p.5 ; standard
Convention: the orbifold is presented on its underlying pair, with the smooth structure of `M` kept off `S` only; along `S` a chart is a homeomorphism from the orbit space, as the smooth structures of `M` and of the orbifold differ there. -/
structure BifoldAtlas (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (S : Set M) where
  /-- The index set of the charts. -/
  Index : Type
  /-- The axes whose even sign changes form the local group. -/
  axes : Index → Finset (Fin n)
  /-- At most four axes are changed. -/
  card_axes : ∀ i, (axes i).card ≤ 4
  /-- The domains of the charts. -/
  domain : Index → Set (Coord n)
  /-- The domains are open. -/
  isOpen_domain : ∀ i, IsOpen (domain i)
  /-- The domains are stable under the local groups. -/
  stable_domain : ∀ i, ∀ s ∈ signGroup (axes i), MapsTo (signAct s) (domain i) (domain i)
  /-- The charts. -/
  chart : Index → Coord n → M
  /-- The charts are continuous. -/
  continuousOn_chart : ∀ i, ContinuousOn (chart i) (domain i)
  /-- The charts are open. -/
  isOpen_image : ∀ i U, IsOpen U → U ⊆ domain i → IsOpen (chart i '' U)
  /-- The fibres of a chart are the orbits of its group. -/
  chart_eq_iff : ∀ i, ∀ x ∈ domain i, ∀ y ∈ domain i,
    chart i x = chart i y ↔ ∃ s ∈ signGroup (axes i), y = signAct s x
  /-- The singular points are those with a non-trivial stabiliser. -/
  chart_mem_iff : ∀ i, ∀ x ∈ domain i, chart i x ∈ S ↔ ¬ IsFree (axes i) x
  /-- The charts cover. -/
  exists_chart : ∀ p, ∃ i, ∃ x ∈ domain i, chart i x = p
  /-- A chart is smooth at the free points. -/
  contMDiffAt_chart : ∀ i, ∀ x ∈ domain i, IsFree (axes i) x →
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (chart i) x
  /-- A chart is a local diffeomorphism at the free points. -/
  bijective_mfderiv : ∀ i, ∀ x ∈ domain i, IsFree (axes i) x →
    Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (chart i) x)
  /-- Changes of charts lift to smooth maps. -/
  exists_lift : ∀ i j, ∀ x ∈ domain i, ∀ y ∈ domain j, chart i x = chart j y →
    ∃ (U : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen U ∧ x ∈ U ∧ U ⊆ domain i ∧ ψ x = y ∧
      MapsTo ψ U (domain j) ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, chart j (ψ r) = chart i r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- The smooth map `ψ` on the open set `U` of the chart `i` is a change of charts to the chart `j`
over the identity of `M`. -/
def BifoldAtlas.IsLift (A : BifoldAtlas n I M S) (i j : A.Index) (U : Set (Coord n))
    (ψ : Coord n → Coord n) : Prop :=
  IsOpen U ∧ U ⊆ A.domain i ∧ MapsTo ψ U (A.domain j) ∧ ContDiffOn ℝ ∞ ψ U ∧
    ∀ r ∈ U, A.chart j (ψ r) = A.chart i r

/-- The free point `x` of the chart `i`: it lies in the domain, over a point off `S`. -/
def BifoldAtlas.IsRegularPoint (A : BifoldAtlas n I M S) (i : A.Index) (x : Coord n) : Prop :=
  x ∈ A.domain i ∧ IsFree (A.axes i) x

/-- A Riemannian metric on a bifold: positive definite Gram matrices in the orbifold charts,
smooth up to the singular points and matched by the changes of charts.

See more: kronheimer-mrowka-tait-colorings-instanton p.5 ; standard -/
structure BifoldMetric (A : BifoldAtlas n I M S) where
  /-- The Gram matrices. -/
  gram : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ
  /-- They are smooth. -/
  contDiffOn_gram : ∀ i μ ν, ContDiffOn ℝ ∞ (fun x => gram i x μ ν) (A.domain i)
  /-- They are positive definite. -/
  posDef_gram : ∀ i, ∀ x ∈ A.domain i, (gram i x).PosDef
  /-- Changes of charts are isometries. -/
  gram_lift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U,
    (jacobian ψ r)ᵀ * gram j (ψ r) * jacobian ψ r = gram i r

end InstantonWeb
