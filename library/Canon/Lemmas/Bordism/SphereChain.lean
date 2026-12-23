/-
A fundamental chain of the sphere, as a bordism between empty manifolds.
-/
import Canon.Bordism.FundamentalChain
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.ChainBetween
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# A fundamental chain of the sphere

The sphere `S^(m + 1)` is a bordism from the empty manifold of dimension `m` to itself
(`BordismB.sphere m`).  The boundary of the `(m + 2)`-simplex, projected radially, triangulates
it, and with the signs `(-1) ^ a` of the facets the chain of this triangulation is a fundamental
cycle of the sphere.  As the ends are empty, this cycle is a fundamental chain of the bordism
between the fundamental cycles of the ends, which are zero.

## Main definitions

* `BordismB.sphere.triangulation m`, `BordismB.sphere.triangulationOrientation m`: the sphere
  bordism triangulated by the boundary of the simplex, with the signs `(-1) ^ a`.
* `BordismB.sphere.fundamentalChain y₀ y₁`: the chain of this oriented triangulation, a
  fundamental chain of the bordism `BordismB.sphere m`.

## Main results

* `BordismB.sphere.simplyConnectedSpace_carrier`: the sphere of dimension at least two is simply
  connected, also as the carrier of the bordism.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite Manifold

noncomputable section

namespace BordismB

namespace sphere

variable (m : ℕ)

/-- The triangulation of the sphere `S^(m + 1)`, the carrier of the bordism `BordismB.sphere m`,
by the boundary of the `(m + 2)`-simplex: that of the sphere charted over `ℝ^(m + 1)`, moved
along the identity to the sphere charted over the half-space. -/
def triangulation : TriangulationB (sphere m).carrier :=
  (sphereTriangulation (m + 1)).mapHomeomorph
    (ModelChange.homeomorph (EuclideanHalfSpace.expChart (m + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
      (chartAt_mem_source_expChart (m + 1) _))

/-- The orientation of the triangulation of the sphere bordism in which the facet opposite the
vertex `a` of the simplex has the sign `(-1) ^ a`. -/
def triangulationOrientation : (triangulation m).Orientation (m + 1) :=
  (sphereTriangulationOrientation (m + 1)).mapHomeomorph
    (ModelChange.homeomorph (EuclideanHalfSpace.expChart (m + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)
      (chartAt_mem_source_expChart (m + 1) _))

/-- The chain of the oriented triangulation of the sphere bordism is a fundamental cycle for the
orientation of the bordism. -/
theorem isFundamentalCycle_triangulationOrientation :
    IsFundamentalCycle (sphere m).orientation (triangulationOrientation m).singularChain :=
  isFundamentalCycle_overHalfSpace_sphereTriangulation (m + 1)

/-- The oriented triangulation of the sphere bordism induces the orientation of the bordism. -/
theorem isFundamental_triangulationOrientation :
    (triangulationOrientation m).IsFundamental (sphere m).orientation :=
  (triangulationOrientation m).isFundamentalCycle_singularChain_iff.1
    (isFundamentalCycle_triangulationOrientation m)

variable {m}

/-- The **fundamental chain of the sphere**, as a bordism between empty manifolds: the chain of
the boundary of the `(m + 2)`-simplex with the signs `(-1) ^ a`.  The ends being empty, their
fundamental cycles `y₀`, `y₁` are the zero chain, and every fundamental cycle of the sphere is a
fundamental chain. -/
def fundamentalChain (y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty m)) :
    (sphere m).FundamentalChain y₀ y₁ where
  chain := (triangulationOrientation m).singularChain
  boundary_eq := by
    have := AlgebraicTopology.isEmpty_singularSimplex
      (X := (ClosedOrientedManifold.empty m).carrier) m
    rw [(triangulationOrientation m).singularChainBoundary_singularChain, FundamentalCycle.push,
      FundamentalCycle.push, Subsingleton.elim y₀.chain 0, Subsingleton.elim y₁.chain 0,
      Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, sub_zero]
  isFundamentalCycle := isFundamentalCycle_triangulationOrientation m

/-- The fundamental chain of the sphere is the chain of its oriented triangulation. -/
@[simp]
theorem fundamentalChain_chain (y₀ y₁ : FundamentalCycle (ClosedOrientedManifold.empty m)) :
    (fundamentalChain y₀ y₁).chain = (triangulationOrientation m).singularChain :=
  rfl

/-- The sphere of dimension at least two, as the carrier of the sphere bordism, is simply
connected. -/
theorem simplyConnectedSpace_carrier (hm : 1 ≤ m) : SimplyConnectedSpace (sphere m).carrier :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := m + 1) (by omega)

/-- The carrier of the sphere bordism is locally path connected. -/
instance locallyPathConnectedSpace_carrier : LocallyPathConnectedSpace (sphere m).carrier :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1)))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)

end sphere

end BordismB
