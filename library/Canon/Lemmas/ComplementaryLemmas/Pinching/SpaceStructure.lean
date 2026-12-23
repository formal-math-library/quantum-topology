/-
Two ideal triangles and an ideal quadrilateral as Kleinian structures with nodes on the slab.
-/
import Canon.Geometry.Hyperbolic.Kleinian.Nodes
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceCusp
import Canon.Lemmas.ComplementaryLemmas.Pinching.StripNode

/-!
# The pinched slab

The product of the square without its corners with an interval carries a Kleinian structure whose
only node is a strip across it, and that consists of the quotients of hyperbolic space by the groups
of two ideal triangles. It also carries structures without nodes, given by ideal quadrilaterals.

## Main definitions

* `Pinching.spacePinched`: the two triangles.
* `Pinching.spaceUnpinched`: the quadrilaterals.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- **The pinched slab**: a structure whose only node is a strip across the slab. -/
def spacePinched : Slab.orbifold.KleinianStructureWithNodes where
  ι := Bool
  nonempty_ι := inferInstance
  finite_ι := inferInstance
  nodes := Slab.strip
  isNode x hx := by
    rw [isPreconnected_strip.connectedComponentIn hx]
    exact Slab.isNode_strip
  group _ := triangle.spaceGroup
  isometry _ _ hg x := DisjointMirrors.mulVec_mem_upperSheet_iff hg x
  discreteTopology _ := isIdealPolygon_triangle.discreteTopology
  homeo := isIdealPolygon_triangle.spaceHomeo triangleHomeo
  isotropy s v := isIdealPolygon_triangle.nonempty_mulEquiv_isotropyGroup triangleHomeo
    (triangleHomeo_mem_openSquare s) v fun _ => Iff.rfl
  horoball x hx := by
    have hc : IsClosed Slab.strip :=
      isClosed_eq (f := fun x : Slab => x.1.1 1) (by fun_prop) continuous_const
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cuspTranslation_spec
    refine ⟨true, cuspVec, cuspTranslation, h1, h2, h3, h4, h5, h6, fun U hU => ?_⟩
    rw [isPreconnected_strip.connectedComponentIn (hc.frontier_subset hx)] at hU
    exact exists_horoball true hU

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- **The quadrilateral**: a structure without nodes. -/
def spaceUnpinched (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (he : IsMarking σ k e) :
    Slab.orbifold.KleinianStructureWithNodes where
  ι := Unit
  nonempty_ι := inferInstance
  finite_ι := inferInstance
  nodes := ∅
  isNode x hx := absurd hx (notMem_empty x)
  group _ := (quadrilateral k hk).spaceGroup
  isometry _ _ hg x := DisjointMirrors.mulVec_mem_upperSheet_iff hg x
  discreteTopology _ := (isIdealPolygon_quadrilateral hk).discreteTopology
  homeo := (isIdealPolygon_quadrilateral hk).spaceHomeo (quadrilateralHomeo hk e)
  isotropy _ v := (isIdealPolygon_quadrilateral hk).nonempty_mulEquiv_isotropyGroup
    (quadrilateralHomeo hk e) (he.quadrilateralHomeo_mem_openSquare hσ hk hσ') v fun _ => Iff.rfl
  horoball x hx := by
    rw [frontier_empty] at hx
    exact absurd hx (notMem_empty x)

end ComplementaryLemmas.Pinching
