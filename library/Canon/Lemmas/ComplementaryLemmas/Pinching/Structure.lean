/-
Two ideal triangles and an ideal quadrilateral as hyperbolic structures with nodes on the square.
-/
import Canon.Geometry.Hyperbolic.Kleinian.Nodes
import Canon.Lemmas.ComplementaryLemmas.HyperbolicArea
import Canon.Lemmas.ComplementaryLemmas.Pinching.Orbits
import Canon.Lemmas.ComplementaryLemmas.Pinching.Pinched

/-!
# The pinched quadrilateral

The orbifold of the square without its corners, all whose sides are mirrors, carries a hyperbolic
structure whose only node is the segment between the midpoints of two opposite sides, and that
consists of two ideal triangles. It also carries structures without nodes, given by ideal
quadrilaterals.

## Main definitions

* `Pinching.pinched`: the two triangles.
* `Pinching.unpinched`: the quadrilaterals.
-/

open Set Topology UpperHalfPlane
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- **The pinched quadrilateral**: a structure whose only node is a segment across the square, and
that consists of two ideal triangles. -/
def pinched : Square.orbifold.HyperbolicStructureWithNodes where
  nodes := Square.segment
  isSuborbifold_nodes := Square.isSuborbifold_segment
  isCompact_nodes := Square.isCompact_segment
  ι := Bool
  finite_ι := inferInstance
  group _ := triangle.group
  properlyDiscontinuousSMul _ := triangle.properlyDiscontinuousSMul
  finite_area _ := ⟨_, isFundamentalDomain_openChamber triangle
    fun i => (triangleSide i).volume_height_eq_zero,
      (lintegral_inv_im_sq _).trans_ne volume_triangle⟩
  homeo := triangle.orbitHomeo triangleHomeo
  isotropy s z := triangle.nonempty_stabilizer_mulEquiv
    (triangleHomeo_mem_openSquare s (triangle.fold z))

/-- The marking of the two triangles. -/
theorem pinched_homeo_mk (s : Bool) (p : triangle.chamber) :
    (pinched.homeo ⟨s, Quotient.mk _ (p : ℍ)⟩ : Square) = regionHomeo (toRegion s p) :=
  congrArg Subtype.val (triangle.orbitHomeo_mk triangleHomeo s p)

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- **The quadrilateral**: a structure without nodes. -/
def unpinched (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (he : IsMarking σ k e) :
    Square.orbifold.HyperbolicStructureWithNodes where
  nodes := ∅
  isSuborbifold_nodes := ⟨one_le_two, fun _ h => absurd h (notMem_empty _)⟩
  isCompact_nodes := isCompact_empty
  ι := Unit
  finite_ι := inferInstance
  group _ := (quadrilateral k hk).group
  properlyDiscontinuousSMul _ := (quadrilateral k hk).properlyDiscontinuousSMul
  finite_area _ := ⟨_, isFundamentalDomain_openChamber (quadrilateral k hk)
    fun i => (quadrilateralSide k i).volume_height_eq_zero,
      (lintegral_inv_im_sq _).trans_ne (volume_quadrilateral hk)⟩
  homeo := (quadrilateral k hk).orbitHomeo (quadrilateralHomeo hk e)
  isotropy _ z := (quadrilateral k hk).nonempty_stabilizer_mulEquiv
    (he.quadrilateralHomeo_mem_openSquare hσ hk hσ' ((quadrilateral k hk).fold z))

/-- The marking of the quadrilateral. -/
theorem unpinched_homeo_mk (hσ : 0 < σ) (hk : 0 < k) (hσ' : σ ≤ 1 / 4) (he : IsMarking σ k e)
    (q : (quadrilateral k hk).chamber) :
    ((unpinched hσ hk hσ' he).homeo ⟨(), Quotient.mk _ (q : ℍ)⟩ : Square) =
      regionHomeo (e (chamberHomeoQuad k hk q)) :=
  congrArg Subtype.val ((quadrilateral k hk).orbitHomeo_mk (quadrilateralHomeo hk e) () q)

end ComplementaryLemmas.Pinching
