/-
The embeddings that push a surface away from the end of a collar.
-/
import Canon.FactorizationHomology.Collar
import Canon.Lemmas.FactorizationHomology.CollarExtend
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# Pushing a surface along a collar

A surface with a disc glued along an interval of its boundary is isotopic to the surface.  In
the coordinates of a collar the corresponding embeddings of the surface in itself change the
first coordinate alone.

## Main definitions

* `Surface.push c hc β hβ`: the embedding of `S` in itself given by an increasing map `β`
  that fixes the nonpositive numbers.
-/

universe u

open scoped Manifold ContDiff Topology
open CategoryTheory

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace Surface

variable {S : Surface.{u} false}

/-- When `β` fixes the nonpositive numbers, the embedding `planeProd β IncreasingMap.id` of the
plane fixes the points whose first coordinate is negative. -/
theorem planeProd_apply_of_fixesNonpos {β : IncreasingMap} (hβ : β.FixesNonpos)
    (p : Surface.plane.{u} false)
    (hp : p ∉ {p | 0 ≤ ModelDisk.toPlane p 0}) :
    Hom.toContinuousMap (planeProd.{u} β IncreasingMap.id) p = p := by
  have hp' : ModelDisk.toPlane p 0 ≤ 0 := le_of_lt (not_le.1 hp)
  have h : ModelDisk.toPlane (Hom.toContinuousMap (planeProd.{u} β IncreasingMap.id) p) =
      ModelDisk.toPlane p := by
    refine (toPlane_forget_map_planeProd β IncreasingMap.id p).trans ?_
    ext i
    fin_cases i
    · exact (PlaneMap.prod_apply_zero _ _ _).trans (hβ _ hp')
    · exact PlaneMap.prod_apply_one _ _ _
  exact (ModelDisk.ofPlane_toPlane _).symm.trans
    ((congrArg ModelDisk.ofPlane.{u} h).trans (ModelDisk.ofPlane_toPlane _))

/-- The oriented embedding of `S` in itself that slides `S` along the collar `c` by an increasing
map `β` that fixes the nonpositive numbers: in the coordinates `(x, y)` of the collar it is
`(x, y) ↦ (β x, y)`, and it is the identity outside the collar.

See more: standard notion (an auxiliary embedding: a surface slid along a collar and fixed outside it)
Convention: a collar is an embedding of the plane proper at every depth `t ≤ x` (`IsProperAtEnd`), which marks the interval at the end `x = +∞`; when `β` is bounded above the image meets the collar below that bound, off the interval. -/
def push (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) (β : IncreasingMap)
    (hβ : β.FixesNonpos) : S ⟶ S :=
  extend c (planeProd β IncreasingMap.id) {p | 0 ≤ ModelDisk.toPlane p 0}
    (hc 0)
    (planeProd_apply_of_fixesNonpos hβ)

end Surface

end FactorizationHomology

end
