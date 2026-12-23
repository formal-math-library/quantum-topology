import Canon.Lemmas.Bordism.ColouredUnitSquare
import Canon.Lemmas.Topology.CircleMaps

/-!
# The coloured edges of the unit square are not circles

The coloured boundary `∂₁ = {s = 0} ∪ {s = 1}` of the unit square of
`Canon.Lemmas.Bordism.ColouredUnitSquare` has two connected components, its left and right
edges.  Each of them is an arc: the coordinate `t` maps it injectively to the line, and no
continuous real function on a circle is injective.

* `ColouredUnitSquare.sc_eq_of_mem_connectedComponent`: the coordinate `s` is constant on a
  component of the coloured boundary.
* `ColouredUnitSquare.isEmpty_connectedComponent_homeomorph_circle`: no component of the coloured
  boundary is homeomorphic to the circle.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology SquareTwoBordism

/-- Two points in one connected component of the coloured boundary of the unit square lie on
the same edge: they have the same coordinate `s`. -/
theorem sc_eq_of_mem_connectedComponent {x y : janichStructure.face 1}
    (hy : y ∈ connectedComponent x) : sc y.1 = sc x.1 := by
  have hs : side y = side x := by
    have := congrArg continuous_side.connectedComponentsLift
      (ConnectedComponents.coe_eq_coe'.2 hy)
    simpa [Continuous.connectedComponentsLift_apply_coe] using this
  rcases sc_eq_zero_or_one x with hx | hx <;> rcases sc_eq_zero_or_one y with hy' | hy'
  · exact hy'.trans hx.symm
  · simp [side, hx, hy'] at hs
    norm_num at hs
  · simp [side, hx, hy'] at hs
    norm_num at hs
  · exact hy'.trans hx.symm

/-- No connected component of the coloured boundary of the unit square is homeomorphic to the
circle: the coordinate `t` is a continuous injective real function on it. -/
theorem isEmpty_connectedComponent_homeomorph_circle (x : janichStructure.face 1) :
    IsEmpty (connectedComponent x ≃ₜ Circle) := by
  refine ⟨fun e => ?_⟩
  have hf : Continuous fun z : Circle => (tc (e.symm z).1.1 : ℝ) :=
    continuous_tc.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp e.symm.continuous))
  refine Circle.not_injective_of_continuous hf fun z w h => ?_
  have hs : sc (e.symm z).1.1 = sc (e.symm w).1.1 :=
    (sc_eq_of_mem_connectedComponent (e.symm z).2).trans
      (sc_eq_of_mem_connectedComponent (e.symm w).2).symm
  exact e.symm.injective (Subtype.ext (Subtype.ext (ext_coord (congrArg Subtype.val hs) h)))

end ColouredUnitSquare
