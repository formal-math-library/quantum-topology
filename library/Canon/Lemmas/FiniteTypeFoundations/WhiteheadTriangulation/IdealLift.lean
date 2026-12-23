/-
The lifts of the four tetrahedra of the Whitehead link.
-/
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.IdealCovering

/-!
# The lifts of the tetrahedra of the Whitehead link

The four tetrahedra of the complement of the Whitehead link lift to the ideal simplices on their
points at infinity, corners to corners.

## Main results

* `FiniteTypeFoundations.Whitehead.lift_mem_idealSimplex`
* `FiniteTypeFoundations.Whitehead.tendsto_lift`
-/

open Hyperbolic Filter Topology

namespace FiniteTypeFoundations.Whitehead

/-- The lifts go to the ideal simplices. -/
theorem lift_mem_idealSimplex (t : Fin 4) (x : stdSimplex ℝ (Fin 4))
    (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    octData.idealization.lift t x ∈ idealSimplex (octData.idealization.point t) := by
  have h := sum_sq_kleinPoint_lt t hx
  have e : octData.idealization.lift t x = Hyperbolic.Whitehead.place (kleinInv _ h) := by
    change (octLiftFun t x).toPoint = _
    rw [octLiftFun_of_lt t x h]
    rfl
  rw [e, show octData.idealization.point t = _ from funext (point_octIdealization t)]
  exact place_mem_idealSimplex t x.2 (kleinCoord_kleinInv h)

/-- They tend to the vertices at the corners. -/
theorem tendsto_lift (t i : Fin 4) : Tendsto (octData.idealization.lift t)
    (𝓝[≠] stdSimplex.vertex i) (idealNhds (octData.idealization.point t i)) := by
  refine (octData.idealization.tendsto_lift t i).resolve_right ?_
  rintro ⟨p, hp⟩
  have : T2Space (CuspCompactification Hyperbolic.Whitehead.group) :=
    isCuspCoordinates.t2Space_cuspCompactification isOriented_model
  have hc := CuspCompactification.continuous_mk.comp
    (CuspidalHalfSpace.isOpenEmbedding_ofPoint (Γ := Hyperbolic.Whitehead.group)).continuous
  have h₁ := (hc.tendsto p).comp hp
  have h₂ := ((octData.homeo.continuous.comp (octData.gluing.simplexMap t).continuous).tendsto
    (stdSimplex.vertex i)).mono_left (nhdsWithin_le_nhds (s := {stdSimplex.vertex i}ᶜ))
  have e := tendsto_nhds_unique (h₂.congr' ?_) h₁
  · exact CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ _
      (((congrArg _ (octLiftFun_vertex t i)).symm.trans (octHomeo_toSpace t _).symm).trans e)
  · filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx
    exact (octData.idealization.lift_spec t x hx).symm

end FiniteTypeFoundations.Whitehead
