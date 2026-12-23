/-
The middle of a reversed edge is the apex of a cone on the projective plane.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Cone
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ReversedEdge
import Canon.TuraevViro.IdealTriangulation.ConeNeighbourhood
import Canon.TuraevViro.IdealTriangulation.Coordinates
import Canon.TuraevViro.IdealTriangulation.ReversedEdge

/-!
# The middle of a reversed edge

If all vertices of a triangulation by glued tetrahedra are truncated, the middle of a reversed edge
has arbitrarily small neighbourhoods that are open cones on the projective plane, with the middle at
the apex.  So it has no chart.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_isOpenConeNeighbourhood`: the neighbourhoods.
* `ComparisonTheorems.IdealTriangulation.notMem_source_of_isReversedEdge`: there is no chart.
-/

open Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- There is a projective plane. -/
theorem exists_isProjectivePlane :
    ∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P := by
  let r : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { r := fun v w => v = w ∨ v = -w
      iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm fun h => by rw [h, neg_neg], by
        rintro u v w (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg _)]⟩ }
  exact ⟨Quotient r, inferInstance, Quotient.mk r, isQuotientMap_quot_mk, fun _ _ => Quotient.eq⟩

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (hI : ∀ t a, T.ideal t a)
  {t : T.Tet} {b c : Fin 4} (h : IsReversedEdge T t b c) {x : Fin 4 → ℝ} {p : M}
  (hp : HasCoordinates T t x p) (hb : x b = 1 / 2) (hc : x c = 1 / 2)
include hI h hp hb hc

/-- The middle of a reversed edge has arbitrarily small neighbourhoods that are open cones on the
projective plane. -/
theorem exists_isOpenConeNeighbourhood {P : Type*} [TopologicalSpace P]
    (hP : Surface.IsProjectivePlane P) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpenConeNeighbourhood p V P := by
  obtain ⟨hx, rfl⟩ := hp
  obtain ⟨f, h0, h1, h2, h3⟩ := exists_antipodal_map_of_eqvGen T hI h.1 h.2 ⟨x, hx⟩ hb hc
  rw [← h0] at hU ⊢
  exact exists_isOpen_homeomorph_openCone hP (by norm_num) h1 h2 h3 hU

/-- The middle of a reversed edge has no chart. -/
theorem notMem_source_of_isReversedEdge (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    p ∉ Φ.source := by
  obtain ⟨P, _, hP⟩ := exists_isProjectivePlane
  obtain ⟨V, -, hV, _, e, he⟩ := exists_isOpenConeNeighbourhood T hI h hp hb hc hP Filter.univ_mem
  exact notMem_source_of_homeomorph_openCone hP hV e he (by norm_num) Φ

end ComparisonTheorems.IdealTriangulation
