/-
Removing finitely many points from a connected surface without boundary.
-/
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.Topology.PuncturedPreconnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.Lemmas.FactorizationHomology.ModelDisk
import Canon.Lemmas.FactorizationHomology.PuncturedConnected.Basic

/-!
# Complements of finite sets in connected surfaces

A connected surface without boundary stays connected when finitely many points are removed.

* `FactorizationHomology.Surface.exists_isOpen_isPreconnected_diff_singleton`: a point of a
  surface without boundary has arbitrarily small open neighbourhoods that stay preconnected
  when the point is removed.
* `FactorizationHomology.Surface.isPreconnected_compl_finset`: in a preconnected surface without
  boundary, the complement of a finite set is preconnected.
-/

open Set Metric Topology

open scoped Manifold

universe u

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- A point `p` of a surface without boundary has, inside every open set that contains it, an
open neighbourhood `W` such that `W` without `p` is preconnected: the image in a chart of a
small ball without its centre. -/
theorem exists_isOpen_isPreconnected_diff_singleton (N : Surface.{u} s)
    [BoundarylessManifold N.corners N] (p : N) {O : Set N} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ IsPreconnected (W \ {p}) := by
  have hint : extChartAt N.corners p p ∈ interior (range N.corners) :=
    BoundarylessManifold.isInteriorPoint (I := N.corners)
  have h1 : (extChartAt N.corners p).target ∈ 𝓝 (extChartAt N.corners p p) := by
    have h := extChartAt_target_mem_nhdsWithin (I := N.corners) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] at h
  have h2 : (extChartAt N.corners p).symm ⁻¹' O ∈ 𝓝 (extChartAt N.corners p p) :=
    extChartAt_preimage_mem_nhds (hO.mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  refine ⟨(extChartAt N.corners p).symm '' ball (extChartAt N.corners p p) r, ?_,
    ⟨_, mem_ball_self hr, extChartAt_to_inv p⟩, ?_, ?_⟩
  · rw [(extChartAt N.corners p).symm_image_eq_source_inter_preimage fun y hy => (hball hy).1]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      isOpen_ball
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2
  · have h3 : (extChartAt N.corners p).symm '' ball (extChartAt N.corners p p) r \ {p} =
        (extChartAt N.corners p).symm ''
          (ball (extChartAt N.corners p p) r \ {extChartAt N.corners p p}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        refine ⟨y, ⟨hy, fun h => hx ?_⟩, rfl⟩
        rw [mem_singleton_iff] at h ⊢
        rw [h]
        exact extChartAt_to_inv p
      · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, fun h => hyp ?_⟩
        rw [mem_singleton_iff] at h ⊢
        have h4 := congrArg (extChartAt N.corners p) h
        rwa [(extChartAt N.corners p).right_inv (hball hy).1] at h4
    rw [h3]
    refine (Metric.isPreconnected_ball_diff_center ?_ _ _).image _
      ((continuousOn_extChartAt_symm p).mono fun y hy => (hball hy.1).1)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num

/-- In a preconnected surface without boundary, the complement of a finite set of points is
preconnected. -/
theorem isPreconnected_compl_finset (N : Surface.{u} s) [PreconnectedSpace N]
    [BoundarylessManifold N.corners N] (F : Finset N) : IsPreconnected ((↑F : Set N)ᶜ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | insert p F hp ih =>
    obtain ⟨W, hW, hpW, hWO, hW'⟩ := exists_isOpen_isPreconnected_diff_singleton N p
      F.finite_toSet.isClosed.isOpen_compl (by simpa using hp)
    have h1 : ((↑(insert p F) : Set N))ᶜ = (↑F : Set N)ᶜ \ {p} := by
      ext x
      simp [not_or, and_comm]
    rw [h1]
    exact ih.diff_singleton_of_isOpen hW hWO hpW hW'

end Surface

end FactorizationHomology
