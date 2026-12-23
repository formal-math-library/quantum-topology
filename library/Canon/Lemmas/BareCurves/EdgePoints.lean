/-
Charts of a surface in the coordinates of a half plane.
-/
import Canon.Lemmas.BareCurves.PointEquation
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Coordinates along the edge

The point `edgePoint c z` depends continuously on `z`, and on `edgeDomain c` it determines `z`.  It
is an interior point where the first coordinate is positive.

## Main results

* `BareCurves.exists_edgePoint_eq`: each point in the chart has coordinates.
* `BareCurves.edgePoint_mem_interior_iff`: the interior points.
-/

open EuclideanHalfSpace Manifold Set Topology
open scoped ContDiff

namespace BareCurves

variable {S : Type} [TopologicalSpace S] {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {z : ℝ × ℝ}

/-- The point with given coordinates is in the chart. -/
theorem edgePoint_mem_source (hz : z ∈ edgeDomain c) : edgePoint c z ∈ c.source :=
  c.map_target hz.2

/-- Each point in the chart has coordinates. -/
theorem exists_edgePoint_eq {p : S} (hp : p ∈ c.source) :
    ∃ z ∈ edgeDomain c, edgePoint c z = p := by
  have h : ofComplex ⟨-(-(toComplex (c p)).re), (toComplex (c p)).im⟩ = c p := by
    rw [neg_neg]
    exact ofComplex_toComplex _
  refine ⟨((toComplex (c p)).im, -(toComplex (c p)).re), ⟨(c p).2, ?_⟩, ?_⟩
  · rw [h]
    exact c.map_source hp
  · rw [edgePoint, h, c.left_inv hp]

/-- The coordinates, read off in the chart. -/
theorem toComplex_edgePoint (hz : z ∈ edgeDomain c) :
    toComplex (c (edgePoint c z)) = ⟨-z.2, z.1⟩ := by
  rw [edgePoint, c.right_inv hz.2, toComplex_ofComplex hz.1]

/-- Different coordinates are those of different points. -/
theorem injOn_edgePoint : InjOn (edgePoint c) (edgeDomain c) := fun z hz w hw h => by
  have h1 := (toComplex_edgePoint hz).symm.trans (h ▸ toComplex_edgePoint hw)
  exact Prod.ext (congrArg Complex.im h1) (neg_injective (congrArg Complex.re h1))

/-- The complex coordinate depends continuously on the pair. -/
theorem continuous_edge : Continuous fun z : ℝ × ℝ => ofComplex ⟨-z.2, z.1⟩ := by
  refine continuous_ofComplex.comp ?_
  have h : (fun z : ℝ × ℝ => (⟨-z.2, z.1⟩ : ℂ)) = fun z : ℝ × ℝ => -(z.2 : ℂ) + z.1 * Complex.I :=
    funext fun z => Complex.ext (by simp) (by simp)
  rw [h]
  fun_prop

/-- The point depends continuously on the coordinates. -/
theorem continuousAt_edgePoint (hz : z ∈ edgeDomain c) : ContinuousAt (edgePoint c) z :=
  ContinuousAt.comp (f := fun z : ℝ × ℝ => ofComplex ⟨-z.2, z.1⟩) (c.continuousAt_symm hz.2)
    continuous_edge.continuousAt

/-- The domain of the coordinates is a neighbourhood of its points off the edge. -/
theorem edgeDomain_mem_nhds (hz : z ∈ edgeDomain c) (h0 : 0 < z.1) : edgeDomain c ∈ 𝓝 z :=
  Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds h0))
    (continuous_edge.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hz.2))

/-- The points off the edge are the interior points. -/
theorem edgePoint_mem_interior_iff [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (hc : c ∈ atlas (EuclideanHalfSpace 2) S) (hz : z ∈ edgeDomain c) :
    edgePoint c z ∈ (𝓡∂ 2).interior S ↔ 0 < z.1 :=
  (BorderedRiemannSurface.isInteriorPoint_iff hc (edgePoint_mem_source hz)).trans
    (by rw [toComplex_edgePoint hz])

end BareCurves
