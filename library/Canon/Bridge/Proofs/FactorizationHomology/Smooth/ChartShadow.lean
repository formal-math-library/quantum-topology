/-
The shadows of discs in a region of a chart.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.DiscsInRegion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SurfaceCharts
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShadowEquivalence

/-!
# Shadows of discs in a chart

A region inside an embedded plane is developed into the plane by the chart. The shadow of a disc in
it is its centre, framed by the chord to the image of `1/2`; it induces an equivalence of
fundamental groupoids when the region is connected.

## Main definitions

* `FactorizationHomology.Bridge.chartDevelop`, `FactorizationHomology.Bridge.chartShadow`.

## Main results

* `FactorizationHomology.Bridge.isDevelopingMap_chartDevelop`
* `FactorizationHomology.Bridge.isEquivalence_chartShadow`
-/

open Set Filter CategoryTheory Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Surface.{u} false} (χ : Surface.plane.{u} false ⟶ M) {V : Set M}
  (hV : V ⊆ range (embeddedPlane χ))

include hV in
theorem mem_chart_source (x : V) : x.1 ∈ (embeddedPlaneChart χ).source :=
  (embeddedPlaneChart_source χ).symm ▸ hV x.2

/-- The coordinate on a region of a chart. -/
def chartDevelop : C(V, ℂ) :=
  ⟨fun x => embeddedPlaneChart χ x.1, (embeddedPlaneChart χ).continuousOn.comp_continuous
    continuous_subtype_val (mem_chart_source χ hV)⟩

theorem chartDevelop_injective : Function.Injective (chartDevelop χ hV) := fun x y h =>
  Subtype.ext ((embeddedPlaneChart χ).injOn (mem_chart_source χ hV x) (mem_chart_source χ hV y) h)

theorem embeddedPlane_chartDevelop (x : V) : embeddedPlane χ (chartDevelop χ hV x) = x.1 :=
  (embeddedPlaneChart χ).left_inv (mem_chart_source χ hV x)

variable [BoundarylessManifold M.corners M] (hVo : IsOpen V)

/-- The coordinate develops a region of a chart. -/
theorem isDevelopingMap_chartDevelop :
    Canon.IsDevelopingMap ((surfaceOrientation M).restrict hVo) (chartDevelop χ hV) where
  isLocalHomeomorph := by
    have h : IsOpenEmbedding (chartDevelop χ hV) :=
      (embeddedPlaneChart χ).isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.of_comp (Set.inclusion (fun x hx => mem_chart_source χ hV ⟨x, hx⟩))
          (embeddedPlaneChart χ).open_source.isOpenEmbedding_subtypeVal
          hVo.isOpenEmbedding_subtypeVal)
    exact h.isLocalHomeomorph
  manifoldInterior_eq := eq_univ_of_forall fun x => by
    have : Nonempty V := ⟨x⟩
    exact ⟨((hVo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
      (embeddedPlaneChart χ)).trans planePoint.toHomeomorph.toOpenPartialHomeomorph,
      ⟨mem_univ _, mem_chart_source χ hV x⟩, mem_univ _⟩
  preserves := by
    rintro c ⟨e, he, hce, hcs⟩ x hx
    rw [hce]
    refine ((surfaceOrientation M).compatible e he (embeddedPlaneChart χ) (mem_range_self χ) x.1
      ⟨hcs hx, mem_chart_source χ hV x⟩).congr ?_
    filter_upwards [c.open_target.mem_nhds ((hce x) ▸ c.map_source hx)] with z hz
    have h : ((c.symm z : V) : M) = e.symm z := by
      conv_rhs => rw [← c.right_inv hz, hce]
      exact (e.left_inv (hcs (c.map_target hz))).symm
    simp [chartDevelop, h]

/-- The point `1/2` of the disc. -/
def halfDisc : Canon.PlaneDisc := ⟨1 / 2, by norm_num⟩

variable {r : ℕ}

theorem chord_ne_zero (e : Canon.DiscEmbeddings ((surfaceOrientation M).restrict hVo) r)
    (i : Fin r) :
    chartDevelop χ hV (e.1 (i, halfDisc)) - chartDevelop χ hV (e.centres i) ≠ 0 := by
  refine sub_ne_zero.2 fun h => ?_
  have h' := congrArg (fun q : Fin r × Canon.PlaneDisc => (q.2 : ℂ))
    (e.2.1.injective (chartDevelop_injective χ hV h))
  simp [halfDisc, Canon.planeDiscCentre] at h'

/-- The centres of discs in a region, framed by chords. -/
def chartShadow : C(Canon.DiscEmbeddings ((surfaceOrientation M).restrict hVo) r,
    Canon.FramedPoints V r) where
  toFun e := ⟨fun i => (e.centres i,
      chartDevelop χ hV (e.1 (i, halfDisc)) - chartDevelop χ hV (e.centres i)),
    e.injective_centres, chord_ne_zero χ hV hVo e⟩
  continuous_toFun := by
    have h : ∀ q : Fin r × Canon.PlaneDisc, Continuous
        fun e : Canon.DiscEmbeddings ((surfaceOrientation M).restrict hVo) r => e.1 q :=
      fun q => (continuous_eval_const q).comp continuous_subtype_val
    exact (continuous_pi fun i => (h _).prodMk
      (((chartDevelop χ hV).continuous.comp (h _)).sub
        ((chartDevelop χ hV).continuous.comp (h _)))).subtype_mk _

/-- On a connected region of a chart the shadow is an equivalence of fundamental groupoids. -/
theorem isEquivalence_chartShadow [ConnectedSpace V] :
    (FundamentalGroupoid.map (chartShadow χ hV hVo (r := r))).IsEquivalence :=
  Canon.IsShadowFraming.isEquivalence_map (isDevelopingMap_chartDevelop χ hV hVo)
    ⟨fun _ _ => rfl, fun e x a he i => ⟨1 / 2, one_half_pos, by
      show chartDevelop χ hV (e.1 (i, halfDisc)) - chartDevelop χ hV (e.centres i) = _
      rw [(he i).2, (he i).1]
      simp [halfDisc]
      ring⟩⟩

end FactorizationHomology.Bridge

end
