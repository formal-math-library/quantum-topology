/-
Charts over an immersed plane domain.
-/
import Canon.Geometry.Manifold.RiemannSurface

/-!
# Charts over an immersed plane domain

A local biholomorphism `h` of an open plane set `O` into a surface has at every point of `O` a
chart of the maximal atlas inverse to it there.  Such charts take the place of one chart when a
piece of the surface, as the image of a region in the strip over an annulus, is covered several
times.  Near a common point two of them agree.

## Main definitions

* `FloerAnalysis.IsImmersedChart`: a plane set, its map to the surface and the charts along it.

## Main results

* `FloerAnalysis.IsImmersedChart.eventuallyEq_symm`, `eventuallyEq_chart`: two charts agree.
* `FloerAnalysis.isImmersedChart_of_mem_maximalAtlas`: one chart is an immersed chart.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- `χ z` is for every point `z` of the open set `O` a chart of the maximal atlas whose inverse
is `h` and whose target contains `z`. -/
structure IsImmersedChart (h : ℂ → S) (O : Set ℂ) (χ : ℂ → OpenPartialHomeomorph S ℂ) : Prop where
  /-- The plane set is open. -/
  isOpen : IsOpen O
  /-- The charts are in the maximal atlas. -/
  mem_maximalAtlas : ∀ z ∈ O, χ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  /-- Each is a chart about its point. -/
  mem_target : ∀ z ∈ O, z ∈ (χ z).target
  /-- Each is inverse to the map. -/
  eqOn : ∀ z ∈ O, EqOn (χ z).symm h (χ z).target

/-- One chart of the maximal atlas is an immersed chart. -/
theorem isImmersedChart_of_mem_maximalAtlas {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    IsImmersedChart φ.symm φ.target fun _ => φ :=
  ⟨φ.open_target, fun _ _ => hφ, fun _ hz => hz, fun _ _ _ _ => rfl⟩

namespace IsImmersedChart

variable {h : ℂ → S} {O : Set ℂ} {χ : ℂ → OpenPartialHomeomorph S ℂ}
  (hh : IsImmersedChart h O χ) {z z₀ : ℂ}

include hh

/-- A point near `z₀` goes into the domain of the chart at `z₀`, with itself as coordinate. -/
theorem mem_source_of_mem_target (hz₀ : z₀ ∈ O) (hz : z ∈ (χ z₀).target) :
    h z ∈ (χ z₀).source ∧ χ z₀ (h z) = z := by
  rw [← hh.eqOn z₀ hz₀ hz]
  exact ⟨(χ z₀).map_target hz, (χ z₀).right_inv hz⟩

/-- The image of a point is in the domain of its chart, with the point as coordinate. -/
theorem mem_source (hz : z ∈ O) : h z ∈ (χ z).source ∧ χ z (h z) = z :=
  hh.mem_source_of_mem_target hz (hh.mem_target z hz)

/-- The map is continuous. -/
theorem continuousAt (hz : z ∈ O) : ContinuousAt h z :=
  ((χ z).continuousAt_symm (hh.mem_target z hz)).congr
    (eventually_of_mem ((χ z).open_target.mem_nhds (hh.mem_target z hz)) (hh.eqOn z hz))

/-- The inverses of two charts agree near a common point. -/
theorem eventuallyEq_symm (hz₀ : z₀ ∈ O) (hz : z ∈ O) (hmem : z ∈ (χ z₀).target) :
    (χ z).symm =ᶠ[𝓝 z] (χ z₀).symm :=
  eventually_of_mem (inter_mem ((χ z).open_target.mem_nhds (hh.mem_target z hz))
    ((χ z₀).open_target.mem_nhds hmem)) fun _ hw =>
      (hh.eqOn z hz hw.1).trans (hh.eqOn z₀ hz₀ hw.2).symm

/-- Two charts agree near the image of a common point. -/
theorem eventuallyEq_chart (hz₀ : z₀ ∈ O) (hz : z ∈ O) (hmem : z ∈ (χ z₀).target) :
    χ z =ᶠ[𝓝 (h z)] χ z₀ := by
  obtain ⟨hs, he⟩ := hh.mem_source hz
  obtain ⟨hs₀, -⟩ := hh.mem_source_of_mem_target hz₀ hmem
  have hc : ContinuousAt (χ z) (h z) := (χ z).continuousAt hs
  filter_upwards [(χ z).open_source.mem_nhds hs, (χ z₀).open_source.mem_nhds hs₀,
    hc.eventually_mem ((χ z₀).open_target.mem_nhds (he.symm ▸ hmem))] with q hq hq₀ hw
  have e : h (χ z q) = q := by rw [← hh.eqOn z hz ((χ z).map_source hq), (χ z).left_inv hq]
  rw [← (hh.mem_source_of_mem_target hz₀ hw).2, e]

/-- Along a continuous map into the domain the charts are locally constant as germs. -/
theorem eventually_chart_eq {s : Set ℂ} {w : ℂ → ℂ} (hw : ContinuousWithinAt w s z₀)
    (hm : MapsTo w s O) (hz₀ : z₀ ∈ s) :
    ∀ᶠ t in 𝓝[s] z₀, h (w t) ∈ (χ (w z₀)).source ∧
      χ (w t) (h (w t)) = χ (w z₀) (h (w t)) ∧
      (χ (w t)).symm =ᶠ[𝓝 (χ (w t) (h (w t)))] (χ (w z₀)).symm := by
  filter_upwards [self_mem_nhdsWithin, hw.eventually_mem
    ((χ (w z₀)).open_target.mem_nhds (hh.mem_target _ (hm hz₀)))] with t hts ht
  obtain ⟨hs, he⟩ := hh.mem_source_of_mem_target (hm hz₀) ht
  have e := (hh.mem_source (hm hts)).2
  exact ⟨hs, e.trans he.symm, by rw [e]; exact hh.eventuallyEq_symm (hm hz₀) (hm hts) ht⟩

end IsImmersedChart

end FloerAnalysis
