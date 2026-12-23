/-
Linear maps between fields of tangent vectors along maps of manifolds, near a point.
-/
import Canon.Lemmas.BareCurves.Linear.MixedFields

/-!
# Linear maps between fields along maps

Let `g` and `h` be maps from a manifold to `X`.  Linear maps from a vector space to the tangent
spaces along `g`, or from these to the tangent spaces along `h`, are smooth at a point when they
carry smooth functions or fields to smooth fields.  When they are invertible at the point, they are
invertible near it, and the inverse maps are smooth.

## Main results

* `BareCurves.contMDiffAt_clm_apply_field`: smooth functions are carried to smooth fields.
* `BareCurves.eventually_isInvertible_field`, `BareCurves.contMDiffAt_inverse_apply_field`: maps
  from a vector space and their inverses.
* `BareCurves.eventually_isInvertible_of_field`, `BareCurves.contMDiffAt_inverse_of_field`: maps
  between tangent spaces and their inverses.
-/

open Filter Manifold Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {G H N : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N]
  [ChartedSpace H N] {g h : N → X} {q₀ : N}

/-- The changes of coordinates are invertible. -/
theorem isInvertible_tangentCoordChange {x y z : X} (hx : z ∈ (extChartAt 𝓘(ℝ, E) x).source)
    (hy : z ∈ (extChartAt 𝓘(ℝ, E) y).source) : (tangentCoordChange 𝓘(ℝ, E) x y z).IsInvertible := by
  refine .of_inverse (g := tangentCoordChange 𝓘(ℝ, E) y x z) ?_ ?_ <;> ext v
  · exact (tangentCoordChange_comp ⟨⟨hy, hx⟩, hy⟩).trans (tangentCoordChange_self hy)
  · exact (tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩).trans (tangentCoordChange_self hx)

section Values

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : N → F →L[ℝ] E} (hB : ∀ c, ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨g q, B q c⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
include hB

private theorem contMDiffAt_coordChange_clm : ContMDiffAt K 𝓘(ℝ, F →L[ℝ] E) ∞
    (fun q => (tangentCoordChange 𝓘(ℝ, E) (g q) (g q₀) (g q)).comp (B q)) q₀ :=
  contMDiffAt_clm fun c => (Bundle.contMDiffAt_totalSpace.1 (hB c)).2

/-- Linear maps to the tangent spaces carry smooth functions to smooth fields. -/
theorem contMDiffAt_clm_apply_field {z : N → F} (hz : ContMDiffAt K 𝓘(ℝ, F) ∞ z q₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, B q (z q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ :=
  Bundle.contMDiffAt_totalSpace.2 ⟨(Bundle.contMDiffAt_totalSpace.1 (hB 0)).1,
    (contMDiffAt_coordChange_clm hB).clm_apply hz⟩

variable (hi : (B q₀).IsInvertible)
include hi

omit hB [FiniteDimensional ℝ F] [TopologicalSpace N] in
private theorem isInvertible_coordChange_clm :
    ((tangentCoordChange 𝓘(ℝ, E) (g q₀) (g q₀) (g q₀)).comp (B q₀)).IsInvertible :=
  (isInvertible_tangentCoordChange (mem_extChartAt_source _) (mem_extChartAt_source _)).comp hi

/-- Invertible linear maps to the tangent spaces are near invertible ones. -/
theorem eventually_isInvertible_field : ∀ᶠ q in 𝓝 q₀, (B q).IsInvertible := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨e, he⟩ := isInvertible_coordChange_clm (g := g) hi
  filter_upwards [(contMDiffAt_coordChange_clm hB).continuousAt.eventually (he ▸ e.nhds),
    (Bundle.contMDiffAt_totalSpace.1 (hB 0)).1.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))] with q hq hgq
  obtain ⟨c, hc⟩ := isInvertible_tangentCoordChange (mem_extChartAt_source _) hgq
  exact ContinuousLinearMap.isInvertible_equiv_comp.1 (hc ▸ hq :)

/-- The inverse linear maps carry smooth fields to smooth functions. -/
theorem contMDiffAt_inverse_apply_field {w : N → E} (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, F) ∞ (fun q => (B q).inverse (w q)) q₀ := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h1 := (isInvertible_coordChange_clm (g := g) hi).contDiffAt_map_inverse (n := ∞)
    |>.contMDiffAt.comp q₀ (contMDiffAt_coordChange_clm hB)
  refine (h1.clm_apply (Bundle.contMDiffAt_totalSpace.1 hw).2).congr_of_eventuallyEq ?_
  filter_upwards [(Bundle.contMDiffAt_totalSpace.1 (hB 0)).1.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))] with q hgq
  have h2 := isInvertible_tangentCoordChange (mem_extChartAt_source _) hgq
  exact ((h2.inverse_comp_apply_of_left).trans (congrArg _ (h2.inverse_apply_self _))).symm

end Values

section Fields

variable [FiniteDimensional ℝ E] {T : N → E →L[ℝ] E} (hg : ContMDiffAt K 𝓘(ℝ, E) ∞ g q₀)
  (hT : ∀ w : N → E, ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ → ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨h q, T q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) (hi : (T q₀).IsInvertible)

omit [FiniteDimensional ℝ E] in
include hg in
/-- Vectors with constant coordinates. -/
theorem contMDiffAt_tangentCoordChange_field (v : E) : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q =>
    (⟨g q, tangentCoordChange 𝓘(ℝ, E) (g q₀) (g q) (g q) v⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ := by
  refine Bundle.contMDiffAt_totalSpace.2 ⟨hg, (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))] with q hq
  exact (tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source _⟩, hq⟩).trans
    (tangentCoordChange_self hq)

include hg hT

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_comp_tangentCoordChange_apply (c : E) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨h q, ((T q).comp
      (tangentCoordChange 𝓘(ℝ, E) (g q₀) (g q) (g q))) c⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ :=
  hT _ (contMDiffAt_tangentCoordChange_field hg c)

include hi

/-- Invertible linear maps between the tangent spaces are near invertible ones. -/
theorem eventually_isInvertible_of_field : ∀ᶠ q in 𝓝 q₀, (T q).IsInvertible := by
  have h1 (x : X) : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  filter_upwards [eventually_isInvertible_field (contMDiffAt_comp_tangentCoordChange_apply hg hT)
    (hi.comp (isInvertible_tangentCoordChange (h1 _) (h1 _))), hg.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))] with q hq hgq
  obtain ⟨c, hc⟩ := isInvertible_tangentCoordChange hgq (h1 (g q))
  rw [← hc] at hq
  exact ContinuousLinearMap.isInvertible_comp_equiv.1 hq

/-- The inverse linear maps carry smooth fields to smooth fields. -/
theorem contMDiffAt_inverse_of_field {w : N → E} (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨h q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, (T q).inverse (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ := by
  have h1 (x : X) : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  refine (contMDiffAt_clm_apply_field (fun c => contMDiffAt_tangentCoordChange_field hg c)
    (contMDiffAt_inverse_apply_field (contMDiffAt_comp_tangentCoordChange_apply hg hT)
      (hi.comp (isInvertible_tangentCoordChange (h1 _) (h1 _))) hw)).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))] with q hgq
  have h2 := isInvertible_tangentCoordChange hgq (h1 (g q))
  refine congrArg (fun v => (⟨g q, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
  rw [h2.inverse_comp_apply_of_right, h2.self_apply_inverse]

end Fields

end BareCurves
