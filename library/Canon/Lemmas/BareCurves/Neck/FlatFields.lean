/-
Fields along a curve in flat coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.FieldMaps
import Canon.Lemmas.BareCurves.Linear.FlatCharts
import Canon.Lemmas.BareCurves.Neck.Turns
import Canon.Lemmas.BareCurves.Node.FlatChart

/-!
# Fields in flat coordinates

In flat coordinates a field along a curve is a function with values in `ℂ³`, and the linearised
equation is the Cauchy-Riemann equation for this function.

## Main results

* `BareCurves.IsFlatChart.contMDiffAt_chartVector`, `BareCurves.IsFlatChart.contMDiffAt_inverse`:
  fields are smooth if and only if their coordinates are.
* `BareCurves.IsFlatChart.chartVector_linearisedEquation`: **the linearised equation**.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {t : ℝ}

namespace IsFlatChart

variable (h : IsFlatChart J₀ i φ U)
include h

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Tangent vectors are determined by their coordinates, which may be any. -/
theorem isInvertible_chartVector (hE : Module.finrank ℝ E = 6) {x : X} (hx : (t, x) ∈ U) :
    (chartVector (E := E) (φ t) x).IsInvertible := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have h1 : Function.Injective (chartVector (E := E) (φ t) x) := h.injective_mfderiv _ hx
  have h2 : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℂ) := by
    rw [hE, Module.finrank_pi_fintype]
    simp
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq
    (chartVector (E := E) (φ t) x).toLinearMap h1 h2).toContinuousLinearEquiv, by ext; rfl⟩

section Fields

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {f : N → X} {q₀ : N}

section Family

variable {e : N → ℝ} (hq : (e q₀, f q₀) ∈ U) (he : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ e q₀)
include hq he

/-- The coordinates of a smooth field are smooth, also when the chart moves. -/
theorem contMDiffAt_chartVector_family {w : N → E} (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => chartVector (φ (e q)) (f q) (w q)) q₀ := by
  have hf : ContMDiffAt K 𝓘(ℝ, E) ∞ f q₀ := (Bundle.contMDiffAt_totalSpace.1 hw).1
  have h0 := h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)
  have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (Function.uncurry fun r : ℝ × X => φ r.1) ((e q₀, f q₀), f q₀) :=
    ContMDiffAt.comp (g := fun q : ℝ × X => φ q.1 q.2) (f := fun r : (ℝ × X) × X => (r.1.1, r.2))
      ((e q₀, f q₀), f q₀) h0 ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have h2 := (ContMDiffAt.mfderiv (m := ∞) (fun r : ℝ × X => φ r.1) Prod.snd h1 contMDiffAt_snd
    (by simp)).comp q₀ (he.prodMk hf)
  have h3 := ContMDiffAt.clm_apply_of_inCoordinates (E₁ := (TangentSpace 𝓘(ℝ, E) : X → Type))
    (E₂ := (TangentSpace 𝓘(ℝ, Fin 3 → ℂ) : (Fin 3 → ℂ) → Type)) (b₁ := f)
    (b₂ := fun q => φ (e q) (f q))
    (ϕ := fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (e q)) (f q)) (v := w) h2 hw
    (h0.comp q₀ (he.prodMk hf))
  exact (contMDiff_snd_tangentBundle_modelSpace _ 𝓘(ℝ, Fin 3 → ℂ)).contMDiffAt.comp q₀ h3

/-- Fields with smooth coordinates are smooth, also when the chart moves. -/
theorem contMDiffAt_inverse_family (hE : Module.finrank ℝ E = 6) (hf : ContMDiffAt K 𝓘(ℝ, E) ∞ f q₀)
    {z : N → Fin 3 → ℂ} (hz : ContMDiffAt K 𝓘(ℝ, Fin 3 → ℂ) ∞ z q₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨f q,
      (chartVector (E := E) (φ (e q)) (f q)).inverse (z q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have h1 (x : X) : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
  let A (q : N) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (f q₀) (f q) (f q)
  let M (q : N) : E →L[ℝ] Fin 3 → ℂ := (chartVector (φ (e q)) (f q)).comp (A q)
  have hM : ContMDiffAt K 𝓘(ℝ, E →L[ℝ] Fin 3 → ℂ) ∞ M q₀ := contMDiffAt_clm fun c =>
    h.contMDiffAt_chartVector_family hq he (contMDiffAt_tangentCoordChange_field hf c)
  have hi : (M q₀).IsInvertible := (h.isInvertible_chartVector hE hq).comp
    (isInvertible_tangentCoordChange (h1 _) (h1 _))
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h3 := (hi.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp q₀ hM
  refine (contMDiffAt_clm_apply_field (contMDiffAt_tangentCoordChange_field hf)
    (h3.clm_apply hz)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f q₀))] with q hgq
  have h2 := isInvertible_tangentCoordChange hgq (h1 (f q))
  refine congrArg (fun v => (⟨f q, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
  change _ = A q (((chartVector (φ (e q)) (f q)).comp (A q)).inverse (z q))
  rw [h2.inverse_comp_apply_of_right, h2.self_apply_inverse]

end Family

variable (hq : (t, f q₀) ∈ U)
include hq

/-- The coordinates of a smooth field are smooth. -/
theorem contMDiffAt_chartVector {w : N → E} (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q => chartVector (φ t) (f q) (w q)) q₀ :=
  h.contMDiffAt_chartVector_family hq contMDiffAt_const hw

/-- Fields with smooth coordinates are smooth. -/
theorem contMDiffAt_inverse (hE : Module.finrank ℝ E = 6) (hf : ContMDiffAt K 𝓘(ℝ, E) ∞ f q₀)
    {z : N → Fin 3 → ℂ} (hz : ContMDiffAt K 𝓘(ℝ, Fin 3 → ℂ) ∞ z q₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨f q,
      (chartVector (E := E) (φ t) (f q)).inverse (z q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ :=
  h.contMDiffAt_inverse_family hq contMDiffAt_const hE hf hz

end Fields

/-- In flat coordinates **the linearised equation** is the Cauchy-Riemann equation. -/
theorem chartVector_linearisedEquation {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X} (hJ : IsAlmostComplexStructure (J₀ t))
    (hu : ∀ p v, curveDeriv (E := E) u p (turn v) =
      structureAt (J₀ t) (u p) (curveDeriv u p v)) {w : S → E} (hw : IsSmoothAlong u w) {p : S}
    (hp : (t, u p) ∈ U) (a : EuclideanSpace ℝ (Fin 2)) :
    chartVector (φ t) (u p) (linearisedEquation (J₀ t) u w p a) =
      dbar (fun q => chartVector (φ t) (u q) (w q)) p a :=
  mfderiv_linearisedEquation_of_chart hJ hu hw (h.contMDiffAt hp)
    ((continuousAt_const.prodMk continuousAt_id).eventually (h.isOpen.mem_nhds hp) |>.mono
      fun _ hx => h.mfderiv_structure _ hx) a

end IsFlatChart

end BareCurves

end
