/-
One chart of a bounded sequence of holomorphic triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BoundedPiece
import Canon.Lemmas.FloerAnalysis.TRI.VertexLimit

/-!
# A chart of a bounded sequence

In each of the three charts a sequence of holomorphic triangles is a sequence of solutions of
converging equations with bounded energy and no energy in small discs.  It then has bounded
derivatives, pointwise limits of subsequences solve the limit equation and converge at the end of
the chart, and the slices at that end satisfy the input of breaking.

## Main definitions

* `FloerAnalysis.IsBoundedChart`: the hypotheses in one chart.

## Main results

* `FloerAnalysis.IsBoundedChart.exists_bounds`: bounds on all derivatives.
* `FloerAnalysis.IsBoundedChart.isStripSolution_limit`,
  `FloerAnalysis.IsBoundedChart.exists_end`: the limit and its end.
* `FloerAnalysis.IsBoundedChart.toBoundedEnd`: the chart as a bounded piece with an end.
* `FloerAnalysis.IsBoundedChart.exists_input`: the input of breaking.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The triangles `u n`, holomorphic for `J n`, in the chart of the strip turned by `r` on the
open set `D`, whose end `σ t ≥ T` lies in `D` and carries paths converging to `P`: solutions of
equations that converge to that of `J'`, with Dirichlet integral at most `A` and little of it in
small discs, and with tamed corners. -/
structure IsBoundedChart (T₀ T₁ : Set X) (e : X → W) (r : Circle) (σ : ℝ) (D : Set (ℝ × ℝ))
    (T A : ℝ) (J : ℕ → ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : ℕ → C(closedBall (0 : ℂ) 1, X)) : Prop where
  target : IsStripTarget (E := E) T₀ T₁ e
  sign : σ = 1 ∨ σ = -1
  isOpen : IsOpen D
  avoid : ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ,
    discChart (r : ℂ) (p.1 + p.2 * I) ∉ triangleVertices
  window : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 → closedBall z 1 ⊆ D
  solution : ∀ n, IsStripSolution T₀ T₁ (fun p => J n (discChart (r : ℂ) (p.1 + p.2 * I))) D
    (cornerForm (r : ℂ) (diskExtension (u n)))
  family : IsLocalStructureFamily T₀ T₁ D
    (fun n (p : ℝ × ℝ) => J n (discChart (r : ℂ) (p.1 + p.2 * I)))
  small : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) w‖ ^ 2) ≤
          ENNReal.ofReal η
  energy : ∀ n, dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
    ENNReal.ofReal A
  tendsto_coeff : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D →
    ∀ y ∈ (chartAt E x).target, Tendsto (fun p : ℕ × E =>
        chartCoeff (chartAt E x) (fun q => J p.1 (discChart (r : ℂ) (q.1 + q.2 * I))) (z, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt E x) (fun q => J' (discChart (r : ℂ) (q.1 + q.2 * I))) (z, y)))
  path : ∃ Pn : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
    (∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 →
      J n (discChart (r : ℂ) (z.1 + z.2 * I)) = Pn n z.1) ∧
    ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => Pn p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y)))
  path_sq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
    P z.1 x (P z.1 x v) = -v
  path_continuous : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y)))
  corner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P z.1) x

end Structure

namespace IsBoundedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {T₀ T₁ : Set X} {e : X → W} {r : Circle} {σ T A : ℝ} {D : Set (ℝ × ℝ)}
  {J : ℕ → ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)}

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The point of the disc of a point of the domain in the strip. -/
theorem exists_point (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) {p : ℝ × ℝ}
    (hp : p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) = discChart (r : ℂ) (p.1 + p.2 * I) ∧
      (z : ℂ) ∉ triangleVertices :=
  ⟨⟨_, mem_closedBall_zero_iff.2 (norm_discChart_le (Circle.norm_coe r)
    (by rw [re_coord]; exact hp.2.1))⟩, rfl, h.avoid p hp⟩

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The chart is a bounded piece with an end. -/
theorem toBoundedEnd (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) :
    IsBoundedEnd T₀ T₁ e D σ T A (fun n p => J n (discChart (r : ℂ) (p.1 + p.2 * I)))
      (fun p => J' (discChart (r : ℂ) (p.1 + p.2 * I))) P
      (fun n => cornerForm (r : ℂ) (diskExtension (u n))) where
  target := h.target
  isOpen := h.isOpen
  solution := h.solution
  family := h.family
  small := h.small
  tendsto_coeff := h.tendsto_coeff
  sign := h.sign
  window := h.window
  energy := h.energy
  path := h.path
  path_sq := h.path_sq
  path_continuous := h.path_continuous
  corner := h.corner

omit [FiniteDimensional ℝ W] in
/-- The derivatives are bounded at every distance from the boundary of the domain. -/
theorem exists_bounds (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) :
    ∃ C : ℝ → ℕ → ℝ, ∀ ρ > (0 : ℝ), ∀ k, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z ρ ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm (r : ℂ) (diskExtension (u n)))
        (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C ρ k :=
  h.toBoundedEnd.exists_bounds

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- Pointwise convergence off the vertices gives it in the chart. -/
theorem tendsto_cornerForm (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) {φ : ℕ → ℕ} {f : ℂ → X}
    (hlim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (f z))) {p : ℝ × ℝ}
    (hp : p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    Tendsto (fun n => cornerForm (r : ℂ) (diskExtension (u (φ n))) p) atTop
      (𝓝 (cornerForm (r : ℂ) f p)) := by
  obtain ⟨z, hz, hzv⟩ := h.exists_point hp
  simp only [cornerForm, ← hz]
  refine (hlim z hzv).congr fun n => ?_
  rw [diskExtension, dif_pos z.2]

/-- A pointwise limit of a subsequence solves the limit equation in the chart. -/
theorem isStripSolution_limit (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {f : ℂ → X}
    (hlim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (f z))) :
    IsStripSolution T₀ T₁ (fun p => J' (discChart (r : ℂ) (p.1 + p.2 * I))) D
      (cornerForm (r : ℂ) f) :=
  h.toBoundedEnd.isStripSolution_limit hφ.tendsto_atTop fun _ hp => h.tendsto_cornerForm hlim hp

/-- A pointwise limit of a subsequence converges at the end of the chart to a common point. -/
theorem exists_end (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {f : ℂ → X}
    (hlim : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ triangleVertices →
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (f z))) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (cornerForm (r : ℂ) f z)) (e q) < ε :=
  h.toBoundedEnd.exists_end hφ.tendsto_atTop fun _ hp => h.tendsto_cornerForm hlim hp

/-- The slices at the end satisfy the input of breaking, after the time `b`. -/
theorem exists_input (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) {b : ℝ} (hb : T ≤ b) :
    ∃ (C : ℕ → ℝ) (ε κ : ℝ), CornerBreaking.Input (IsEndLine T₀ T₁ e P A C σ)
      (ContinuousMap.const _ '' (T₀ ∩ T₁)) ε κ (fun n => endSlice r σ (u n)) (fun _ => b)
      (fun n => endEnergy σ (e ∘ cornerForm (r : ℂ) (diskExtension (u n)))) :=
  h.toBoundedEnd.exists_input hb (fun n t s => endSlice_apply r σ (u n) t s)
    fun n => continuous_endSlice r σ (u n)

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The energy beyond a time is at most the bound. -/
theorem endEnergy_le (h : IsBoundedChart T₀ T₁ e r σ D T A J J' P u) (n : ℕ) (t : ℝ) :
    endEnergy σ (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) t ≤ max A 0 :=
  h.toBoundedEnd.endEnergy_le n t

end IsBoundedChart

end FloerAnalysis
