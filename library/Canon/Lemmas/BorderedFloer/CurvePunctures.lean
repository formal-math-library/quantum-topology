/-
The punctures of a curve of a bordered diagram are finite, disjoint and on the boundary.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Punctures of curves

Consequences of the other conditions on a curve for its punctures: a generator is finite, a
puncture where the height tends to infinity is on the boundary, and so is a point in the closure
of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.CurvePunctures

/-- A generator is a finite set. -/
theorem finite_generator {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    (x : H.Generator) : x.1.Finite := by
  choose f hf hu using fun j => x.2.2.1 j
  refine (finite_range f).subset fun a ha => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
  exact ⟨j, (hu j a ⟨ha, hj⟩).symm⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- No point of a surface with boundary is isolated. -/
theorem neBot_punctured (q : X) : (𝓝[≠] q).NeBot := by
  let e := chartAt (EuclideanHalfSpace 2) q
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff.2 fun O hO hq => ?_)
  let z := EuclideanHalfSpace.toComplex (e q)
  let g : ℝ → EuclideanHalfSpace 2 := fun t => EuclideanHalfSpace.ofComplex (z + t)
  have hg : Continuous g := EuclideanHalfSpace.continuous_ofComplex.comp (by fun_prop)
  have h0 : g 0 = e q := by simp [g, z, EuclideanHalfSpace.ofComplex_toComplex]
  have hmem : g ⁻¹' (e.target ∩ e.symm ⁻¹' O) ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds ((e.symm.isOpen_inter_preimage hO).mem_nhds (by
      rw [h0]
      exact ⟨e.map_source (mem_chart_source _ q), show e.symm (e q) ∈ O by
        rwa [e.left_inv (mem_chart_source _ q)]⟩))
  obtain ⟨t, ⟨ht, ht'⟩, hne⟩ :=
    (inter_mem (mem_nhdsWithin_of_mem_nhds hmem) self_mem_nhdsWithin :
      g ⁻¹' (e.target ∩ e.symm ⁻¹' O) ∩ {0}ᶜ ∈ 𝓝[≠] (0 : ℝ)) |> Filter.nonempty_of_mem
  refine ⟨e.symm (g t), ht', fun h => hne ?_⟩
  have h1 := congrArg e (show e.symm (g t) = q from h)
  rw [e.right_inv ht] at h1
  have h2 := congrArg EuclideanHalfSpace.toComplex h1
  rw [EuclideanHalfSpace.toComplex_ofComplex (show 0 ≤ (z + (t : ℂ)).im by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact (e q).2)] at h2
  simpa [z] using h2

/-- A point where the absolute height of a map holomorphic inside tends to infinity is on the
boundary. -/
theorem mem_boundary_of_tendsto {v : X → ℂ}
    (hv : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, DifferentiableOn ℂ
      (v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex)
      {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target})
    {q : X} (h : Tendsto (fun r => |(v r).im|) (𝓝[≠] q) atTop) :
    q ∈ (𝓡∂ 2).boundary X := by
  by_contra hq
  let e := chartAt (EuclideanHalfSpace 2) q
  let z := EuclideanHalfSpace.toComplex (e q)
  have hz : 0 < z.im := by
    refine lt_of_le_of_ne (e q).2 fun h0 => hq ?_
    show (𝓡∂ 2).IsBoundaryPoint q
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    exact h0
  have hs : IsOpen {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (e.open_target.preimage EuclideanHalfSpace.continuous_ofComplex)
  have hze : EuclideanHalfSpace.ofComplex z = e q := EuclideanHalfSpace.ofComplex_toComplex _
  have hW := ((hv e (chart_mem_atlas _ q)).differentiableAt (hs.mem_nhds
    ⟨hz, by rw [hze]; exact e.map_source (mem_chart_source _ q)⟩)).continuousAt
  have hT : Continuous EuclideanHalfSpace.toComplex := by
    have : EuclideanHalfSpace.toComplex = fun p : EuclideanHalfSpace 2 =>
        ((p.val 1 : ℝ) : ℂ) + ((p.val 0 : ℝ) : ℂ) * Complex.I :=
      funext fun p => Complex.ext (by simp [EuclideanHalfSpace.toComplex])
        (by simp [EuclideanHalfSpace.toComplex])
    rw [this]
    fun_prop
  have hc : ContinuousAt v q := by
    have h1 : ContinuousAt (fun r => EuclideanHalfSpace.toComplex (e r)) q :=
      hT.continuousAt.comp (e.continuousAt (mem_chart_source _ q))
    refine (hW.comp_of_eq h1 rfl).congr ?_
    filter_upwards [e.open_source.mem_nhds (mem_chart_source _ q)] with r hr
    simp [EuclideanHalfSpace.ofComplex_toComplex, e.left_inv hr]
  have := neBot_punctured q
  exact not_tendsto_nhds_of_tendsto_atTop h _
    ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds)

/-- A point in every neighbourhood of which there is a point of the boundary is on it. -/
theorem mem_boundary_of_frequently [IsManifold (𝓡∂ 2) ∞ X] {q : X}
    (h : ∀ U ∈ 𝓝 q, ∃ r ∈ U, r ∈ (𝓡∂ 2).boundary X) : q ∈ (𝓡∂ 2).boundary X := by
  have hc : IsClosed ((𝓡∂ 2).boundary X) :=
    (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  rw [← hc.closure_eq, mem_closure_iff_nhds]
  exact h

end BorderedFloer.CurvePunctures
