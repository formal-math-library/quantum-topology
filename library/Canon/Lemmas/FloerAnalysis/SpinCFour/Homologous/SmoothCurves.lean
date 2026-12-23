/-
Small neighbourhoods in a manifold and functions without zeros off smooth curves.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.CurveComplement

/-!
# Smooth curves in a manifold

In a manifold of dimension at least four every point has small neighbourhoods whose parts off a
closed set that lies on smooth curves are connected and carry logarithms of functions without
zeros.  An embedded one-manifold in a four-manifold lies on smooth curves.

## Main definitions and results

* `FloerAnalysis.LiesOnSmoothCurves I K`: `K` lies on countably many smooth curves.
* `FloerAnalysis.LiesOnSmoothCurves.exists_nhds`: the neighbourhoods.
* `FloerAnalysis.IsEmbeddedOneManifold.liesOnSmoothCurves`: embedded one-manifolds.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Module

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K K' : Set M}

variable (I) in
/-- The set `K` lies on countably many smooth curves, defined on open sets of real numbers. -/
def LiesOnSmoothCurves (K : Set M) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ → M) (S : ι → Set ℝ),
    (∀ i, IsOpen (S i) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 (c i) (S i)) ∧ K ⊆ ⋃ i, c i '' S i

namespace LiesOnSmoothCurves

/-- The union of two sets on smooth curves. -/
theorem union (h : LiesOnSmoothCurves I K) (h' : LiesOnSmoothCurves I K') :
    LiesOnSmoothCurves I (K ∪ K') := by
  obtain ⟨ι, _, c, S, hc, hK⟩ := h
  obtain ⟨ι', _, c', S', hc', hK'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim S S', fun i => ?_, ?_⟩
  · rcases i with i | i
    exacts [hc i, hc' i]
  · rw [iUnion_sum]
    exact union_subset_union hK hK'

variable [IsManifold I 1 M]

/-- In a chart the set lies on curves. -/
theorem liesOnCurves (h : LiesOnSmoothCurves I K) (y : M) :
    LiesOnCurves (extChartAt I y '' (K ∩ (extChartAt I y).source)) := by
  obtain ⟨ι, _, c, S, hc, hK⟩ := h
  refine ⟨ι, inferInstance, fun i => extChartAt I y ∘ c i,
    fun i => S i ∩ c i ⁻¹' (extChartAt I y).source, fun i x hx => ?_, ?_⟩
  · have h1 : ContDiffAt ℝ 1 (extChartAt I y ∘ c i) x := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by simpa using hx.2)).comp x
        ((hc i).2.contMDiffAt ((hc i).1.mem_nhds hx.1)))
    obtain ⟨C, t, ht, hL⟩ := h1.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  · rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hK hx)
    exact mem_iUnion.2 ⟨i, t, ⟨ht, hxs⟩, rfl⟩

/-- **Small neighbourhoods.** Every point has small open neighbourhoods whose parts off the curves
are connected and carry logarithms of functions without zeros. -/
theorem exists_nhds [FiniteDimensional ℝ E] (h : LiesOnSmoothCurves I K) (hK : IsClosed K)
    (hE : 4 ≤ finrank ℝ E) {y : M} {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ K) ∧
      ∀ z : M → ℂ, ContinuousOn z (V \ K) → (∀ x ∈ V \ K, z x ≠ 0) →
        ∃ l : M → ℂ, ContinuousOn l (V \ K) ∧ ∀ x ∈ V \ K, Complex.exp (l x) = z x := by
  set φ := extChartAt I y
  have hyr : φ y ∈ range I := extChartAt_target_subset_range y (mem_extChartAt_target y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem
    (extChartAt_target_mem_nhdsWithin (I := I) y)
    (nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds (I := I) hU)))
  set W : Set E := Metric.ball (φ y) ε ∩ range I
  have hW : Convex ℝ W := (convex_ball _ _).inter I.convex_range
  have hWi : (interior W).Nonempty := by
    obtain ⟨w, hw, hwi⟩ := mem_closure_iff.1 (I.range_subset_closure_interior hyr) _
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨w, by rw [interior_inter, Metric.isOpen_ball.interior_eq]; exact ⟨hw, hwi⟩⟩
  set V : Set M := φ.source ∩ φ ⁻¹' Metric.ball (φ y) ε
  have hVW : ∀ x ∈ V \ K, φ x ∈ W \ φ '' (K ∩ φ.source) := fun x hx =>
    ⟨⟨hx.1.2, extChartAt_target_subset_range y (φ.map_source hx.1.1)⟩, by
      rintro ⟨x', hx', he⟩
      exact hx.2 (φ.injOn hx'.2 hx.1.1 he ▸ hx'.1)⟩
  have hWV : ∀ w ∈ W \ φ '' (K ∩ φ.source), φ.symm w ∈ V \ K := fun w hw => by
    have hwt := (hball hw.1).1
    refine ⟨⟨φ.map_target hwt, ?_⟩, fun h' => hw.2 ⟨φ.symm w, ⟨h', φ.map_target hwt⟩,
      φ.right_inv hwt⟩⟩
    rw [mem_preimage, φ.right_inv hwt]
    exact hw.1.1
  have hsymm : ContinuousOn φ.symm (W \ φ '' (K ∩ φ.source)) :=
    (continuousOn_extChartAt_symm y).mono fun w hw => (hball hw.1).1
  have hV : V \ K = φ.symm '' (W \ φ '' (K ∩ φ.source)) := Subset.antisymm
    (fun x hx => ⟨φ x, hVW x hx, φ.left_inv hx.1.1⟩) (image_subset_iff.2 hWV)
  have hc := h.liesOnCurves y
  refine ⟨V, fun x hx => ?_, (continuousOn_extChartAt y).isOpen_inter_preimage
    (isOpen_extChartAt_source y) Metric.isOpen_ball,
    ⟨mem_extChartAt_source y, Metric.mem_ball_self hε⟩, ?_, fun z hz hz0 => ?_⟩
  · have := (hball ⟨hx.2, extChartAt_target_subset_range y (φ.map_source hx.1)⟩).2
    rwa [mem_preimage, φ.left_inv hx.1] at this
  · rw [hV]
    exact (hc.isConnected_diff hE hW hWi).image _ hsymm
  · have ho : ∀ w ∈ W \ φ '' (K ∩ φ.source), (φ '' (K ∩ φ.source))ᶜ ∈ 𝓝[W] w := fun w hw => by
      have h1 := (continuousOn_extChartAt_symm y w (hball hw.1).1).preimage_mem_nhdsWithin
        (hK.isOpen_compl.mem_nhds (hWV w hw).2)
      refine Filter.mem_of_superset (nhdsWithin_mono w (fun v hv => (hball hv).1) h1) ?_
      rintro _ hv ⟨x, hx, rfl⟩
      exact hv (by rw [φ.left_inv hx.2]; exact hx.1)
    obtain ⟨l, hl, hle⟩ := hc.exists_log hE hW hWi ho (hz.comp hsymm hWV)
      fun w hw => hz0 _ (hWV w hw)
    refine ⟨l ∘ φ, hl.comp ((continuousOn_extChartAt y).mono fun x hx => hx.1.1) hVW,
      fun x hx => ?_⟩
    rw [Function.comp_apply, hle _ (hVW x hx), Function.comp_apply, φ.left_inv hx.1.1]

end LiesOnSmoothCurves

/-- An embedded one-manifold lies on smooth curves. -/
theorem IsEmbeddedOneManifold.liesOnSmoothCurves {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {C : Set X} (h : IsEmbeddedOneManifold C) :
    LiesOnSmoothCurves (𝓡∂ 4) C := by
  obtain ⟨m, n, a, c, ha, hc, -, -, -, rfl⟩ := h
  -- the arcs without their ends, the ends, which are constant curves, and the circles
  refine ⟨Fin m ⊕ Fin m × ({0, 1} : Set ℝ) ⊕ Fin n, inferInstance,
    Sum.elim a (Sum.elim (fun p _ => a p.1 p.2) fun i θ => c i (Circle.exp θ)),
    Sum.elim (fun _ => Ioo 0 1) fun _ => univ, fun i => ?_, ?_⟩
  · rcases i with i | i | i
    · exact ⟨isOpen_Ioo, ((ha i).1.of_le (by simp)).mono Ioo_subset_Icc_self⟩
    · exact ⟨isOpen_univ, contMDiffOn_const⟩
    · exact ⟨isOpen_univ, (((hc i).1.of_le (by simp)).comp contMDiff_circleExp).contMDiffOn⟩
  · rintro _ ⟨⟨i, s⟩ | ⟨i, z⟩, rfl⟩
    · by_cases hs : (s : ℝ) ∈ ({0, 1} : Set ℝ)
      · exact mem_iUnion.2 ⟨Sum.inr (Sum.inl (i, ⟨s, hs⟩)), 0, trivial, rfl⟩
      · rw [mem_insert_iff, mem_singleton_iff, not_or] at hs
        exact mem_iUnion.2 ⟨Sum.inl i, s, ⟨s.2.1.lt_of_ne' hs.1, s.2.2.lt_of_ne hs.2⟩, rfl⟩
    · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr i), Complex.arg z, trivial,
        congrArg (c i) (Circle.exp_arg z)⟩

end FloerAnalysis
