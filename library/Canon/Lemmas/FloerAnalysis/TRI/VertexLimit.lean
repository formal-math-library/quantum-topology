/-
Limits at a vertex from uniform limits at an end of the strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HalfStripEnd
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCompactness

/-!
# The value at a vertex

Near a vertex the disc is deep in the end of the strip turned to that vertex, so a map that
converges uniformly at that end tends to the same point at the vertex.

## Main results

* `FloerAnalysis.CornerBreaking.Input.enlarge`: more possible ends.
* `FloerAnalysis.endSlice_apply`: slices in the coordinates of the strip.
* `FloerAnalysis.tendsto_stripTime_endVertex`: the time tends to infinity at the vertex.
* `FloerAnalysis.tendsto_vertex_of_end`, `FloerAnalysis.eq_of_end`: the value at the vertex.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The input of breaking holds with a larger set of possible ends, finitely many, at the cost of
a smaller radius. -/
theorem CornerBreaking.Input.enlarge {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop}
    {G G' : Set P} {ε ε' κ : ℝ} {γ : ℕ → ℝ → P} {b : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    (hI : CornerBreaking.Input Line G ε κ γ b E) (hG : G ⊆ G') (hε' : 0 < ε') (hε : ε' ≤ ε)
    (hsep : ∀ g ∈ G', ∀ g' ∈ G', dist g g' ≤ ε' → g = g') :
    CornerBreaking.Input Line G' ε' κ γ b E where
  pos_radius := hε'
  pos_quantum := hI.pos_quantum
  continuousOn := hI.continuousOn
  nonneg := hI.nonneg
  antitone := hI.antitone
  exists_translatesTo := hI.exists_translatesTo
  exists_tendsto_atBot v hv := (hI.exists_tendsto_atBot v hv).imp fun _ h => ⟨hG h.1, h.2⟩
  exists_tendsto_atTop v hv := (hI.exists_tendsto_atTop v hv).imp fun _ h => ⟨hG h.1, h.2⟩
  eq_of_forall_dist_le v hv g hg h := by
    obtain ⟨g₀, hg₀, hlim⟩ := hI.exists_tendsto_atTop v hv
    obtain rfl := hsep g₀ (hG hg₀) g hg
      (le_of_tendsto' (hlim.dist tendsto_const_nhds) h)
    exact hI.eq_of_forall_dist_le v hv g₀ hg₀ fun t => (h t).trans hε
  separated := hsep
  exists_drop := hI.exists_drop

variable {X : Type*} [MetricSpace X]

/-- A slice is the form of the map in the coordinates of the turned strip. -/
theorem endSlice_apply (r : Circle) (σ : ℝ) (f : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ)
    (s : Icc (0 : ℝ) 1) :
    endSlice r σ f t s = cornerForm (r : ℂ) (diskExtension f) ((s : ℝ), σ * t) := by
  simp only [cornerForm, discChart]
  rw [diskExtension, dif_pos]
  rfl

/-- At a vertex the time in the strip turned to it tends to infinity. -/
theorem tendsto_stripTime_endVertex (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun z : Metric.closedBall (0 : ℂ) 1 => σ * (stripInv ((r : ℂ)⁻¹ * z)).im)
      (𝓝[≠] endVertex r σ hσ) atTop := by
  have hr : (r : ℂ) ≠ 0 := Circle.coe_ne_zero r
  have hval : Tendsto Subtype.val (𝓝[≠] endVertex r σ hσ)
      (𝓝[Metric.closedBall 0 1 \ {(endVertex r σ hσ : ℂ)}] (endVertex r σ hσ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => ⟨z.2, fun h => hz (Subtype.ext h)⟩⟩
  rcases hσ with rfl | rfl
  · have h := tendsto_stripInv_inv_mul_atTop hr
    rw [Circle.norm_coe] at h
    have hv : (endVertex r 1 (Or.inl rfl) : ℂ) = r * I := by simp [endVertex]
    rw [hv] at hval
    simpa [Function.comp_def] using h.comp hval
  · have h := tendsto_stripInv_inv_mul_atBot hr
    have hv : (endVertex r (-1) (Or.inr rfl) : ℂ) = r * -I := by simp [endVertex]
    rw [hv] at hval
    have hle : 𝓝[Metric.closedBall 0 1 \ {(r : ℂ) * -I}] ((r : ℂ) * -I) ≤ 𝓝[≠] ((r : ℂ) * -I) :=
      nhdsWithin_mono _ fun z hz => hz.2
    simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp ((h.mono_left hle).comp hval)

variable {W : Type*} [MetricSpace W] {e : X → W}

/-- A map of the disc that converges uniformly at an end tends to that point at the vertex. -/
theorem tendsto_vertex_of_end (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {g : Metric.closedBall (0 : ℂ) 1 → X} {f : ℂ → X} (hf : ∀ z : Metric.closedBall (0 : ℂ) 1, f (z : ℂ) = g z) {q : X}
    (hdown : ∀ ε > 0, ∃ δ > 0, ∀ x y, dist (e x) (e y) < δ → dist x y < ε)
    (hend : ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (cornerForm (r : ℂ) f z)) (e q) < ε) :
    Tendsto g (𝓝[≠] endVertex r σ hσ) (𝓝 q) := by
  have hr : (r : ℂ) ≠ 0 := Circle.coe_ne_zero r
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := hdown ε hε
  obtain ⟨R, hR⟩ := hend δ hδ
  -- the other end of the turned strip is far from the vertex
  have hfar : ∀ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝[≠] endVertex r σ hσ,
      (r : ℂ)⁻¹ * z ≠ -I ∧ (r : ℂ)⁻¹ * z ≠ I := by
    have h1 : ∀ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝[≠] endVertex r σ hσ,
        (r : ℂ)⁻¹ * z ≠ σ * I := eventually_mem_nhdsWithin.mono fun z hz h => hz (Subtype.ext (by
      show (z : ℂ) = r * (σ * I)
      rw [← h, mul_inv_cancel_left₀ hr]))
    have h2 : ∀ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝[≠] endVertex r σ hσ,
        (r : ℂ)⁻¹ * z ≠ -(σ * I) := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) ?_)
      show (r : ℂ)⁻¹ * (r * (σ * I)) ≠ -(σ * I)
      rw [inv_mul_cancel_left₀ hr]
      rcases hσ with rfl | rfl <;> intro h <;> have := congrArg Complex.im h <;> norm_num at this
    filter_upwards [h1, h2] with z hz1 hz2
    rcases hσ with rfl | rfl <;> simp at hz1 hz2
    · exact ⟨hz2, hz1⟩
    · exact ⟨hz1, hz2⟩
  filter_upwards [(tendsto_stripTime_endVertex r hσ).eventually_ge_atTop R, hfar] with z hz hne
  refine hδ' _ _ ?_
  have hn : ‖(r : ℂ)⁻¹ * z‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  have h := hR ((stripInv ((r : ℂ)⁻¹ * z)).re, (stripInv ((r : ℂ)⁻¹ * z)).im)
    ⟨re_stripInv_mem hn hne.1 hne.2, hz⟩
  rwa [cornerForm, re_add_im, discChart, stripMap_stripInv_of_ne hn hne.1 hne.2,
    mul_inv_cancel_left₀ hr, hf] at h

/-- A continuous map of the disc has at the vertex the value of its uniform limit at the end. -/
theorem eq_of_end (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (U : C(Metric.closedBall (0 : ℂ) 1, X)) {q : X} (he : Continuous e)
    (hinj : Function.Injective e)
    (hend : ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (cornerForm (r : ℂ) (diskExtension U) z)) (e q) < ε) :
    U (endVertex r σ hσ) = q := by
  have h1 : Tendsto (fun t => e (endSlice r σ U t ⟨0, by simp⟩)) atTop
      (𝓝 (e (U (endVertex r σ hσ)))) :=
    (he.tendsto _).comp (((continuous_eval_const (⟨0, by simp⟩ : Icc (0 : ℝ) 1)).tendsto _).comp
      (tendsto_endSlice r hσ U))
  have h2 : Tendsto (fun t => e (endSlice r σ U t ⟨0, by simp⟩)) atTop (𝓝 (e q)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR⟩ := hend ε hε
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [endSlice_apply]
    refine hR _ ⟨by simp, ?_⟩
    show R ≤ σ * (σ * t)
    rcases hσ with rfl | rfl <;> linarith
  exact hinj (tendsto_nhds_unique h1 h2)

end FloerAnalysis
