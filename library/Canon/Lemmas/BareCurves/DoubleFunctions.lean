/-
Lemmas only: holomorphic functions on the double of a surface.
-/
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.FurtherProofs.OoguriVafa.HolomorphicFunction

/-!
# Functions on the double

By the reflection principle a holomorphic function on a surface with boundary that is real along the
boundary extends to the double.

## Main definition

* `BareCurves.Double.extend`: the extension.

## Main result

* `BareCurves.Double.mdifferentiableOn_extend_of_continuousOn`: it is holomorphic.
-/

open EuclideanHalfSpace Manifold Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

open Classical in
/-- The function `f` on the first copy, and its conjugate on the second. -/
def extend (f : S → ℂ) (p : Double S) : ℂ :=
  if p ∈ range upper then f (fold p) else conj (f (fold p))

theorem extend_upper (f : S → ℂ) (s : S) : extend f (upper s) = f s :=
  if_pos (mem_range_self s)

theorem extend_lower {f : S → ℂ} {s : S} (hf : s ∈ (𝓡∂ 2).boundary S → (f s).im = 0) :
    extend f (lower s) = conj (f s) := by
  by_cases h : lower s ∈ range upper
  · obtain ⟨t, ht⟩ := h
    obtain ⟨rfl, hb⟩ := upper_eq_lower_iff.1 ht
    rw [← ht, extend_upper, Complex.conj_eq_iff_im.2 (hf hb)]
  · exact if_neg h

theorem extend_swap {f : S → ℂ} {p : Double S}
    (hf : fold p ∈ (𝓡∂ 2).boundary S → (f (fold p)).im = 0) :
    extend f (swap p) = conj (extend f p) := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
  · rw [swap_upper, extend_lower (s := s) hf, extend_upper]
  · rw [swap_lower, extend_lower (s := s) hf, extend_upper, Complex.conj_conj]

/-- **The extension is holomorphic**, also if the function is only continuous on the boundary. -/
theorem mdifferentiableOn_extend_of_continuousOn [BorderedRiemannSurface S] {f : S → ℂ} {O : Set S}
    (hO : IsOpen O) (hc : ContinuousOn f O) (hf : ∀ e ∈ atlas (EuclideanHalfSpace 2) S,
      DifferentiableOn ℂ (f ∘ e.symm ∘ ofComplex)
        {z | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' O})
    (hr : ∀ s ∈ O, s ∈ (𝓡∂ 2).boundary S → (f s).im = 0) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend f) (fold ⁻¹' O) := by
  intro p hp
  set e := chartAt (EuclideanHalfSpace 2) (fold p) with he
  have hea : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
  have hpe : fold p ∈ e.source := mem_chart_source _ _
  -- the function in the chart
  set U : Set ℂ := up ⁻¹' (e.target ∩ e.symm ⁻¹' O)
  have hU : IsOpen U := (e.symm.isOpen_inter_preimage hO).preimage continuous_up
  have h1 : ∀ z ∈ U, 0 ≤ z.im → ofComplex z ∈ e.target ∧ e.symm (ofComplex z) ∈ O :=
    fun z hz h => by
      rw [← up_of_nonneg h]
      exact hz
  have h2 : DifferentiableOn ℂ (Port.schwarzExtension (f ∘ e.symm ∘ ofComplex)) U := by
    refine Port.differentiableOn_schwarzExtension hU (fun z hz => ?_) ?_
      ((hf e hea).mono fun z hz => ⟨hz.2, h1 z hz.1 (le_of_lt hz.2)⟩) fun z hz h => ?_
    · rwa [mem_preimage, up_conj]
    · exact hc.comp (e.continuousOn_symm.comp continuous_ofComplex.continuousOn
        fun z hz => (h1 z hz.1 hz.2).1) fun z hz => (h1 z hz.1 hz.2).2
    · have h3 := h1 z hz h.ge
      refine hr _ h3.2 ((im_toComplex_eq_zero hea (e.map_target h3.1)).1 ?_)
      rw [e.right_inv h3.1, ← up_of_nonneg h.ge, toComplex_up_of_nonneg h.ge, h]
  have h3 : coord e p ∈ U := by
    rw [mem_preimage, up_coord]
    exact ⟨e.map_source hpe, by rwa [mem_preimage, e.left_inv hpe]⟩
  refine (MDifferentiableAt.congr_of_eventuallyEq (f := fun q => Port.schwarzExtension
    (f ∘ e.symm ∘ ofComplex) (chartAt ℂ p q)) ?_ ?_).mdifferentiableWithinAt
  · exact ((h2.differentiableAt (hU.mem_nhds h3)).mdifferentiableAt).comp p
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (mem_chart_source ℂ p))
  · filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p),
      (hO.preimage continuous_fold).mem_nhds hp] with q hq hqO
    change _ = Port.schwarzExtension (f ∘ e.symm ∘ ofComplex) (coord e q)
    obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hq
    · rw [coord_upper, Port.schwarzExtension_of_nonneg (e s).2, extend_upper,
        Function.comp_apply, Function.comp_apply, ofComplex_toComplex, e.left_inv hs]
    · have h4 : (f ∘ e.symm ∘ ofComplex) (toComplex (e s)) = f s := by
        rw [Function.comp_apply, Function.comp_apply, ofComplex_toComplex, e.left_inv hs]
      rw [coord_lower hea hs, extend_lower (s := s) (hr s hqO), Port.schwarzExtension_of_nonpos,
        Complex.conj_conj, h4]
      · intro h5
        rw [Complex.conj_im, neg_eq_zero] at h5
        rw [Complex.conj_eq_iff_im.2 h5, h4]
        exact hr s hqO ((im_toComplex_eq_zero hea hs).1 h5)
      · rw [Complex.conj_im]
        exact neg_nonpos.2 (e s).2

/-- **The extension is holomorphic.** -/
theorem mdifferentiableOn_extend [BorderedRiemannSurface S] {f : S → ℂ} {O : Set S} (hO : IsOpen O)
    (hf : ∀ s ∈ O, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f s)
    (hf' : ∀ s ∈ O, mvfderiv (𝓡∂ 2) f s (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) f s (EuclideanSpace.single 1 (1 : ℝ)))
    (hr : ∀ s ∈ O, s ∈ (𝓡∂ 2).boundary S → (f s).im = 0) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend f) (fold ⁻¹' O) :=
  mdifferentiableOn_extend_of_continuousOn hO
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt) (fun _ he _ hz =>
      (FurtherProofs.OoguriVafa.differentiableAt_comp_symm he hz.1 hz.2.1 (hf _ hz.2.2)
        (hf' _ hz.2.2)).differentiableWithinAt) hr

end BareCurves.Double
