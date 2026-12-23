import Canon.Lemmas.FloerAnalysis.GLUB.ChartCentre
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.GLUB.SectionEnds
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The section of a strip in a chart family and the derivative of its translates

A map `f` of the strip inside a chart family is the section `q ↦ Ψ (q, f q)`, and its translates
give the velocity `q ↦ d/dτ Ψ (q, f (s, t + τ))` at `τ = 0`.  For a map with exponential ends
both are smooth up to the edges and decay with their first derivatives; both are real on the
edges; when `f` solves the equation, the first solves it in the chart and the second solves the
linearised equation.

## Main results

* `FloerAnalysis.GLUB.hasDecayingJet_chart_section`,
  `FloerAnalysis.GLUB.hasDecayingJet_chartVelocity`: the decay.
* `FloerAnalysis.GLUB.chartVelocity_mem_realVectors`: the edges.
* `FloerAnalysis.GLUB.chart_equation_of_flat_equation`,
  `FloerAnalysis.GLUB.quasilinearDeriv_chartVelocity`: the equations.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The velocity in the chart is the derivative, at zero, of the coordinates of the translates. -/
theorem chartVelocity_eq_deriv_translate (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (f : ℝ × ℝ → X)
    (q : ℝ × ℝ) : chartVelocity Ψ f q = deriv (fun τ => Ψ (q, f (q.1, q.2 + τ))) 0 := by
  rw [chartVelocity]
  exact ((deriv_comp_const_add (fun τ => Ψ (q, f (q.1, τ))) q.2 0).trans (by rw [add_zero])).symm

variable {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {f : ℝ × ℝ → X}

/-- Beyond `R` the inverse of a chart family does not depend on the time. -/
theorem inverse_static_pos (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : (ℝ × ℝ) × X} {t : ℝ}
    (hq : q ∈ W) (h : R < q.1.2) (ht : R < t) :
    ((q.1.1, t), q.2) ∈ W ∧ Ψ ((q.1.1, t), q.2) = Ψ q := by
  obtain ⟨hV, hΦ⟩ := hD.right_inv q hq
  obtain ⟨hV', hΦ'⟩ := hD.static_pos (q.1, Ψ q) t hV h ht
  obtain ⟨hW', hΨ⟩ := hD.left_inv _ hV'
  rw [← hΦ', hΦ] at hW' hΨ
  exact ⟨hW', hΨ⟩

/-- Before `-R` the inverse of a chart family does not depend on the time. -/
theorem inverse_static_neg (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : (ℝ × ℝ) × X} {t : ℝ}
    (hq : q ∈ W) (h : q.1.2 < -R) (ht : t < -R) :
    ((q.1.1, t), q.2) ∈ W ∧ Ψ ((q.1.1, t), q.2) = Ψ q := by
  obtain ⟨hV, hΦ⟩ := hD.right_inv q hq
  obtain ⟨hV', hΦ'⟩ := hD.static_neg (q.1, Ψ q) t hV h ht
  obtain ⟨hW', hΨ⟩ := hD.left_inv _ hV'
  rw [← hΦ', hΦ] at hW' hΨ
  exact ⟨hW', hΨ⟩

/-- Beyond `R` the limit `y` has coordinates zero. -/
theorem inverse_end_pos (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) : ((s, t), y) ∈ W ∧ Ψ ((s, t), y) = 0 := by
  have hV : ((s, t), (0 : Fin d → ℂ)) ∈ V :=
    hD.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hD.radius_pos⟩
  have h := hD.left_inv _ hV
  rwa [hD.zero_pos _ hV ht] at h

/-- Before `-R` the limit `x` has coordinates zero. -/
theorem inverse_end_neg (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t < -R) : ((s, t), x) ∈ W ∧ Ψ ((s, t), x) = 0 := by
  have hV : ((s, t), (0 : Fin d → ℂ)) ∈ V :=
    hD.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hD.radius_pos⟩
  have h := hD.left_inv _ hV
  rwa [hD.zero_neg _ hV ht] at h

/-- Bounds on a half strip of a map that agrees further out with a differentiable map of the
strip hold on the half strips further out. -/
theorem halfStrip_bounds_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ ζ : ℝ × ℝ → F} {R₁ R' C δ : ℝ}
    (hξ : DifferentiableOn ℝ ξ (Icc (0 : ℝ) 1 ×ˢ univ)) (hR : R₁ ≤ R')
    (he : ∀ q ∈ halfStrip R', ξ q = ζ q)
    (hb : ∀ q ∈ halfStrip R₁, ‖ζ q‖ ≤ C * Real.exp (-δ * q.2) ∧
      ‖fderivWithin ℝ ζ (halfStrip R₁) q‖ ≤ C * Real.exp (-δ * q.2)) :
    ∀ q ∈ halfStrip (R' + 1), ‖ζ q‖ ≤ C * Real.exp (-δ * q.2) ∧
      ‖fderivWithin ℝ ζ (halfStrip (R' + 1)) q‖ ≤ C * Real.exp (-δ * q.2) := by
  intro q hq
  have ht : R' + 1 ≤ q.2 := hq.2
  have hq₁ : q ∈ halfStrip R₁ := ⟨hq.1, show R₁ ≤ q.2 by linarith⟩
  have hsub : halfStrip (R' + 1) ⊆ halfStrip R₁ := fun a ha =>
    ⟨ha.1, show R₁ ≤ a.2 by linarith [show R' + 1 ≤ a.2 from ha.2]⟩
  have hd : DifferentiableWithinAt ℝ ζ (halfStrip R') q :=
    ((hξ q ⟨hq.1, mem_univ _⟩).mono fun a ha => ⟨ha.1, mem_univ _⟩).congr
      (fun a ha => (he a ha).symm) (he q ⟨hq.1, show R' ≤ q.2 by linarith⟩).symm
  have hn : halfStrip R' ∈ 𝓝[halfStrip R₁] q := mem_nhdsWithin.2
    ⟨{a | R' < a.2}, isOpen_lt continuous_const continuous_snd, show R' < q.2 by linarith,
      fun a ha => ⟨ha.2.1, le_of_lt (show R' < a.2 from ha.1)⟩⟩
  rw [fderivWithin_subset hsub (uniqueDiffOn_halfStrip _ q hq) (hd.mono_of_mem_nhdsWithin hn)]
  exact hb q hq₁

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The inverse of a chart family at a fixed time is smooth. -/
theorem contMDiffOn_inverse_frozen (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (t : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => Ψ ((a.1, t), a.2)) {a | ((a.1, t), a.2) ∈ W} :=
  hD.contMDiffOn_inverse.comp
    ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd).contMDiffOn
    fun _ h => h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The translates of a smooth map of the strip near the chart family: the velocity is smooth up
to the edges, and it is the derivative of the coordinates of the translates, which stay in the
domain. -/
theorem contDiffOn_chartVelocity (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ W) :
    ContDiffOn ℝ ∞ (chartVelocity Ψ f) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        HasDerivAt (fun τ => Ψ (q, f (q.1, q.2 + τ))) (chartVelocity Ψ f q) 0 ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), (q, f (q.1, q.2 + τ)) ∈ W := by
  set S := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set S₃ : Set (ℝ × ℝ × ℝ) := univ ×ˢ S
  set m : ℝ × ℝ × ℝ → (ℝ × ℝ) × X := fun c => (c.2, f (c.2.1, c.2.2 + c.1))
  have hm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ m S₃ :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk (hf.comp
      ((by fun_prop : ContDiff ℝ ∞ fun c : ℝ × ℝ × ℝ => (c.2.1, c.2.2 + c.1)).contMDiff.contMDiffOn)
      fun c hc => ⟨hc.2.1, mem_univ _⟩)
  obtain ⟨O, hO, hOW⟩ := continuousOn_iff'.1 hm.continuousOn W hD.isOpen_target
  set D := S₃ ∩ O
  have hDu : UniqueDiffOn ℝ D := (uniqueDiffOn_univ.prod uniqueDiffOn_closedStrip).inter hO
  have hDW : ∀ c ∈ D, m c ∈ W := fun c hc =>
    (show c ∈ m ⁻¹' W ∩ S₃ by rw [hOW]; exact ⟨hc.2, hc.1⟩).1
  set Ξ : ℝ × ℝ × ℝ → Fin d → ℂ := fun c => Ψ (m c)
  have hΞ : ContDiffOn ℝ ∞ Ξ D :=
    contMDiffOn_iff_contDiffOn.1 (hD.contMDiffOn_inverse.comp (hm.mono inter_subset_left) hDW)
  have h0 : ∀ q ∈ S, ((0 : ℝ), q) ∈ D := fun q hq => by
    refine ⟨⟨mem_univ _, hq⟩, ?_⟩
    have h : ((0 : ℝ), q) ∈ m ⁻¹' W ∩ S₃ := ⟨by simpa [m] using hnear q hq, mem_univ _, hq⟩
    rw [hOW] at h
    exact h.1
  have hslice : ∀ q ∈ S, HasDerivAt (fun τ => Ψ (q, f (q.1, q.2 + τ)))
      (fderivWithin ℝ Ξ D (0, q) (1, 0)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), (q, f (q.1, q.2 + τ)) ∈ W := by
    intro q hq
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), (τ, q) ∈ D := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually
        (hO.mem_nhds (h0 q hq).2)] with τ hτ using ⟨⟨mem_univ _, hq⟩, hτ⟩
    have h := (hΞ.differentiableOn (by simp) _ (h0 q hq)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt (f := fun τ : ℝ => (τ, q)) (0 : ℝ)
      (s := (fun τ : ℝ => (τ, q)) ⁻¹' D)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)).hasDerivWithinAt
      fun τ hτ => hτ
    exact ⟨h.hasDerivAt hev, hev.mono fun τ hτ => hDW _ hτ⟩
  have heq : ∀ q ∈ S, chartVelocity Ψ f q = fderivWithin ℝ Ξ D (0, q) (1, 0) :=
    fun q hq => (chartVelocity_eq_deriv_translate Ψ f q).trans (hslice q hq).1.deriv
  refine ⟨?_, fun q hq => ⟨(heq q hq).symm ▸ (hslice q hq).1, (hslice q hq).2⟩⟩
  exact (((hΞ.fderivWithin hDu le_rfl).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun q hq => h0 q hq).clm_apply contDiffOn_const).congr heq

/-- The section of a map with exponential ends decays with its first derivatives. -/
theorem hasDecayingJet_chart_section (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ W)
    (hbot : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun q => f (q.1, -q.2)) x)
    (htop : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) f y) :
    HasDecayingJet fun q => Ψ (q, f q) := by
  set ξ := fun q => Ψ (q, f q)
  have hξ : ContDiffOn ℝ 1 ξ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (contMDiffOn_iff_contDiffOn.1 (hD.contMDiffOn_inverse.comp
      (contMDiffOn_id.prodMk hf) hnear)).of_le (by exact_mod_cast le_top)
  obtain ⟨R₁, C₁, δ₁, hδ₁, h₁⟩ := exists_end_decay htop (hD.isOpen_target.preimage (by fun_prop))
    (contMDiffOn_inverse_frozen hD (R + 1))
    (fun s hs => (inverse_end_pos hD hs (by linarith)).1)
    fun s hs => (inverse_end_pos hD hs (by linarith)).2
  obtain ⟨R₂, C₂, δ₂, hδ₂, h₂⟩ := exists_end_decay hbot (hD.isOpen_target.preimage (by fun_prop))
    (contMDiffOn_inverse_frozen hD (-(R + 1)))
    (fun s hs => (inverse_end_neg hD hs (by linarith)).1)
    fun s hs => (inverse_end_neg hD hs (by linarith)).2
  set ζ₁ := fun q : ℝ × ℝ => Ψ ((q.1, R + 1), f q)
  set ζ₂ := fun q : ℝ × ℝ => Ψ ((q.1, -(R + 1)), f (q.1, -q.2))
  have he₁ : ∀ q ∈ halfStrip (max R₁ (R + 1)), ξ q = ζ₁ q := fun q hq =>
    (inverse_static_pos hD (hnear q ⟨hq.1, mem_univ _⟩)
      (show R < q.2 by linarith [show max R₁ (R + 1) ≤ q.2 from hq.2, le_max_right R₁ (R + 1)])
      (by linarith)).2.symm
  have he₂ : ∀ q ∈ halfStrip (max R₂ (R + 1)), ξ (q.1, -q.2) = ζ₂ q := fun q hq =>
    (inverse_static_neg hD (hnear (q.1, -q.2) ⟨hq.1, mem_univ _⟩)
      (show -q.2 < -R by linarith [show max R₂ (R + 1) ≤ q.2 from hq.2, le_max_right R₂ (R + 1)])
      (by linarith)).2.symm
  have hsub : ∀ {a : ℝ}, halfStrip (a + 1) ⊆ halfStrip a := fun {a} q hq =>
    ⟨hq.1, show a ≤ q.2 by linarith [show a + 1 ≤ q.2 from hq.2]⟩
  exact hasDecayingJet_of_ends hξ hδ₁ hδ₂ (fun q hq => he₁ q (hsub hq))
    (fun q hq => he₂ q (hsub hq))
    (halfStrip_bounds_of_eqOn (hξ.differentiableOn one_ne_zero) (le_max_left _ _) he₁
      fun q hq => (h₁ q hq).2)
    (halfStrip_bounds_of_eqOn (ξ := fun q => ξ (q.1, -q.2))
      ((hξ.differentiableOn one_ne_zero).comp reflectTime.differentiable.differentiableOn
        fun q hq => ⟨hq.1, mem_univ _⟩) (le_max_left _ _) he₂ fun q hq => (h₂ q hq).2)

/-- The velocity of the translates of a map with exponential ends decays with its first
derivatives. -/
theorem hasDecayingJet_chartVelocity (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ W)
    (hbot : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun q => f (q.1, -q.2)) x)
    (htop : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) f y) :
    HasDecayingJet (chartVelocity Ψ f) := by
  obtain ⟨hk, hslice⟩ := contDiffOn_chartVelocity hD hf hnear
  obtain ⟨R₁, C₁, δ₁, hδ₁, h₁⟩ := exists_end_decay_translation htop
    (hD.isOpen_target.preimage (by fun_prop)) (contMDiffOn_inverse_frozen hD (R + 1))
    (fun s hs => (inverse_end_pos hD hs (by linarith)).1)
    fun s hs => (inverse_end_pos hD hs (by linarith)).2
  obtain ⟨R₂, C₂, δ₂, hδ₂, h₂⟩ := exists_end_decay_translation hbot
    (hD.isOpen_target.preimage (by fun_prop)) (contMDiffOn_inverse_frozen hD (-(R + 1)))
    (fun s hs => (inverse_end_neg hD hs (by linarith)).1)
    fun s hs => (inverse_end_neg hD hs (by linarith)).2
  set ζ₁ := fun q : ℝ × ℝ => deriv (fun τ => Ψ ((q.1, R + 1), f (q.1, q.2 + τ))) 0
  set ζ₂ := fun q : ℝ × ℝ =>
    deriv (fun τ => Ψ ((q.1, -(R + 1)), f (q.1, -(q.2 + τ)))) 0
  have he₁ : ∀ q ∈ halfStrip (max R₁ (R + 1)), chartVelocity Ψ f q = ζ₁ q := fun q hq => by
    rw [chartVelocity_eq_deriv_translate]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(hslice q ⟨hq.1, mem_univ _⟩).2] with τ hτ
    exact (inverse_static_pos hD hτ (show R < q.2 by
      linarith [show max R₁ (R + 1) ≤ q.2 from hq.2, le_max_right R₁ (R + 1)]) (by linarith)).2.symm
  have he₂ : ∀ q ∈ halfStrip (max R₂ (R + 1)),
      chartVelocity Ψ f (q.1, -q.2) = -ζ₂ q := fun q hq => by
    have heq : (fun τ => Ψ ((q.1, -q.2), f (q.1, -q.2 + τ))) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => (fun σ => Ψ ((q.1, -(R + 1)), f (q.1, -(q.2 + σ)))) (-τ) := by
      filter_upwards [(hslice (q.1, -q.2) ⟨hq.1, mem_univ _⟩).2] with τ hτ
      rw [show -(q.2 + -τ) = -q.2 + τ by ring]
      exact (inverse_static_neg hD hτ (show -q.2 < -R by
        linarith [show max R₂ (R + 1) ≤ q.2 from hq.2, le_max_right R₂ (R + 1)])
        (by linarith)).2.symm
    simp only [chartVelocity_eq_deriv_translate, ζ₂]
    rw [heq.deriv_eq]
    exact (deriv_comp_neg (fun σ => Ψ ((q.1, -(R + 1)), f (q.1, -(q.2 + σ)))) 0).trans
      (by rw [neg_zero])
  have hsub : ∀ {a : ℝ}, halfStrip (a + 1) ⊆ halfStrip a := fun {a} q hq =>
    ⟨hq.1, show a ≤ q.2 by linarith [show a + 1 ≤ q.2 from hq.2]⟩
  have hk₁ := hk.of_le (m := 1) (by exact_mod_cast le_top)
  exact hasDecayingJet_of_ends hk₁ hδ₁ hδ₂ (fun q hq => he₁ q (hsub hq))
    (fun q hq => he₂ q (hsub hq))
    (halfStrip_bounds_of_eqOn (hk₁.differentiableOn one_ne_zero) (le_max_left _ _) he₁ h₁)
    (halfStrip_bounds_of_eqOn (ξ := fun q => chartVelocity Ψ f (q.1, -q.2))
      (ζ := fun q => -ζ₂ q)
      ((hk₁.differentiableOn one_ne_zero).comp reflectTime.differentiable.differentiableOn
        fun q hq => ⟨hq.1, mem_univ _⟩) (le_max_left _ _) he₂ fun q hq => by
      rw [norm_neg, fderivWithin_fun_neg (uniqueDiffOn_halfStrip _ q hq), norm_neg]
      exact h₂ q hq)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the edges, where the map lies in the tori, the velocity is real. -/
theorem chartVelocity_mem_realVectors (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ W)
    (hsmall : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Ψ (q, f q)‖ < ρ)
    (hf₀ : ∀ t, f (0, t) ∈ Tβ) (hf₁ : ∀ t, f (1, t) ∈ Tα) (t : ℝ) :
    chartVelocity Ψ f (0, t) ∈ HeegaardFloer.realVectors d ∧
      chartVelocity Ψ f (1, t) ∈ HeegaardFloer.realVectors d := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ T : Set X, (∀ t', f (s, t') ∈ T) →
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ ((s, t), v) ∈ T ↔ v ∈ HeegaardFloer.realVectors d) →
      chartVelocity Ψ f (s, t) ∈ HeegaardFloer.realVectors d := by
    intro s hs T hT hedge k
    obtain ⟨hd, hW⟩ := (contDiffOn_chartVelocity hD hf hnear).2 (s, t) ⟨hs, mem_univ _⟩
    have hlt : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖Ψ ((s, t), f (s, t + τ))‖ < ρ :=
      hd.continuousAt.norm.eventually_lt_const
        (by simpa using hsmall (s, t) ⟨hs, mem_univ _⟩)
    set L : (Fin d → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj k)
    have hzero : (fun τ => L (Ψ ((s, t), f (s, t + τ)))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hW, hlt] with τ hτ hτρ
      exact (hedge _ (mem_ball_zero_iff.2 hτρ)).1
        (by rw [(hD.right_inv _ hτ).2]; exact hT _) k
    exact (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  exact ⟨key 0 (by norm_num) Tβ hf₀ (hD.edge_zero t), key 1 (by norm_num) Tα hf₁ (hD.edge_one t)⟩

variable {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where a smooth map solves the equation its section solves the equation in the chart. -/
theorem chart_equation_of_flat_equation (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {z : ℝ × ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f z) (hz : (z, f z) ∈ W)
    (heq : flatDeriv f z (1, 0) + flatPath J z.1 (f z) (flatDeriv f z (0, 1)) = 0) :
    fderiv ℝ (fun q => Ψ (q, f q)) z (1, 0) +
        chartA Φ J (z, Ψ (z, f z)) (fderiv ℝ (fun q => Ψ (q, f q)) z (0, 1)) +
        chartB Φ J (z, Ψ (z, f z)) = 0 := by
  have hpair := contMDiffAt_id.prodMk hf
  have hd : DifferentiableAt ℝ (fun q => Ψ (q, f q)) z :=
    (contMDiffAt_iff_contDiffAt.1 ((hD.contMDiffOn_inverse.contMDiffAt
      (hD.isOpen_target.mem_nhds hz)).comp (g := Ψ) z hpair)).differentiableAt (by simp)
  have hev : f =ᶠ[𝓝 z] fun q => Φ (q, Ψ (q, f q)) :=
    mem_of_superset (hpair.continuousAt.preimage_mem_nhds (hD.isOpen_target.mem_nhds hz))
      fun q hq => (hD.right_inv _ hq).2.symm
  have hV := (hD.right_inv _ hz).1
  refine (equation_iff_chart_equation (J := J)
    ((hD.contMDiffOn.contMDiffAt (hD.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp))
    hd (hD.isInvertible _ hV)).1 ?_
  simp only [flatDeriv] at heq ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds] at heq
  exact heq

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where a map solves the equation, the velocity of its translates solves the linearised
equation at its section. -/
theorem quasilinearDeriv_chartVelocity (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ W)
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 →
      flatDeriv f q (1, 0) + flatPath J q.1 (f q) (flatDeriv f q (0, 1)) = 0)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1)
    {DA : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {DB : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasFDerivAt (fun v => chartA Φ J (z, v)) (DA (Ψ (z, f z))) (Ψ (z, f z)))
    (hB : HasFDerivAt (fun v => chartB Φ J (z, v)) (DB (Ψ (z, f z))) (Ψ (z, f z))) :
    quasilinearDeriv (fun v => chartA Φ J (z, v)) DA DB (Ψ (z, f z))
      (fderiv ℝ (fun q => Ψ (q, f q)) z (0, 1)) (chartVelocity Ψ f z)
      (fderiv ℝ (chartVelocity Ψ f) z (1, 0))
      (fderiv ℝ (chartVelocity Ψ f) z (0, 1)) = 0 := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hfat : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f q := fun q hq =>
    hf.contMDiffAt (mem_of_superset (hopen.mem_nhds ⟨hq, mem_univ _⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hnearat : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, f q) ∈ W := fun q hq =>
    hnear q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩
  set m : ℝ × ℝ × ℝ → (ℝ × ℝ) × X := fun c => (c.2, f (c.2.1, c.2.2 + c.1))
  set Ξ : ℝ × ℝ × ℝ → Fin d → ℂ := fun c => Ψ (m c)
  have hm : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞ m (0, q) :=
    fun q hq => contDiff_snd.contMDiff.contMDiffAt.prodMk ((hfat q hq).comp_of_eq
      ((by fun_prop : ContDiff ℝ ∞ fun c : ℝ × ℝ × ℝ =>
        (c.2.1, c.2.2 + c.1)).contMDiff.contMDiffAt) (by simp))
  have hΞ : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → ContDiffAt ℝ ∞ Ξ (0, q) := fun q hq =>
    contMDiffAt_iff_contDiffAt.1 ((hD.contMDiffOn_inverse.contMDiffAt
      (hD.isOpen_target.mem_nhds (by simpa [m] using hnearat q hq))).comp (g := Ψ) (0, q) (hm q hq))
  have hvel : (fun q => fderiv ℝ Ξ (0, q) (1, 0)) =ᶠ[𝓝 z] chartVelocity Ψ f := by
    filter_upwards [hopen.mem_nhds ⟨hz, mem_univ _⟩] with q hq
    exact (((hΞ q hq.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun τ : ℝ => (τ, q))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))).deriv.symm.trans
      (chartVelocity_eq_deriv_translate Ψ f q).symm
  have hsec : (fun q => Ξ (0, q)) = fun q => Ψ (q, f q) := by
    funext q
    simp [Ξ, m]
  have hΞz : Ξ (0, z) = Ψ (z, f z) := congrFun hsec z
  have h := GLUA.quasilinearDeriv_family_eq_zero (Ξ := Ξ) (z := z)
    (e₁ := ((1 : ℝ), (0 : ℝ))) (e₂ := ((0 : ℝ), (1 : ℝ)))
    (A := fun v => chartA Φ J (z, v)) (B := fun v => chartB Φ J (z, v)) (DA := DA) (DB := DB)
    ((hΞ z hz).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (by rw [hΞz]; exact hA)
    (by rw [hΞz]; exact hB) ?_
  · rw [hsec, hΞz, hvel.fderiv_eq, hvel.eq_of_nhds] at h
    exact h
  have hcont : ContinuousAt (fun c : ℝ => m (c, z)) 0 :=
    (hm z hz).continuousAt.comp (f := fun c : ℝ => (c, z))
      (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hcont.preimage_mem_nhds
    (hD.isOpen_target.mem_nhds (by simpa [m] using hnearat z hz))] with c hc
  have hsh : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + c))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    ((hasFDerivAt_id z).add_const ((0 : ℝ), c)).congr_of_eventuallyEq
      (.of_forall fun q => by simp [Prod.ext_iff])
  have hfc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => f (q.1, q.2 + c)) z :=
    (hfat (z.1, z.2 + c) hz).comp z
      ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 + c)).contMDiff.contMDiffAt)
  refine chart_equation_of_flat_equation (f := fun q => f (q.1, q.2 + c)) hD hfc hc ?_
  have hder := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) z
    ((hfat (z.1, z.2 + c) hz).mdifferentiableAt (by simp)) hsh.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hsh.fderiv] at hder
  have hw : ∀ w : ℝ × ℝ, flatDeriv (fun q => f (q.1, q.2 + c)) z w =
      flatDeriv f (z.1, z.2 + c) w := fun w => ContinuousLinearMap.ext_iff.1 hder w
  rw [hw, hw]
  exact heq (z.1, z.2 + c) hz

end FloerAnalysis.GLUB
