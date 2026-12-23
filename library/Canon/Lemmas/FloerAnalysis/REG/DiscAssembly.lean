/-
Smoothness up to the boundary and exponential convergence of a disc from straightened coordinates.
-/
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.REG.StripDisc

/-!
# A disc at its edges and at its ends

At a point of an edge of the strip, in coordinates that straighten the boundary condition, the
strip form of a holomorphic disc, or of a solution for a family of paths that varies with the
time, is smooth up to the edge.  At an end, in coordinates that straighten both conditions, it
converges exponentially with all derivatives.  These are the cases of the statements of
`FloerAnalysis.MapChart` for strip forms.

## Main results

* `FloerAnalysis.StripChart.contMDiffWithinAt_edge_of_family`,
  `FloerAnalysis.StripChart.contMDiffWithinAt_edge`: smoothness at a point of an edge.
* `FloerAnalysis.StripChart.contMDiffOn_closedStrip`: smoothness on the closed strip.
* `FloerAnalysis.StripChart.convergesExponentially_end_of_eventually`,
  `FloerAnalysis.StripChart.convergesExponentially_end`: convergence at an end.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace StripChart

open HeegaardFloer.PathCoefficients (coefficients)
open MapChart (coordsSource)
open TorusChart (changeCoords IsStraightening)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {x₀ : X}
  {G : OpenPartialHomeomorph E E}

/-- **Smoothness at a point of an edge**, for a family of paths `J t` that depends smoothly on the
time `t`; the condition on the edge is straightened for the path at the time of the point. -/
theorem contMDiffWithinAt_edge_of_family [FiniteDimensional ℝ W]
    {J : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : X) (v : TangentSpace 𝓘(ℝ, E) q),
      J t s q (J t s q v) = -v)
    (hJd : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => coefficients (J a.1) x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (1, 0) +
        J p.2 p.1 (stripForm u p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (0, 1)) = 0)
    {T : Set X} {P : E →L[ℝ] W} {c ε t₀ : ℝ} (hstr : IsStraightening (J t₀) x₀ T P G)
    (hcε : c = 0 ∧ ε = 1 ∨ c = 1 ∧ ε = -1) (hedge : ∀ t, stripForm u (c, t) ∈ T)
    (hmem : stripForm u (c, t₀) ∈ coordsSource x₀ G) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) (c, t₀) := by
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    rcases hcε with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  exact MapChart.contMDiffWithinAt_edge hstr (K := fun z => J z.2 z.1) hcε hc rfl (D := univ)
    univ_mem (fun z hz => hJ _ _ hz.1.1)
    (hJd.comp ((contDiff_snd.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      fun a ha => ⟨trivial, ha.1.1.1, ha.2⟩)
    (by rw [inter_univ]; exact StripDisc.continuousOn_stripForm u)
    (fun p _ hp => hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩))
    (fun t _ => hedge t) (fun p _ hp => heq p hp) hmem

/-- **Smoothness at a point of an edge.** -/
theorem contMDiffWithinAt_edge [FiniteDimensional ℝ W]
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hu : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u) {T : Set X} {P : E →L[ℝ] W}
    (hstr : IsStraightening J x₀ T P G)
    {c ε : ℝ} (hcε : c = 0 ∧ ε = 1 ∨ c = 1 ∧ ε = -1) (hedge : ∀ t, stripForm u (c, t) ∈ T)
    {t₀ : ℝ} (hmem : stripForm u (c, t₀) ∈ coordsSource x₀ G) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) (c, t₀) :=
  contMDiffWithinAt_edge_of_family (J := fun _ => J) (fun _ => hJ.1)
    ((HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.2 x₀).comp contDiffOn_snd
      fun _ ha => ha.2)
    (StripDisc.contMDiffOn_stripForm hu.1)
    (fun _ hp => StripDisc.mfderiv_stripForm_equation hJ.1 hu hp) hstr hcε hedge hmem

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Smoothness on the closed strip**, from smoothness at the points of the two edges. -/
theorem contMDiffOn_closedStrip (hu : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u)
    (hedge : ∀ c ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
      (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) (c, t)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  rintro ⟨s, t⟩ ⟨hs, -⟩
  rcases hs.1.eq_or_lt with h0 | h0
  · exact h0 ▸ hedge 0 (by simp) t
  rcases hs.2.eq_or_lt with h1 | h1
  · exact h1.symm ▸ hedge 1 (by simp) t
  exact ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h0, h1⟩, trivial⟩)).contMDiffWithinAt

/-- **Convergence at an end.**  The end `t → +∞` of `(s, t) ↦ f (s, τ t)`, `τ = ±1`, for a strip
form `f` that is smooth inside and satisfies the equation of the path `J` where `τ t` is large,
near `x₀` and with the two edge conditions straightened there. -/
theorem convergesExponentially_end_of_eventually [FiniteDimensional ℝ W]
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ))
    {τ Rₑ : ℝ}
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → Rₑ ≤ τ * p.2 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (1, 0) +
        J p.1 (stripForm u p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (0, 1)) = 0)
    {T₀ T₁ : Set X} {P₀ P₁ : E →L[ℝ] W}
    (hs₀ : IsStraightening J x₀ T₀ P₀ G) (hs₁ : IsStraightening J x₀ T₁ P₁ G)
    (hd : Disjoint P₀.ker P₁.ker) {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v w, P₀ v = 0 → P₀ w = 0 → Ω v w = 0)
    (hΩ₁ : ∀ v w, P₁ v = 0 → P₁ w = 0 → Ω v w = 0) {k : ℝ} (hk : 0 < k)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
      k * ‖v‖ ^ 2 ≤ Ω v (changeCoords (coefficients J x₀) G (s, z) v))
    (hτ : τ * τ = 1) (hedge₀ : ∀ t, stripForm u (0, t) ∈ T₀)
    (hedge₁ : ∀ t, stripForm u (1, t) ∈ T₁)
    (hend : ∀ U ∈ 𝓝 x₀, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (p.1, τ * p.2)) x₀ :=
  MapChart.convergesExponentially_end hJ hs₀ hs₁ hd hΩ hΩ₀ hΩ₁ hk htame hτ (R₀ := Rₑ)
    ((StripDisc.continuousOn_stripForm u).comp (Continuous.continuousOn (by fun_prop))
      fun _ hp => ⟨hp.1, trivial⟩)
    (fun _ hp => hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp.1, trivial⟩))
    (fun _ _ => hedge₀ _) (fun _ _ => hedge₁ _)
    (fun p hp => heq (p.1, τ * p.2) hp.1 (by rw [← mul_assoc, hτ, one_mul]; exact hp.2.le)) hend

/-- **Convergence at an end.**  The end `t → +∞` of `(s, t) ↦ f (s, τ t)`, `τ = ±1`, for the strip
form `f` of a holomorphic disc, near `x₀` and with the two edge conditions straightened there. -/
theorem convergesExponentially_end [FiniteDimensional ℝ W]
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hu : HeegaardFloer.IsHolomorphicDisk 𝓘(ℝ, E) J u) {T₀ T₁ : Set X} {P₀ P₁ : E →L[ℝ] W}
    (hs₀ : IsStraightening J x₀ T₀ P₀ G) (hs₁ : IsStraightening J x₀ T₁ P₁ G)
    (hd : Disjoint P₀.ker P₁.ker) {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v w, P₀ v = 0 → P₀ w = 0 → Ω v w = 0)
    (hΩ₁ : ∀ v w, P₁ v = 0 → P₁ w = 0 → Ω v w = 0) {k : ℝ} (hk : 0 < k)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
      k * ‖v‖ ^ 2 ≤ Ω v (changeCoords (coefficients J x₀) G (s, z) v))
    {τ : ℝ} (hτ : τ * τ = 1) (hedge₀ : ∀ t, stripForm u (0, t) ∈ T₀)
    (hedge₁ : ∀ t, stripForm u (1, t) ∈ T₁)
    (hend : ∀ U ∈ 𝓝 x₀, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (p.1, τ * p.2)) x₀ :=
  convergesExponentially_end_of_eventually (Rₑ := 0) hJ (StripDisc.contMDiffOn_stripForm hu.1)
    (fun _ hp _ => StripDisc.mfderiv_stripForm_equation hJ.1 hu hp) hs₀ hs₁ hd hΩ hΩ₀ hΩ₁ hk htame
    hτ hedge₀ hedge₁ hend

end StripChart

end FloerAnalysis
