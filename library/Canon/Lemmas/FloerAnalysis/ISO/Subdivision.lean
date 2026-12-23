/-
An isotopy of circles is a finite chain of short steps, transverse to fixed curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphSystems
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates
import Mathlib.Topology.UnitInterval

/-!
# Subdivision of an isotopy into short steps

In a short step the old and the new circles are, in common disjoint bands, the core and the
graph of a fixed multiple of the sine: each new circle meets the old one in two points, and
these are off the fixed curves.  An isotopy whose two ends are transverse to the fixed curves is
a finite chain of short steps, all through systems transverse to the fixed curves and off the
set that the isotopy avoids.  Between two nearby times the chain goes through the graph of a
large multiple of the sine, moved up or down a little.

## Main results

* `FloerAnalysis.Isotopy.IsShortStep K r α β β'`: the short steps.
* `FloerAnalysis.Isotopy.exists_shortSteps`: isotopies are chains of short steps.
* `FloerAnalysis.Isotopy.exists_transverse_translate`: a system has transverse translates.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter MeasureTheory
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- Disjoint bands off a set. -/
structure IsBandFamily (K : Set S) (G : n → ℝ × ℝ → S) : Prop where
  /-- Each map is a band. -/
  isBand : ∀ i, IsBand (G i)
  /-- The bands are disjoint. -/
  eq_of_apply_eq : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j
  /-- The bands avoid the set. -/
  notMem : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K

/-- The circles `β'` are a short step from `β`: both are circle systems off `K` transverse to
`α`, and in common bands off `K` they are the core and the graph of `r sin`, meeting off `α`. -/
structure IsShortStep (K : Set S) (r : ℝ) (α : m → ℝ → S) (β β' : n → ℝ → S) : Prop where
  /-- The old circles. -/
  system_left : IsCircleSystem K β
  /-- The new circles. -/
  system_right : IsCircleSystem K β'
  /-- The old circles are transverse to the fixed curves. -/
  transverse_left : IsTransverse α β
  /-- The new circles are transverse to the fixed curves. -/
  transverse_right : IsTransverse α β'
  /-- The common bands. -/
  exists_bands : ∃ G : n → ℝ × ℝ → S, IsBandFamily K G ∧
    (∀ i, range (β i) = range fun θ => G i (θ, 0)) ∧
    (∀ i, range (β' i) = range fun θ => G i (θ, r * Real.sin θ)) ∧
    ∀ i j σ θ, Real.sin θ = 0 → α j σ ≠ G i (θ, 0)

/-- A band family is a system of bands. -/
theorem IsBandFamily.isBandSystem {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) :
    IsBandSystem G :=
  Isotopy.isBandSystem hG.isBand hG.eq_of_apply_eq

variable [RiemannSurface S] {K : Set S}

/-- **Normal form of two twice crossing graphs.** -/
theorem IsBandFamily.exists_normalForm {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {f g : n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hgp : ∀ i, Periodic (g i) (2 * π))
    (hfb : ∀ i θ, |f i θ| < 1) (hgb : ∀ i θ, |g i θ| < 1)
    (hcr : ∀ i, ∃ a b, IsTwoCrossing (fun θ => g i θ - f i θ) a b) {r : ℝ} (hr : 0 < r) :
    ∃ G' : n → ℝ × ℝ → S, IsBandFamily K G' ∧
      (∀ i, (range fun θ => G' i (θ, 0)) = range fun θ => G i (θ, f i θ)) ∧
      (∀ i, (range fun θ => G' i (θ, r * Real.sin θ)) = range fun θ => G i (θ, g i θ)) ∧
      ∀ i θ, Real.sin θ = 0 → ∃ u, f i u = g i u ∧ G' i (θ, 0) = G i (u, f i u) := by
  choose a b hab using hcr
  choose Φ A hΦ _ hsurj _ _ _ _ hA _ hAb hAp hAi _ hAd hA0 hAr using fun i =>
    exists_sineCoordinates (hf i) (hg i) (hfp i) (hgp i) (hfb i) (hgb i) (hab i) hr
  refine ⟨fun i => G i ∘ A i, ⟨fun i => (hG.isBand i).comp (hA i) (hAb i) (hAp i) (hAi i) (hAd i),
    fun i j p q _ _ h => hG.eq_of_apply_eq i j _ _ (hAb i p) (hAb j q) h,
    fun i p _ => hG.notMem i _ (hAb i p)⟩, fun i => ?_, fun i => ?_, fun i θ hθ => ⟨Φ i θ, ?_, ?_⟩⟩
  · simp only [comp_apply, hA0]
    exact (hsurj i).range_comp fun u => G i (u, f i u)
  · simp only [comp_apply, hAr]
    exact (hsurj i).range_comp fun u => G i (u, g i u)
  · have h1 := hAr i θ
    rw [hθ, mul_zero, hA0] at h1
    exact (Prod.ext_iff.1 h1).2
  · simp [hA0]

/-- The graph of `f` in the parameter of the band, in a family. -/
theorem IsBandFamily.isCircleSystem {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {ε : ℝ}
    (hε : ε ≤ 1) {γ : n → ℝ → S} (hγ : ∀ i, IsSmallGraph (G i) ε (γ i)) : IsCircleSystem K γ :=
  isCircleSystem_graph hG.isBand hG.eq_of_apply_eq hG.notMem hε hγ

omit [RiemannSurface S] in
/-- A system that is a small graph in the bands has the points of the graphs, and is transverse
to the curves only if the graphs are so in the parameters of the bands; then the common points
are countable. -/
theorem IsBandFamily.exists_graph [Finite n] [Countable m] {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) {ε : ℝ} (hε : ε ≤ 1) {X : n → ℝ → S}
    (hX : ∀ i, IsSmallGraph (G i) ε (X i)) {α : m → ℝ → S}
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j)) (ht : IsTransverse α X) :
    ∃ g : n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (g i) ∧ Periodic (g i) (2 * π) ∧
        (∀ θ, |g i θ| < ε) ∧ (∀ θ, |deriv (g i) θ| < ε) ∧
        range (X i) = range fun θ => G i (θ, g i θ)) ∧
      {x | ∃ i j σ θ, α j σ = x ∧ x = G i (θ, g i θ)}.Countable := by
  choose h g hh hhd hhp hg hgp hgb hgd he using hX
  have hsurj := fun i => surjective_of_add_period (hh i).continuous (hhp i)
  refine ⟨g, fun i => ⟨hg i, hgp i, hgb i, hgd i, ?_⟩, ?_⟩
  · rw [funext (he i)]
    exact range_reparam_graph (g := g i) (hsurj i)
  refine (countable_iUnion fun i => countable_iUnion fun j =>
    ((hG.isBand i).countable_setOf_mem_graph (hg i) (hgp i)
      (fun θ => (hgb i θ).trans_le hε) (hα j) fun σ u hu => ?_).image (α j)).mono ?_
  · obtain ⟨θ, rfl⟩ := hsurj i u
    have h1 := ht j i σ θ (hu.trans (he i θ).symm)
    rw [funext (he i), (hG.isBand i).signedArea_reparam_graph (hh i) (hg i)] at h1
    exact right_ne_zero_of_mul h1
  · rintro x ⟨i, j, σ, θ, h1, h2⟩
    exact mem_iUnion₂.2 ⟨i, j, σ, ⟨θ, h1.trans h2⟩, h1⟩

/-- **Two systems that are small graphs in common bands are joined by two short steps.** -/
theorem IsBandFamily.exists_steps [Finite n] [Countable m] {G : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) {r : ℝ} (hr : 0 < r) {α : m → ℝ → S}
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j)) {X Y : n → ℝ → S}
    (hX : ∀ i, IsSmallGraph (G i) (1 / 8) (X i)) (hY : ∀ i, IsSmallGraph (G i) (1 / 8) (Y i))
    (hXt : IsTransverse α X) (hYt : IsTransverse α Y) :
    ∃ H, IsShortStep K r α X H ∧ IsShortStep K r α H Y := by
  obtain ⟨f, hf, hPX⟩ := hG.exists_graph (by norm_num) hX hα hXt
  obtain ⟨g, hg, hPY⟩ := hG.exists_graph (by norm_num) hY hα hYt
  have hsin : ContDiff ℝ ∞ fun θ => 1 / 2 * Real.sin θ := contDiff_const.mul Real.contDiff_sin
  have hsinp : Periodic (fun θ => 1 / 2 * Real.sin θ) (2 * π) := fun θ => by simp
  obtain ⟨s, hs, hst, hsP⟩ := (Measure.dense_of_ae (μ := (volume : Measure ℝ))
    (p := fun s => (∀ i j σ θ, |1 / 2 * Real.sin θ + s| < 1 →
        α j σ = G i (θ, 1 / 2 * Real.sin θ + s) →
        signedArea (curveVelocity (α j) σ)
          (curveVelocity (fun u => G i (u, 1 / 2 * Real.sin u + s)) θ) ≠ 0) ∧
      ∀ i θ, |1 / 2 * Real.sin θ + s| < 1 →
        G i (θ, 1 / 2 * Real.sin θ + s) ∉
          {x | ∃ i j σ θ, α j σ = x ∧ x = G i (θ, f i θ)} ∪
            {x | ∃ i j σ θ, α j σ = x ∧ x = G i (θ, g i θ)})
    ((eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (hG.isBand i).ae_transverse_graph_add hsin hsinp (hα j)).and
      (eventually_countable_forall.2 fun i =>
        (hG.isBand i).ae_graph_add_notMem hsinp (hPX.union hPY)))).inter_open_nonempty
    (Ioo (-(1 / 8) : ℝ) (1 / 8)) isOpen_Ioo (by norm_num)
  set φ : ℝ → ℝ := fun θ => 1 / 2 * Real.sin θ + s with hφdef
  have hφ : ContDiff ℝ ∞ φ := hsin.add contDiff_const
  have hφp : Periodic φ (2 * π) := fun θ => by simp [hφdef]
  have hs' := abs_lt.2 hs
  have hφb : ∀ θ, |φ θ| < 1 := fun θ => by
    have := abs_add_le (1 / 2 * Real.sin θ) s
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith [Real.abs_sin_le_one θ]
  have hφd : ∀ θ, |deriv φ θ| < 1 := fun θ => by
    rw [(((Real.hasDerivAt_sin θ).const_mul (1 / 2)).add_const s).deriv, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_cos_le_one θ]
  have hcross : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → Periodic F (2 * π) → (∀ θ, |F θ| < 1 / 8) →
      (∀ θ, |deriv F θ| < 1 / 8) → ∃ a b, IsTwoCrossing (fun θ => φ θ - F θ) a b := by
    intro F hF hFp hFb hFd
    obtain ⟨a, b, h⟩ := exists_isTwoCrossing_sin_sub (f := fun θ => F θ - s) (K := 1 / 2)
      (hF.sub contDiff_const) (fun θ => by simp [hFp θ])
      (fun θ => by linarith [abs_sub (F θ) s, hFb θ])
      fun θ => by rw [deriv_sub_const]; linarith [hFd θ]
    refine ⟨a, b, ?_⟩
    rwa [show (fun θ => φ θ - F θ) = fun θ => 1 / 2 * Real.sin θ - (F θ - s) from
      funext fun θ => by simp only [hφdef]; ring]
  set H : n → ℝ → S := fun i θ => G i (θ, φ θ)
  have hH : IsCircleSystem K H := hG.isCircleSystem le_rfl fun i =>
    ⟨id, φ, contDiff_id, fun θ => by simp, fun θ => rfl, hφ, hφp, hφb, hφd, fun θ => rfl⟩
  have hHt : IsTransverse α H := fun j i σ θ h => hst i j σ θ (hφb θ) h
  have hoff : ∀ (F : n → ℝ → ℝ),
      (∀ i u θ, G i (θ, φ θ) = G i (u, F i u) → ∀ j σ, α j σ ≠ G i (θ, φ θ)) →
      ∀ i u, φ u = F i u → ∀ j σ, α j σ ≠ G i (u, φ u) :=
    fun F h i u hu => h i u u (by rw [hu])
  have hoffX := hoff f fun i u θ h j σ hσ =>
    hsP i θ (hφb θ) (Or.inl ⟨i, j, σ, u, hσ, h⟩)
  have hoffY := hoff g fun i u θ h j σ hσ =>
    hsP i θ (hφb θ) (Or.inr ⟨i, j, σ, u, hσ, h⟩)
  refine ⟨H, ⟨hG.isCircleSystem (by norm_num) hX, hH, hXt, hHt, ?_⟩,
    ⟨hH, hG.isCircleSystem (by norm_num) hY, hHt, hYt, ?_⟩⟩
  · obtain ⟨G', hG', h0, hr', hz⟩ := hG.exists_normalForm (f := f) (g := fun _ => φ)
      (fun i => (hf i).1) (fun _ => hφ) (fun i => (hf i).2.1) (fun _ => hφp)
      (fun i θ => ((hf i).2.2.1 θ).trans (by norm_num)) (fun _ => hφb)
      (fun i => hcross _ (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2.1) hr
    refine ⟨G', hG', fun i => (hf i).2.2.2.2.trans (h0 i).symm, fun i => (hr' i).symm,
      fun i j σ θ hθ => ?_⟩
    obtain ⟨u, hu, he⟩ := hz i θ hθ
    rw [he, hu]
    exact hoffX i u hu.symm j σ
  · obtain ⟨G', hG', h0, hr', hz⟩ := hG.exists_normalForm (f := fun _ => φ) (g := g)
      (fun _ => hφ) (fun i => (hg i).1) (fun _ => hφp) (fun i => (hg i).2.1) (fun _ => hφb)
      (fun i θ => ((hg i).2.2.1 θ).trans (by norm_num))
      (fun i => by
        obtain ⟨a, b, h⟩ := hcross _ (hg i).1 (hg i).2.1 (hg i).2.2.1 (hg i).2.2.2.1
        refine ⟨b, a + 2 * π, ?_⟩
        simpa [neg_sub] using h.neg_fun) hr
    refine ⟨G', hG', fun i => (h0 i).symm, fun i => (hg i).2.2.2.2.trans (hr' i).symm,
      fun i j σ θ hθ => ?_⟩
    obtain ⟨u, hu, he⟩ := hz i θ hθ
    rw [he]
    exact hoffY i u hu j σ

omit [RiemannSurface S] in
/-- A transverse system near a given one, which is a small graph in two given band families. -/
theorem IsBandFamily.exists_transverse_near [Finite n] [Countable m] {G G' : n → ℝ × ℝ → S}
    (hG : IsBandFamily K G) (hG' : IsBandFamily K G') {α : m → ℝ → S}
    (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j)) {γ : n → ℝ → S} {ε : ℝ} (hε : ε ≤ 1)
    (hγ : ∀ i, IsSmallGraph (G i) ε (γ i)) (hγ' : ∀ i, IsSmallGraph (G' i) ε (γ i)) :
    ∃ X : n → ℝ → S, IsTransverse α X ∧
      (∀ i, IsSmallGraph (G i) ε (X i)) ∧ ∀ i, IsSmallGraph (G' i) ε (X i) := by
  choose h g hh hhd hhp hg hgp hgb hgd he using hγ
  have hsurj := fun i => surjective_of_add_period (hh i).continuous (hhp i)
  set c : n → ℝ × ℝ → S := fun i w => G i (h i w.2, g i (h i w.2) + w.1)
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (c i) := fun i =>
    (hG.isBand i).contMDiff.comp (((hh i).comp contDiff_snd).prodMk
      ((((hg i).comp (hh i)).comp contDiff_snd).add contDiff_fst)).contMDiff
  have hcp : ∀ i s θ, c i (s, θ + 2 * π) = c i (s, θ) := fun i s θ => by
    simp only [c, hhp i θ, hgp i (h i θ), (hG.isBand i).periodic]
  have hc0 : ∀ i, (fun θ => c i (0, θ)) = γ i := fun i => funext fun θ => by simp [c, he]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, IsSmallGraph (G i) ε (fun θ => c i (s, θ)) ∧
      IsSmallGraph (G' i) ε fun θ => c i (s, θ) :=
    eventually_all.2 fun i =>
      ((hG.isBand i).eventually_graph (hc i) (hcp i) hε
        (by rw [hc0]; exact ⟨h i, g i, hh i, hhd i, hhp i, hg i, hgp i, hgb i, hgd i, he i⟩)).and
      ((hG'.isBand i).eventually_graph (hc i) (hcp i) hε (by rw [hc0]; exact hγ' i))
  have hin : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i θ, |g i θ + s| < 1 := by
    refine eventually_all.2 fun i => ?_
    have := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s θ => |g i θ + s| < 1) (K := Icc (0 : ℝ) (2 * π)) fun θ _ =>
        (continuous_abs.comp (((hg i).continuous.comp continuous_snd).add
          continuous_fst)).continuousAt.eventually_lt continuousAt_const
          (by simpa using (hgb i θ).trans_le hε)
    filter_upwards [this] with s hs θ
    obtain ⟨u, hu, hue⟩ := (hgp i).exists_mem_Ico₀ Real.two_pi_pos θ
    rw [hue]
    exact hs u (Ico_subset_Icc_self hu)
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 (hnear.and hin)
  obtain ⟨s, hsU, hs⟩ := ((Measure.dense_of_ae (μ := (volume : Measure ℝ))
    (p := fun s => ∀ i j σ θ, |g i θ + s| < 1 → α j σ = G i (θ, g i θ + s) →
      signedArea (curveVelocity (α j) σ) (curveVelocity (fun u => G i (u, g i u + s)) θ) ≠ 0)
    (eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (hG.isBand i).ae_transverse_graph_add (hg i) (hgp i) (hα j))).inter_open_nonempty
    U hUo ⟨0, hU0⟩)
  refine ⟨fun i θ => c i (s, θ), fun j i σ θ he' => ?_, fun i => ((hU s hsU).1 i).1,
    fun i => ((hU s hsU).1 i).2⟩
  rw [(hG.isBand i).signedArea_reparam_graph (hh i) ((hg i).add contDiff_const)]
  exact mul_ne_zero (hhd i θ).ne' (hs i j σ (h i θ) ((hU s hsU).2 i _) he')

/-- **Transverse translates.**  A circle system off a closed set moves off that set to a system
transverse to given curves. -/
theorem exists_transverse_translate [CompactSpace S] [Finite n] [Countable m] (hK : IsClosed K)
    {α : m → ℝ → S} (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j)) {γ : n → ℝ → S}
    (hγ : IsCircleSystem K γ) :
    ∃ c : n → ℝ × ℝ → S, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      (∀ i t θ, c i (t, θ + 2 * π) = c i (t, θ)) ∧ (∀ i θ, c i (0, θ) = γ i θ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i θ => c i (t, θ)) ∧
      IsTransverse α fun i θ => c i (1, θ) := by
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := exists_isBand hγ.contMDiff hγ.periodic hγ.velocity_ne_zero
    hγ.injective hγ.disjoint hK fun i => disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hγ.notMem i θ
  obtain ⟨s, hs, hst⟩ := (Measure.dense_of_ae (μ := (volume : Measure ℝ))
    (p := fun s => ∀ i j σ θ, |(0 : ℝ) + s| < 1 → α j σ = G i (θ, (0 : ℝ) + s) →
      signedArea (curveVelocity (α j) σ)
        (curveVelocity (fun u => G i (u, (0 : ℝ) + s)) θ) ≠ 0)
    (eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (hG i).ae_transverse_graph_add contDiff_const (fun _ => rfl) (hα j))).inter_open_nonempty
    (Ioo (-1 : ℝ) 1) isOpen_Ioo (by norm_num)
  have hs' := abs_lt.2 hs
  refine ⟨fun i w => G i (w.2, w.1 * s), fun i => (hG i).contMDiff.comp
    (contDiff_snd.prodMk (contDiff_fst.mul contDiff_const)).contMDiff,
    fun i t θ => (hG i).periodic θ (t * s), fun i θ => by simp [hG0], fun t ht => ?_,
    fun j i σ θ h => ?_⟩
  · have hts : |t * s| < 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt hs'
    exact isCircleSystem_graph hG hGd hGK le_rfl fun i => ⟨id, fun _ => t * s, contDiff_id,
      fun θ => by simp, fun θ => rfl, contDiff_const, fun _ => rfl, fun _ => hts,
      fun θ => by simp, fun θ => rfl⟩
  · simp only [one_mul] at h ⊢
    have := hst i j σ θ
    simp only [zero_add] at this
    exact this hs' h

/-- **Isotopies are chains of short steps.** -/
theorem exists_shortSteps [CompactSpace S] [Finite n] [Countable m] (hK : IsClosed K) {r : ℝ}
    (hr : 0 < r) {α : m → ℝ → S} (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j))
    {c : n → ℝ × ℝ → S} (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (c i))
    (hsys : ∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i θ => c i (t, θ))
    (hper : ∀ i t θ, c i (t, θ + 2 * π) = c i (t, θ))
    (h0 : IsTransverse α fun i θ => c i (0, θ)) (h1 : IsTransverse α fun i θ => c i (1, θ)) :
    Relation.ReflTransGen (IsShortStep K r α) (fun i θ => c i (0, θ))
      fun i θ => c i (1, θ) := by
  -- bands round the circles of each time
  have hwin : ∀ τ : unitInterval, ∃ G : n → ℝ × ℝ → S, IsBandFamily K G ∧
      ∀ᶠ x : unitInterval in 𝓝 τ, ∀ i, IsSmallGraph (G i) (1 / 8) fun θ => c i ((x : ℝ), θ) := by
    intro τ
    have h := hsys τ τ.2
    obtain ⟨G, hG, hG0, hGK, hGd⟩ := exists_isBand h.contMDiff h.periodic h.velocity_ne_zero
      h.injective h.disjoint hK fun i => disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ h.notMem i θ
    refine ⟨G, ⟨hG, hGd, hGK⟩, ?_⟩
    exact continuous_subtype_val.continuousAt.eventually (eventually_all.2 fun i =>
      (hG i).eventually_graph (hc i) (hper i) (by norm_num)
        (isSmallGraph_core (by norm_num) fun θ => (hG0 i θ).symm))
  choose G hG hev using hwin
  choose U hU hUo hUτ using fun τ => eventually_nhds_iff.1 (hev τ)
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo
    fun τ _ => mem_iUnion.2 ⟨τ, hUτ τ⟩
  choose w hw using htc
  have hsmall : ∀ k, ∀ x ∈ Icc (t k) (t (k + 1)), ∀ i,
      IsSmallGraph (G (w k) i) (1 / 8) fun θ => c i ((x : ℝ), θ) := fun k x hx i =>
    hU (w k) x (hw k hx) i
  have hreach : ∀ k, ∃ X, Relation.ReflTransGen (IsShortStep K r α) (fun i θ => c i (0, θ)) X ∧
      IsTransverse α X ∧ ∀ i, IsSmallGraph (G (w k) i) (1 / 8) (X i) := by
    intro k
    induction k with
    | zero =>
      exact ⟨_, .refl, h0, fun i => by simpa [ht0] using hsmall 0 (t 0) ⟨le_rfl, htm (by simp)⟩ i⟩
    | succ k ih =>
      obtain ⟨X, hXr, hXt, hXs⟩ := ih
      obtain ⟨Y, hYt, hYs, hYs'⟩ := (hG (w k)).exists_transverse_near (hG (w (k + 1))) hα
        (by norm_num) (hsmall k (t (k + 1)) ⟨htm (by simp), le_rfl⟩)
        (hsmall (k + 1) (t (k + 1)) ⟨le_rfl, htm (by simp)⟩)
      obtain ⟨H, hXH, hHY⟩ := (hG (w k)).exists_steps hr hα hXs hYs hXt hYt
      exact ⟨Y, (hXr.tail hXH).tail hHY, hYt, hYs'⟩
  obtain ⟨X, hXr, hXt, hXs⟩ := hreach N
  obtain ⟨H, hXH, hHY⟩ := (hG (w N)).exists_steps hr hα hXs
    (fun i => by simpa [hN N le_rfl] using hsmall N (t N) ⟨le_rfl, htm (by simp)⟩ i) hXt h1
  exact (hXr.tail hXH).tail hHY

end Isotopy

end FloerAnalysis
