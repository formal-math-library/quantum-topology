/-
A reading at a disc, uniformly along the sections that are near it on a short window.
-/
import Canon.Lemmas.FloerApplications.Signs.ReadingWindow
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A reading on one side of a neck

Let a disc be read in a chart family, with a form on the fibre at a point.  A reading of the
target is then, at every disc that agrees uniformly on a short window moved in time with the
given one, read in any family with the same fibres there: nearly that form on the bounded sections
of that window, with the slope of the given disc over it, and nearly linear in the sections.

## Main results

* `FarFloer.Signs.exists_side_reading`: the reading.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

/-- Moving the two values a little moves the slope a little. -/
theorem abs_slope_sub_le {h e x x₀ y y₀ m : ℝ} (hh : 0 < h) (k₀ : |x - x₀| ≤ h * e / 4)
    (k₁ : |y - y₀| ≤ h * e / 4) (hs : |(y₀ - x₀) / h - m| ≤ e / 2) : |(y - x) / h - m| ≤ e := by
  have hd : |((y - x) - (y₀ - x₀)) / h| ≤ e / 2 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    obtain ⟨a1, a2⟩ := abs_le.1 k₀
    obtain ⟨b1, b2⟩ := abs_le.1 k₁
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [sub_div] at hd
  obtain ⟨a1, a2⟩ := abs_le.1 hd
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A form near another is near it at a nearby vector. -/
theorem abs_apply_sub_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D ℓ : V →L[ℝ] ℝ} {w w₀ : V} {e e₁ B b : ℝ} (hD : ‖D - ℓ‖ ≤ e₁) (hw : ‖w‖ ≤ B)
    (hwb : ‖w - w₀‖ ≤ b) (h₁ : e₁ * B ≤ e / 2) (h₂ : ‖ℓ‖ * b ≤ e / 2) :
    |D w - ℓ w₀| ≤ e := by
  rw [show D w - ℓ w₀ = (D - ℓ) w + ℓ (w - w₀) by simp]
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  linarith [((D - ℓ).le_opNorm w).trans
    (mul_le_mul hD hw (norm_nonneg _) ((norm_nonneg _).trans hD)),
    (ℓ.le_opNorm (w - w₀)).trans (mul_le_mul_of_nonneg_left hwb (norm_nonneg _))]

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y x' y' : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The disc `u'`, with section `η` in the family `Φ'`, is on the window of length `h` moved by `c`
within `ε` of `u`, and the family has there the fibres of `Φ`. -/
structure IsSideMember (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (u : C(closedBall (0 : ℂ) 1, X)) (q₀ : ℝ × ℝ) (h ε c : ℝ) (Tα Tβ : Set X) (x' y' : X)
    (Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ' : (ℝ × ℝ) × X → Fin d → ℂ)
    (V' : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W' : Set ((ℝ × ℝ) × X)) (ρ' R' : ℝ)
    (u' : C(closedBall (0 : ℂ) 1, X)) (η : StripSections d p) : Prop where
  /-- The family. -/
  chart : IsDiscChart Tα Tβ x' y' Φ' Ψ' V' W' ρ' R'
  /-- The section. -/
  isSection : IsSectionOf Φ' ρ' η u'
  /-- The fibres. -/
  fibre : ∀ σ ∈ Icc 0 h, ∀ w, Φ' ((q₀.1, q₀.2 + c + σ), w) = Φ ((q₀.1, q₀.2 + σ), w)
  /-- The inverses. -/
  inverse : ∀ σ ∈ Icc 0 h, ∀ z, Ψ' ((q₀.1, q₀.2 + c + σ), z) = Ψ ((q₀.1, q₀.2 + σ), z)
  /-- The values are near. -/
  near : ∀ σ ∈ Icc 0 h,
    dist (stripForm u' (q₀.1, q₀.2 + c + σ)) (stripForm u (q₀.1, q₀.2 + σ)) ≤ ε

/-- **The reading on one side.** -/
theorem exists_side_reading (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ strip) {v₀ k : Fin d → ℂ} (hv₀ : ‖v₀‖ < ρ) (hu : stripForm u q₀ = Φ (q₀, v₀))
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (hk : HasDerivAt (fun h => Ψ (q₀, stripForm u (q₀.1, q₀.2 + h))) k 0) :
    ∃ a : PointReading d X, a.point = q₀ ∧ a.centre = stripForm u q₀ ∧
      HasDerivAt (fun h => (a.shift h).value u) (ℓ k) 0 ∧
      ∀ e > 0, ∀ C : ℝ, ∀ᶠ h in 𝓝[>] 0, ∃ ε > 0, ∀ (c : ℝ)
        {Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
        {V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W' : Set ((ℝ × ℝ) × X)} {ρ' R' : ℝ}
        {u' : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p},
        IsSideMember Φ Ψ u q₀ h ε c Tα Tβ x' y' Φ' Ψ' V' W' ρ' R' u' η →
        (∀ σ ∈ Icc 0 h, stripForm u' ((a.shift c).shift σ).point ∈
            (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
          ∀ w : StripSections d p, ‖w‖ ≤ C → |((a.shift c).shift σ).inFrame
              (Transverse.chartRep Φ' J (CR.rep η)) (CR.rep w ((a.shift c).shift σ).point) -
            ℓ (CR.rep w (a.shift c).point)| ≤ e) ∧
        |(((a.shift c).shift h).value u' - (a.shift c).value u') / h - ℓ k| ≤ e ∧
        ∀ {v' : C(closedBall (0 : ℂ) 1, X)} {η' : StripSections d p},
          IsSideMember Φ Ψ u q₀ h ε c Tα Tβ x' y' Φ' Ψ' V' W' ρ' R' v' η' →
          |(a.shift c).value u' - (a.shift c).value v' -
              ℓ (CR.rep (η - η') (a.shift c).point)| ≤
            e * ‖CR.rep (η - η') (a.shift c).point‖ := by
  obtain ⟨f, hf⟩ := exists_reading_window hc hq₀ hv₀ ℓ
  have hv : (q₀, v₀) ∈ V := hc.subset_source ⟨hq₀, mem_ball_zero_iff.2 hv₀⟩
  obtain ⟨hW₀, hΨ₀⟩ := hc.left_inv _ hv
  rw [← hu] at hW₀ hΨ₀ hf
  dsimp only at hW₀ hΨ₀
  set a : PointReading d X := ⟨q₀, stripForm u q₀, f⟩ with ha
  set g := fun w => f (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀) (Φ (q₀, w)))
  -- the reading has the form as derivative at the value
  have hsrc₀ : Φ (q₀, v₀) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀)).source :=
    hu ▸ mem_extChartAt_source _
  have hg : HasFDerivAt g ℓ v₀ := by
    have h1 := hasFDerivAt_fibre_reading hc hv hsrc₀ f
    suffices h2 : fderiv ℝ g v₀ = ℓ from h2 ▸ h1.differentiableAt.hasFDerivAt
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun e he => ?_))
    obtain ⟨δ, hδ, hwin, -⟩ := hf e he
    have := (hwin 0 (by simpa using hδ.le) v₀ (mem_closedBall_self hδ.le)).2.2
    simp only [add_zero, Prod.mk.eta] at this
    rw [zero_add]
    exact this
  have hcont : Continuous fun h : ℝ => stripForm u (q₀.1, q₀.2 + h) := by
    refine Continuous.congr ?_ fun h => GLUB.apply_stripPointIn u ⟨q₀.1, hq₀.1⟩ (q₀.2 + h)
    exact (u.continuous.comp GLUB.continuous_stripPointIn).comp
      (f := fun h : ℝ => ((⟨q₀.1, hq₀.1⟩ : Icc (0 : ℝ) 1), q₀.2 + h)) (by fun_prop)
  have hWo : IsOpen {z | (q₀, z) ∈ W} :=
    hc.isOpen_target.preimage (continuous_const.prodMk continuous_id)
  have hWh : ∀ᶠ h in 𝓝 (0 : ℝ), (q₀, stripForm u (q₀.1, q₀.2 + h)) ∈ W :=
    hcont.continuousAt.preimage_mem_nhds (hWo.mem_nhds (by simpa using hW₀))
  have hder : HasDerivAt (fun h => (a.shift h).value u) (ℓ k) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.comp_hasDerivAt (l := g) (0 : ℝ) ?_ hk) ?_
    · simpa [hΨ₀] using hg
    · filter_upwards [hWh] with h hh
      simp only [PointReading.value, PointReading.shift, a, g, Function.comp_apply,
        (hc.right_inv _ hh).2]
  refine ⟨a, rfl, rfl, hder, fun e he C => ?_⟩
  obtain ⟨⟨C₀, hC₀⟩, hequi⟩ := CR.hasEquicontinuousReps (d := d) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  set e₁ := e / 2 / ((|C₀| + 1) * (|C| + 1) + 1)
  have he₁ : 0 < e₁ := by positivity
  have he₁e : e₁ * ((|C₀| + 1) * (|C| + 1)) ≤ e / 2 := by
    have h1 : e₁ * ((|C₀| + 1) * (|C| + 1) + 1) = e / 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ₁, hδ₁, hwin, hlip⟩ := hf (min e₁ e) (lt_min he₁ he)
  obtain ⟨δ₂, hδ₂, hmod⟩ := hequi (e / 2 / ((‖ℓ‖ + 1) * (|C| + 1))) (by positivity)
  -- near the value the inverse stays in the window
  have hΨc : ∀ᶠ z : ℝ × X in 𝓝 (0, stripForm u q₀),
      ((q₀.1, q₀.2 + z.1), z.2) ∈ W ∧ Ψ ((q₀.1, q₀.2 + z.1), z.2) ∈ closedBall v₀ δ₁ := by
    have hm : Continuous fun z : ℝ × X => (((q₀.1, q₀.2 + z.1), z.2) : (ℝ × ℝ) × X) := by
      fun_prop
    have hmem : (((q₀.1, q₀.2 + (0 : ℝ)), stripForm u q₀) : (ℝ × ℝ) × X) ∈ W := by
      simpa using hW₀
    refine Filter.Eventually.and
      ((hm.continuousAt (x := ((0 : ℝ), stripForm u q₀))).preimage_mem_nhds
        (hc.isOpen_target.mem_nhds hmem)) ?_
    refine (ContinuousAt.comp (g := Ψ)
      (f := fun z : ℝ × X => (((q₀.1, q₀.2 + z.1), z.2) : (ℝ × ℝ) × X))
      (x := ((0 : ℝ), stripForm u q₀))
      (hc.contMDiffOn_inverse.continuousOn.continuousAt (hc.isOpen_target.mem_nhds hmem))
      hm.continuousAt).preimage_mem_nhds ?_
    simp only [Function.comp_apply, add_zero, Prod.mk.eta, hΨ₀]
    exact closedBall_mem_nhds v₀ hδ₁
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hΨc
  obtain ⟨η₁, hη₁, hu₁⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (ball_mem_nhds _ (half_pos hη₀)) :
      ∀ᶠ h in 𝓝 (0 : ℝ), stripForm u (q₀.1, q₀.2 + h) ∈
        ball (stripForm u (q₀.1, q₀.2 + 0)) (η₀ / 2))
  simp only [add_zero, Prod.mk.eta, Real.dist_eq, sub_zero] at hu₁
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |((a.shift h).value u - (a.shift 0).value u) / h - ℓ k| < e / 2 := by
    have := ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono _ fun h (hh : h ∈ Ioi (0 : ℝ)) => (ne_of_gt hh))).eventually
      (Metric.ball_mem_nhds _ (half_pos he))
    filter_upwards [this] with h hh
    rwa [slope_def_field, sub_zero, Real.dist_eq] at hh
  have hsmall : ∀ b > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), h < b := fun b hb =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hb)
  filter_upwards [hslope, self_mem_nhdsWithin, hsmall η₀ hη₀, hsmall η₁ hη₁, hsmall δ₁ hδ₁,
    hsmall δ₂ hδ₂] with h hsl (hh : 0 < h) hh₀ hh₁ hhδ₁ hhδ₂
  have hin : ∀ σ ∈ Icc 0 h, ∀ z, dist z (stripForm u (q₀.1, q₀.2 + σ)) < η₀ / 2 →
      ((q₀.1, q₀.2 + σ), z) ∈ W ∧ Ψ ((q₀.1, q₀.2 + σ), z) ∈ closedBall v₀ δ₁ := fun σ hσ z hz => by
    refine hball (y := (σ, z)) ?_
    have h1 := hu₁ (y := σ) (by rw [abs_of_nonneg hσ.1]; linarith [hσ.2])
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    refine max_lt (by linarith [hσ.2]) ?_
    rw [mem_ball] at h1
    linarith [dist_triangle z (stripForm u (q₀.1, q₀.2 + σ)) (stripForm u q₀)]
  have hsrc : ∀ σ ∈ Icc 0 h,
      stripForm u (q₀.1, q₀.2 + σ) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀)).source :=
    fun σ hσ => by
      obtain ⟨hW', hb⟩ := hin σ hσ _ (by rw [dist_self]; positivity)
      obtain ⟨-, hs, -⟩ := hwin σ
        (by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]) _ hb
      rwa [(hc.right_inv _ hW').2] at hs
  have hvalc : ∀ σ ∈ Icc 0 h, ∃ ε > 0, ∀ z, dist z (stripForm u (q₀.1, q₀.2 + σ)) ≤ ε →
      |f (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀) z) - (a.shift σ).value u| ≤ h * e / 4 :=
    fun σ hσ => by
      obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        ((ContinuousAt.comp (g := f) f.continuous.continuousAt
          (continuousAt_extChartAt' (hsrc σ hσ))).preimage_mem_nhds
            (closedBall_mem_nhds _ (show 0 < h * e / 4 by positivity)))
      exact ⟨ε, hε, fun z hz => hb hz⟩
  obtain ⟨ε₀, hε₀, hv0⟩ := hvalc 0 (left_mem_Icc.2 hh.le)
  obtain ⟨ε₁, hε₁, hv1⟩ := hvalc h (right_mem_Icc.2 hh.le)
  refine ⟨min (η₀ / 4) (min ε₀ ε₁), by positivity, fun c Φ' Ψ' V' W' ρ' R' u' η hm => ?_⟩
  have hpt : ∀ σ, ((a.shift c).shift σ).point = (q₀.1, q₀.2 + c + σ) := fun σ => rfl
  have hrep : ∀ {u' : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p},
      IsSideMember Φ Ψ u q₀ h (min (η₀ / 4) (min ε₀ ε₁)) c Tα Tβ x' y' Φ' Ψ' V' W' ρ' R' u' η →
      ∀ σ ∈ Icc 0 h, CR.rep η (q₀.1, q₀.2 + c + σ) ∈ closedBall v₀ δ₁ ∧
        stripForm u' (q₀.1, q₀.2 + c + σ) =
          Φ ((q₀.1, q₀.2 + σ), CR.rep η (q₀.1, q₀.2 + c + σ)) := fun {u' η} hm σ hσ => by
    have hq : ((q₀.1, q₀.2 + c + σ) : ℝ × ℝ) ∈ strip := ⟨hq₀.1, mem_univ _⟩
    obtain ⟨hW', hb⟩ := hin σ hσ _ ((hm.near σ hσ).trans_lt (by
      linarith [min_le_left (η₀ / 4) (min ε₀ ε₁)]))
    obtain ⟨-, hΨ'⟩ := hm.isSection.eq_inverse hm.chart hq
    rw [hm.inverse σ hσ] at hΨ'
    refine ⟨hΨ' ▸ hb, ?_⟩
    rw [← hΨ', (hc.right_inv _ hW').2]
  refine ⟨fun σ hσ => ?_, ?_, fun {v' η'} hm' => ?_⟩
  · obtain ⟨hb, hval⟩ := hrep hm σ hσ
    have hσ' : |σ| ≤ δ₁ := by rw [abs_of_nonneg hσ.1]; linarith [hσ.2]
    obtain ⟨-, hs, hd⟩ := hwin σ hσ' _ hb
    rw [hpt]
    refine ⟨by rw [hval]; exact hs, fun w hw => ?_⟩
    have hq : ((q₀.1, q₀.2 + c + σ) : ℝ × ℝ) ∈ strip := ⟨hq₀.1, mem_univ _⟩
    have hfr : ((a.shift c).shift σ).inFrame (Transverse.chartRep Φ' J (CR.rep η)) =
        fderiv ℝ (fun w => f (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀)
          (Φ ((q₀.1, q₀.2 + σ), w)))) (CR.rep η (q₀.1, q₀.2 + c + σ)) :=
      inFrame_chartRep_eq hm.chart
        (hm.chart.subset_source ⟨hq, hm.isSection.mem_ball _⟩)
        (by rw [hpt, hm.fibre σ hσ]; exact hs) (hm.fibre σ hσ)
    set D := fderiv ℝ (fun w => f (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀)
          (Φ ((q₀.1, q₀.2 + σ), w)))) (CR.rep η (q₀.1, q₀.2 + c + σ))
    rw [hfr]
    have hq' : ((q₀.1, q₀.2 + c) : ℝ × ℝ) ∈ strip := ⟨hq₀.1, mem_univ _⟩
    have b₁ : ‖CR.rep w (q₀.1, q₀.2 + c + σ)‖ ≤ (|C₀| + 1) * (|C| + 1) := by
      refine (hC₀ w _ hq).trans (mul_le_mul ((le_abs_self _).trans (by linarith)) ?_
        (norm_nonneg _) (by positivity))
      linarith [le_abs_self C]
    have b₂ : ‖CR.rep w (q₀.1, q₀.2 + c + σ) - CR.rep w (q₀.1, q₀.2 + c)‖ ≤
        e / 2 / ((‖ℓ‖ + 1) * (|C| + 1)) * (|C| + 1) :=
      (hmod w _ hq _ hq' (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hσ.1]
        exact max_lt hδ₂ (by linarith [hσ.2]))).trans
        (mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity))
    refine abs_apply_sub_apply_le (hd.trans (min_le_left _ _)) b₁ b₂ he₁e ?_
    rw [show (e : ℝ) / 2 / ((‖ℓ‖ + 1) * (|C| + 1)) * (|C| + 1) = e / 2 / (‖ℓ‖ + 1) by field_simp,
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  · have key : ∀ σ ∈ Icc 0 h, ∀ ε', (∀ z, dist z (stripForm u (q₀.1, q₀.2 + σ)) ≤ ε' →
        |f (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u q₀) z) - (a.shift σ).value u| ≤ h * e / 4) →
        min (η₀ / 4) (min ε₀ ε₁) ≤ ε' →
        |((a.shift c).shift σ).value u' - (a.shift σ).value u| ≤ h * e / 4 :=
      fun σ hσ ε' hv hle => hv _ ((hm.near σ hσ).trans hle)
    have k0 := key 0 (left_mem_Icc.2 hh.le) ε₀ hv0
      ((min_le_right _ _).trans (min_le_left _ _))
    have k1 := key h (right_mem_Icc.2 hh.le) ε₁ hv1
      ((min_le_right _ _).trans (min_le_right _ _))
    rw [show (a.shift c).shift 0 = a.shift c by simp [PointReading.shift]] at k0
    exact abs_slope_sub_le hh k0 k1 hsl.le
  · obtain ⟨hb, hval⟩ := hrep hm 0 (left_mem_Icc.2 hh.le)
    obtain ⟨hb', hval'⟩ := hrep hm' 0 (left_mem_Icc.2 hh.le)
    simp only [add_zero, Prod.mk.eta] at hb hb' hval hval'
    have := hlip _ hb _ hb'
    simp only [PointReading.value, PointReading.shift, a, map_sub, Pi.sub_apply] at this ⊢
    rw [hval, hval']
    exact this.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

end FarFloer.Signs

end
