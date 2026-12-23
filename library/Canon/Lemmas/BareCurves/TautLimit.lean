/-
Taut maps on a degeneration of Riemann surfaces have a limit.
-/
import Canon.Lemmas.BareCurves.Degeneration
import Canon.Lemmas.RiemannSurface.OpenMapping

/-!
# Limits of taut maps

Bounded taut maps on surfaces that degenerate to a surface `Y` have, along an ultrafilter, a limit
on `Y`.  Round each point a circle has a small image, and with it the disc inside; round a point
where the surfaces degenerate two circles have small images, and with them the annulus between them.

## Main results

* `BareCurves.IsTaut.norm_sub_le_image`: a small part in a chart.
* `BareCurves.IsDegeneration.exists_isLimit`: the limit.
-/

open Filter Function MeasureTheory Metric Set Topology
open RiemannSurfaceOpenMapping (isOpen_image_of_mdifferentiableOn_of_injOn)
open StableMappingClass.Moduli (ring isOpen_ring ne_zero_of_mem_ring convex_exp_preimage_ring)
open scoped Manifold

noncomputable section

namespace BareCurves

/-- A round annulus is connected. -/
theorem isPreconnected_ring {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : IsPreconnected (ring a b) := by
  rw [← image_preimage_eq_of_subset (f := Complex.exp) (s := ring a b) fun z hz => by
    rw [Complex.range_exp]
    exact ne_zero_of_mem_ring ha hz]
  exact (convex_exp_preimage_ring a b).isPreconnected.image _ Complex.continuous_exp.continuousOn

variable {V : Type*} [NormedAddCommGroup V]

section Taut

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] [MeasurableSpace D]
  {ħ : ℕ → ℝ} {η : ℕ → ℝ → ℝ} {C : ℝ} {μ : Measure D} {g : D → V} (hg : IsTaut ħ η C μ g)
  {φ : ℂ → D} {U : Set ℂ}

include hg

/-- A part of small mass of an embedded region is small when its edges are. -/
theorem IsTaut.norm_sub_le_image (hφ : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z)
    (hinj : InjOn φ U) {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O)
    (hK : IsCompact (closure O)) (hOU : closure O ⊆ U) {m : ℕ} {F : Fin m → Set ℂ}
    (hF : frontier O ⊆ ⋃ i, F i) {δ : ℝ} (hδ : 0 < δ)
    (hη : ∀ i, ∀ z ∈ F i, ∀ z' ∈ F i, ‖g (φ z) - g (φ z')‖ ≤ η m δ)
    (hμ : μ (φ '' O) ≤ ENNReal.ofReal (ħ m)) {z z' : ℂ} (hz : z ∈ O) (hz' : z' ∈ O) :
    ‖g (φ z) - g (φ z')‖ ≤ δ := by
  have hφc : ContinuousOn φ U := fun z hz => (hφ z hz).continuousAt.continuousWithinAt
  have hOU' : O ⊆ U := subset_closure.trans hOU
  have hopen : IsOpen (φ '' O) := isOpen_image_of_mdifferentiableOn_of_injOn hO
    (fun z hz => (hφ z (hOU' hz)).mdifferentiableWithinAt) (hinj.mono hOU')
  refine hg.norm_sub_le m δ hδ (φ '' O) hopen (hc.image φ (hφc.mono hOU')) (fun i => φ '' F i) ?_ ?_
    hμ _ (mem_image_of_mem φ hz) _ (mem_image_of_mem φ hz')
  · rw [hopen.frontier_eq]
    rintro x ⟨hx, hxO⟩
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure)
      (hK.image_of_continuousOn (hφc.mono hOU)).isClosed hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF (hO.frontier_eq.ge
      ⟨hw, fun h => hxO (mem_image_of_mem φ h)⟩))
    exact mem_iUnion.2 ⟨i, mem_image_of_mem φ hi⟩
  · rintro i _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact hη i w hw w' hw'

omit [RiemannSurface D] in
/-- In a wide annulus there is a circle with a small image. -/
theorem IsTaut.exists_circle_le [IsFiniteMeasure μ] {A : ℝ} (hμ : μ.real univ ≤ A) {r R ε : ℝ}
    (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) (h : |C| * A ≤ ε ^ 2 * Real.log (R / r))
    (hφ : ∀ z ∈ ring r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) (hinj : InjOn φ (ring r R)) :
    ∃ t ∈ Ioo r R, ∀ z z' : ℂ, ‖z‖ = t → ‖z'‖ = t → ‖g (φ z) - g (φ z')‖ ≤ ε := by
  obtain ⟨t, ht, hc⟩ := hg.exists_circle r R hr hrR φ hinj hφ
  refine ⟨t, ht, fun z z' hz hz' => ?_⟩
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have h1 : C * μ.real (φ '' ring r R) ≤ |C| * A :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono (subset_univ _)).trans hμ) (abs_nonneg C))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1
    (le_of_mul_le_mul_right ((hc z z' hz hz').trans (h1.trans h)) hlog)

end Taut

/-- Every point of a Riemann surface has a small coordinate disc. -/
theorem exists_disc {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] (y : Y)
    {B : Set Y} (hB : B ∈ 𝓝 y) : ∃ e : ℂ → Y, e 0 = y ∧ InjOn e (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z ∧ e z ∈ B := by
  set c := chartAt ℂ y
  have hy : c y ∈ c.target := c.map_source (mem_chart_source ℂ y)
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds hy)
    (c.symm.continuousAt hy (by rwa [c.left_inv (mem_chart_source ℂ y)])))
  have hmem : ∀ z ∈ ball (0 : ℂ) 2, c y + (ρ / 2 : ℝ) * z ∈ ball (c y) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hρ)]
    nlinarith
  refine ⟨fun z => c.symm (c y + (ρ / 2 : ℝ) * z), by simp [c], fun z hz w hw h => ?_,
    fun z hz => ⟨?_, (hρB (hmem z hz)).2⟩⟩
  · have h1 := c.symm.injOn (hρB (hmem z hz)).1 (hρB (hmem w hw)).1 h
    exact mul_left_cancel₀ (by exact_mod_cast (half_pos hρ).ne') (add_left_cancel h1)
  · exact (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) (hρB (hmem z hz)).1).comp z
      (DifferentiableAt.mdifferentiableAt (by fun_prop))

/-- Off finitely many points a surface is dense. -/
theorem dense_compl_finset {Y : Type*} [TopologicalSpace Y] [T1Space Y] [ChartedSpace ℂ Y]
    (Q : Finset Y) : Dense (↑Q : Set Y)ᶜ := by
  have (y : Y) : (𝓝[≠] y).NeBot := by
    rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
    intro h
    have h1 := (chartAt ℂ y).isOpen_image_of_subset_source h
      (singleton_subset_iff.2 (mem_chart_source ℂ y))
    rw [image_singleton] at h1
    exact not_isOpen_singleton _ h1
  exact compl_eq_univ_sdiff (↑Q : Set Y) ▸ dense_univ.sdiff_finset Q

variable {α : Type*} {l : Ultrafilter α} {D : α → Type} [∀ a, TopologicalSpace (D a)]
  [∀ a, ChartedSpace ℂ (D a)] {τ : ∀ a, D a → D a} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {σ : Y → Y} {Q : Finset Y} {ψ : ∀ a, Y → D a}
  [∀ a, MeasurableSpace (D a)] {μ : ∀ a, Measure (D a)}

/-- A compact set in a coordinate disc off `Q` is embedded, with small mass. -/
theorem IsDegeneration.eventually_disc {ħ : ℝ} {n : ℕ}
    (H : IsDegeneration (l : Filter α) τ σ Q μ ħ n ψ)
    {B : Set Y} (hB : ∀ K ⊆ B \ ↑Q, IsCompact K →
      ∀ᶠ a in (l : Filter α), μ a (ψ a '' K) ≤ ENNReal.ofReal ħ) {e : ℂ → Y} {S : Set ℂ}
    (hS : IsCompact S) (he : ∀ z ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) (hei : InjOn e S)
    (heB : ∀ z ∈ S, e z ∈ B \ ↑Q) :
    ∀ᶠ a in (l : Filter α), (∀ z ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a ∘ e) z) ∧
      InjOn (ψ a ∘ e) S ∧ μ a ((ψ a ∘ e) '' S) ≤ ENNReal.ofReal ħ := by
  have hK : IsCompact (e '' S) :=
    hS.image_of_continuousOn fun z hz => (he z hz).continuousAt.continuousWithinAt
  filter_upwards [hB _ (image_subset_iff.2 heB) hK, H.eventually_embedding (e '' S)ᶜ
    hK.isClosed.isOpen_compl fun q hq hm => by
      obtain ⟨z, hz, rfl⟩ := hm
      exact (heB z hz).2 hq] with a ha ⟨O, _, hO, hinj, hψ⟩
  rw [compl_compl] at hO
  exact ⟨fun z hz => (hψ _ (hO (mem_image_of_mem e hz))).1.comp z (he z hz),
    hinj.comp hei fun z hz => hO (mem_image_of_mem e hz), image_comp (ψ a) e S ▸ ha⟩

variable [∀ a, RiemannSurface (D a)] [∀ a, IsFiniteMeasure (μ a)] {ħ : ℕ → ℝ} {η : ℕ → ℝ → ℝ}
  {C A : ℝ} {n : ℕ} {g : ∀ a, D a → V}

/-- **The maps are equicontinuous** off `Q`, and they oscillate little round each point of `Q`. -/
theorem IsDegeneration.exists_nhds (hn : 2 ≤ n)
    (H : IsDegeneration (l : Filter α) τ σ Q μ (ħ n) n ψ) (hη : ∀ m δ, 0 < δ → 0 < η m δ)
    (hμ : ∀ a, (μ a).real univ ≤ A) (hg : ∀ a, IsTaut ħ η C (μ a) (g a)) (y : Y) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N ∈ 𝓝 y, ∀ K ⊆ N \ ↑Q, IsCompact K →
      ∀ᶠ a in (l : Filter α), ∀ z ∈ K, ∀ z' ∈ K, ‖g a (ψ a z) - g a (ψ a z')‖ ≤ δ := by
  obtain ⟨B, hB, hμB⟩ := H.exists_measure_le y
  obtain ⟨e, rfl, hei, he⟩ := exists_disc y (inter_mem hB
    ((Q.finite_toSet.subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds (by simp)))
  have hε := hη n δ hδ
  set ε := η n δ
  -- the ratio of the radii
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ, 1 < ρ ∧ |C| * A ≤ ε ^ 2 * Real.log ρ := by
    refine ⟨Real.exp (|(|C| * A / ε ^ 2)| + 1), Real.one_lt_exp_iff.2 (by positivity), ?_⟩
    rw [Real.log_exp, ← div_le_iff₀' (by positivity)]
    exact (le_abs_self _).trans (by linarith)
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hρ1 : 1 / ρ < 1 := (div_lt_one hρ0).2 hρ
  have hN : e '' ball 0 (1 / ρ) ∈ 𝓝 (e 0) := by
    have hsub : ball (0 : ℂ) (1 / ρ) ⊆ ball 0 2 := ball_subset_ball (by linarith)
    exact (isOpen_image_of_mdifferentiableOn_of_injOn isOpen_ball
      (fun z hz => (he z (hsub hz)).1.mdifferentiableWithinAt) (hei.mono hsub)).mem_nhds
        ⟨0, mem_ball_self (by positivity), rfl⟩
  have h12 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  refine ⟨_, hN, fun K hK hKc => ?_⟩
  by_cases hQ : e 0 ∈ Q
  · obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1
      ((he 0 (by simp)).1.continuousAt (hKc.isClosed.isOpen_compl.mem_nhds fun h => (hK h).2 hQ))
    set R := min r 1
    have hR : 0 < R := lt_min hr one_pos
    have hRρ : R / ρ < R := div_lt_self hR hρ
    have hS : closedBall (0 : ℂ) 1 \ ball 0 (R / ρ) ⊆ ball 0 2 := sdiff_subset.trans h12
    have hmem : ∀ {z : ℂ}, R / ρ ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 \ ball 0 (R / ρ) :=
      fun h h' => ⟨mem_closedBall_zero_iff.2 h', fun hm => (mem_ball_zero_iff.1 hm).not_ge h⟩
    have hr1 : ring (1 / ρ) 1 ⊆ closedBall 0 1 \ ball 0 (R / ρ) := fun z hz => hmem
      ((div_le_div_of_nonneg_right (min_le_right r 1) hρ0.le).trans hz.1.le) hz.2.le
    have hr2 : ring (R / ρ) R ⊆ closedBall 0 1 \ ball 0 (R / ρ) := fun z hz => hmem hz.1.le
      (hz.2.le.trans (min_le_right r 1))
    filter_upwards [H.eventually_disc hμB ((isCompact_closedBall 0 1).diff isOpen_ball)
      (fun z hz => (he z (hS hz)).1) (hei.mono hS) fun z hz => ⟨(he z (hS hz)).2.1, fun hm =>
        (he z (hS hz)).2.2 ⟨hm, fun h => hz.2 (hei (hS hz) (by simp) h ▸ mem_ball_self
          (by positivity))⟩⟩] with a ⟨hφ, hinj, hm⟩ z hz z' hz'
    obtain ⟨t₁, ht₁, hc₁⟩ := (hg a).exists_circle_le (hμ a) (by positivity) hρ1 hε
      (by rwa [one_div_one_div]) (fun z hz => hφ z (hr1 hz)) (hinj.mono hr1)
    obtain ⟨t₂, ht₂, hc₂⟩ := (hg a).exists_circle_le (hμ a) (by positivity) hRρ hε
      (by rwa [div_div_cancel₀ hR.ne']) (fun z hz => hφ z (hr2 hz)) (hinj.mono hr2)
    have hcl : closure (ring t₂ t₁) ⊆ {z | t₂ ≤ ‖z‖ ∧ ‖z‖ ≤ t₁} :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hcS : closure (ring t₂ t₁) ⊆ closedBall 0 1 \ ball 0 (R / ρ) := fun z hz =>
      hmem (ht₂.1.le.trans (hcl hz).1) ((hcl hz).2.trans ht₁.2.le)
    have hKr : ∀ z ∈ K, ∃ w ∈ ring t₂ t₁, e w = z := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (hK hz).1
      refine ⟨w, ⟨ht₂.2.trans_le (not_lt.1 fun h => hrK (mem_ball_zero_iff.2
        (h.trans_le (min_le_left r 1))) hz), (mem_ball_zero_iff.1 hw).trans ht₁.1⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKr z hz
    obtain ⟨w', hw', rfl⟩ := hKr z' hz'
    refine (hg a).norm_sub_le_image hφ hinj (isOpen_ring _ _)
      (isPreconnected_ring ((by positivity : (0 : ℝ) ≤ R / ρ).trans ht₂.1.le) t₁)
      (((isCompact_closedBall 0 1).diff isOpen_ball).of_isClosed_subset isClosed_closure hcS) hcS
      (F := fun i : Fin n => sphere 0 (if (i : ℕ) = 0 then t₁ else t₂)) (fun z hz => ?_) hδ
      (fun i z hz z' hz' => ?_) ((measure_mono (image_mono (subset_closure.trans hcS))).trans hm)
      hw hw'
    · rw [(isOpen_ring _ _).frontier_eq] at hz
      obtain h | h := (hcl hz.1).2.eq_or_lt
      · exact mem_iUnion.2 ⟨⟨0, by omega⟩, by simpa using h⟩
      · exact mem_iUnion.2 ⟨⟨1, by omega⟩, by simpa using
          ((hcl hz.1).1.antisymm (not_lt.1 fun h' => hz.2 ⟨h', h⟩)).symm⟩
    · rw [mem_sphere_zero_iff_norm] at hz hz'
      split_ifs at hz hz'
      exacts [hc₁ z z' hz hz', hc₂ z z' hz hz']
  · filter_upwards [H.eventually_disc hμB (isCompact_closedBall 0 1) (fun z hz => (he z (h12 hz)).1)
      (hei.mono h12) fun z hz => ⟨(he z (h12 hz)).2.1, fun hm => (he z (h12 hz)).2.2
        ⟨hm, fun h => hQ (h ▸ hm)⟩⟩] with a ⟨hφ, hinj, hm⟩ z hz z' hz'
    obtain ⟨w, hw, rfl⟩ := (hK hz).1
    obtain ⟨w', hw', rfl⟩ := (hK hz').1
    have hring : ring (1 / ρ) 1 ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
    obtain ⟨t, ht, hc⟩ := (hg a).exists_circle_le (hμ a) (by positivity) hρ1 hε
      (by rwa [one_div_one_div]) (fun z hz => hφ z (hring hz)) (hinj.mono hring)
    have hcl : closure (ball (0 : ℂ) t) ⊆ closedBall 0 1 :=
      closure_ball_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le)
    exact (hg a).norm_sub_le_image hφ hinj isOpen_ball (convex_ball 0 t).isPreconnected
      ((isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hcl) hcl
      (F := fun _ => sphere 0 t)
      (fun z hz => mem_iUnion.2 ⟨⟨0, by omega⟩, frontier_ball_subset_sphere hz⟩) hδ
      (fun _ z hz z' hz' => hc z z' (mem_sphere_zero_iff_norm.1 hz)
        (mem_sphere_zero_iff_norm.1 hz'))
      ((measure_mono (image_mono (subset_closure.trans hcl))).trans hm)
      (ball_subset_ball ht.1.le hw) (ball_subset_ball ht.1.le hw')

/-- Taut maps on a degeneration, with values that have limits off `Q`, have a **continuous** limit,
and tend to it uniformly on compact sets off `Q`. -/
theorem IsDegeneration.exists_continuous [CompleteSpace V] (hn : 2 ≤ n)
    (H : IsDegeneration (l : Filter α) τ σ Q μ (ħ n) n ψ) (hη : ∀ m δ, 0 < δ → 0 < η m δ)
    (hμ : ∀ a, (μ a).real univ ≤ A) (hg : ∀ a, IsTaut ħ η C (μ a) (g a)) {h₀ : Y → V}
    (hh₀ : ∀ y, Tendsto (fun a => g a (ψ a y)) l (𝓝 (h₀ y))) :
    ∃ h : Y → V, Continuous h ∧ (∀ y ∉ Q, h y = h₀ y) ∧ ∀ K, IsCompact K → (∀ y ∈ K, y ∉ Q) →
      ∀ δ > 0, ∀ᶠ a in (l : Filter α), ∀ y ∈ K, ‖g a (ψ a y) - h y‖ ≤ δ := by
  have hosc : ∀ y δ, 0 < δ → ∃ N ∈ 𝓝 y, ∀ z ∈ N \ ↑Q, ∀ z' ∈ N \ ↑Q, ‖h₀ z - h₀ z'‖ ≤ δ := by
    intro y δ hδ
    obtain ⟨N, hN, hNδ⟩ := H.exists_nhds hn hη hμ hg y hδ
    refine ⟨N, hN, fun z hz z' hz' => le_of_tendsto ((hh₀ z).sub (hh₀ z')).norm ?_⟩
    filter_upwards [hNδ {z, z'} (insert_subset hz (singleton_subset_iff.2 hz'))
      (toFinite _).isCompact] with a ha
    exact ha z (by simp) z' (by simp)
  have hd := dense_compl_finset Q
  have hlim : ∀ y, ∃ v, Tendsto h₀ (𝓝[(↑Q)ᶜ] y) (𝓝 v) := fun y => by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hd y)
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨N, hN, hNε⟩ := hosc y (ε / 2) (half_pos hε)
    refine ⟨h₀ '' (N \ ↑Q), image_mem_map (sdiff_mem_nhdsWithin_compl hN _), ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    exact (dist_eq_norm _ _).trans_lt ((hNε z hz z' hz').trans_lt (half_lt_self hε))
  have heq : ∀ y ∉ Q, extendFrom (↑Q)ᶜ h₀ y = h₀ y := extendFrom_extends fun y hy => by
    obtain ⟨v, hv⟩ := hlim y
    rwa [tendsto_nhds_unique (hv.mono_left (pure_le_nhdsWithin hy)) (tendsto_pure_nhds h₀ y)] at hv
  refine ⟨_, continuous_extendFrom hd hlim, heq, fun K hK hKQ δ hδ => ?_⟩
  refine hK.induction_on (p := fun S => ∀ᶠ a in (l : Filter α), ∀ y ∈ S,
      ‖g a (ψ a y) - extendFrom (↑Q)ᶜ h₀ y‖ ≤ δ) (by simp)
    (fun S T hST hT => hT.mono fun a ha y hy => ha y (hST hy))
    (fun S T hS hT => (hS.and hT).mono fun a ha y hy => hy.elim (ha.1 y) (ha.2 y)) fun y hy => ?_
  have := ChartedSpace.locallyCompactSpace ℂ Y
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨N, hN, hNδ⟩ := H.exists_nhds hn hη hμ hg y hδ3
  obtain ⟨N', hN', hNδ'⟩ := hosc y (δ / 3) hδ3
  obtain ⟨S, hS, hSN, hSc⟩ := local_compact_nhds (inter_mem (inter_mem hN hN')
    (Q.finite_toSet.isClosed.isOpen_compl.mem_nhds (hKQ y hy)))
  refine ⟨S, mem_nhdsWithin_of_mem_nhds hS, ?_⟩
  filter_upwards [hNδ S (fun z hz => ⟨(hSN hz).1.1, (hSN hz).2⟩) hSc,
    (hh₀ y).eventually (closedBall_mem_nhds _ hδ3)] with a h1 h2 z hz
  rw [heq z (hSN hz).2]
  have h3 := hNδ' y ⟨mem_of_mem_nhds hN', hKQ y hy⟩ z ⟨(hSN hz).1.2, (hSN hz).2⟩
  have h4 := h1 z hz y (mem_of_mem_nhds hS)
  rw [dist_eq_norm] at h2
  calc ‖g a (ψ a z) - h₀ z‖ = ‖(g a (ψ a z) - g a (ψ a y)) + (g a (ψ a y) - h₀ y) +
        (h₀ y - h₀ z)‖ := by congr 1; abel
    _ ≤ δ / 3 + δ / 3 + δ / 3 := norm_add₃_le.trans (by gcongr)
    _ = δ := by ring

/-- **Bounded taut maps** on surfaces that degenerate have a limit. -/
theorem IsDegeneration.exists_isLimit [CompactSpace Y] [ProperSpace V] (hn : 2 ≤ n)
    (H : IsDegeneration (l : Filter α) τ σ Q μ (ħ n) n ψ)
    (hη : ∀ m δ, 0 < δ → 0 < η m δ) (hμ : ∀ a, (μ a).real univ ≤ A)
    (hg : ∀ a, IsTaut ħ η C (μ a) (g a)) (hgτ : ∀ a x, g a (τ a x) = g a x) {B : ℝ}
    (hB : ∀ a x, ‖g a x‖ ≤ B) : ∃ h : Y → V, IsLimit (l : Filter α) τ g σ Q h ψ := by
  have hex (y : Y) : ∃ v, Tendsto (fun a => g a (ψ a y)) l (𝓝 v) := by
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : V) B).ultrafilter_le_nhds
      (l.map fun a => g a (ψ a y)) (tendsto_principal.2 (Eventually.of_forall fun a =>
        mem_closedBall_zero_iff.2 (hB a _)))
    exact ⟨v, hv⟩
  choose h₀ hh₀ using hex
  obtain ⟨h, hc, heq, hu⟩ := H.exists_continuous hn hη hμ hg hh₀
  refine ⟨h, H.isRealStructure, H.mem_iff, hc, fun y => ?_, H.eventually_embedding,
    fun W hW hQW δ hδ => ?_⟩
  · refine congrFun (Continuous.ext_on (dense_compl_finset Q) (f := h ∘ σ)
      (hc.comp H.isRealStructure.continuous) hc fun y hy => ?_) y
    have hσ := fun hm => hy ((H.mem_iff y).1 hm)
    rw [comp_apply, heq y hy, heq _ hσ]
    refine tendsto_nhds_unique_of_eventuallyEq (hh₀ (σ y)) (hh₀ y) ?_
    filter_upwards [H.eventually_embedding {y}ᶜ isOpen_compl_singleton fun q hq h => hy (h ▸ hq)]
      with a ⟨O, _, hO, _, hψ⟩
    rw [(hψ y (hO (by simp))).2, hgτ]
  · set ε := min (δ / 3) (η n (δ / 3) / 4)
    have hδ3 : 0 < δ / 3 := by positivity
    have hε : 0 < ε := lt_min hδ3 (div_pos (hη n _ hδ3) four_pos)
    have hε3 : ε ≤ δ / 3 := min_le_left _ _
    have hε4 : ε ≤ η n (δ / 3) / 4 := min_le_right _ _
    obtain ⟨K, hK, hKQ, hcell⟩ := H.exists_cells (fun q => W ∩ h ⁻¹' closedBall (h q) ε) fun q hq =>
      inter_mem (hW.mem_nhds (hQW hq)) (hc.continuousAt (closedBall_mem_nhds _ hε))
    filter_upwards [hcell, hu K hK (fun y hy hq => hKQ y hq hy) ε hε,
      hu Wᶜ hW.isClosed_compl.isCompact (fun y hy hq => hy (hQW hq)) δ hδ] with a hx hKε hWδ
    refine ⟨hWδ, fun x hxW => ?_⟩
    obtain ⟨z, hz, rfl⟩ | ⟨O, hO, hOc, hxO, hμO, ⟨x', hx'⟩, A, -, hAn, hfr⟩ := hx x
    · exact ⟨z, not_not.1 fun h => hxW ⟨z, h, rfl⟩, (hKε z hz).trans (hε3.trans (by linarith))⟩
    have hKq : ∀ q, ∀ z ∈ K ∩ (W ∩ h ⁻¹' closedBall (h q) ε), ‖g a (ψ a z) - h q‖ ≤ ε + ε :=
      fun q z hz => (norm_sub_le_norm_sub_add_norm_sub _ (h z) _).trans
        (add_le_add (hKε z hz.1) (mem_closedBall_iff_norm.1 hz.2.2))
    obtain ⟨i⟩ : Nonempty (A ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa)
    have hOδ := (hg a).norm_sub_le n (δ / 3) hδ3 O hO hOc
      (fun k => {p | ∃ q : A, i q = k ∧ p ∈ ψ a '' (K ∩ (W ∩ h ⁻¹' closedBall (h q) ε))})
      (fun p hp => by
        obtain ⟨q, hq, hp⟩ := hfr p hp
        exact mem_iUnion.2 ⟨i ⟨q, hq⟩, ⟨q, hq⟩, rfl, hp⟩)
      (fun k => by
        rintro _ ⟨q, rfl, z, hz, rfl⟩ _ ⟨q', hq, z', hz', rfl⟩
        obtain rfl := i.injective hq
        have h1 := hKq _ z' hz'
        rw [norm_sub_rev] at h1
        refine (norm_sub_le_norm_sub_add_norm_sub _ (h q') _).trans ?_
        linarith [hKq _ z hz]) hμO
    obtain ⟨q, _, z, hz, rfl⟩ := hfr x' hx'
    have h1 : ‖g a x - g a (ψ a z)‖ ≤ δ / 3 := closure_minimal (t := {p | ‖g a x - g a p‖ ≤ δ / 3})
      (hOδ x hxO) (isClosed_le (continuous_const.sub (hg a).continuous).norm continuous_const) hx'.1
    refine ⟨z, hz.2.1, (norm_sub_le_norm_sub_add_norm_sub _ (g a (ψ a z)) _).trans ?_⟩
    linarith [hKε z hz.1]

end BareCurves

end
