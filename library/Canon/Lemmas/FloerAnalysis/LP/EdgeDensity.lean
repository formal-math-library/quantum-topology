/-
Density of smooth compactly supported maps near a boundary edge with a framed real condition.
-/
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.LP.ReflectionWeak

/-!
# Density near an edge

A map of the half plane `0 ≤ s` with weak partials in `L^p` and edge values fixed by an involution
`σ` is approximated, with both derivatives, by smooth compactly supported maps with edge values
fixed by `σ`: reflect, approximate on the plane, symmetrise.  A moving frame then gives the same
for a map of the strip cut off near the edge `s = 0`.

## Main results

* `FloerAnalysis.LP.exists_contDiff_tendsto_halfPlane`
* `FloerAnalysis.LP.exists_contDiff_tendsto_edge`
-/

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- A sequence converging to zero in `L^p`, symmetrised by a measure preserving map and a linear
map, still converges to zero. -/
theorem tendsto_eLpNorm_symmetrise (hp : 1 ≤ p) (c : V →L[ℝ] V) {f : ℕ → ℝ × ℝ → V}
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (h : Tendsto (fun n => eLpNorm (f n) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z : ℝ × ℝ => (1 / 2 : ℝ) • (f n z + c (f n (-z.1, z.2)))) p
      volume) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖(1 / 2 : ℝ)‖ₑ *
      ((1 + ENNReal.ofReal ‖c‖) * eLpNorm (f n) p volume)) atTop (𝓝 0) := by
    have hfin : 1 + ENNReal.ofReal ‖c‖ ≠ (⊤ : ℝ≥0∞) := by simp
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h (Or.inr hfin))
      (Or.inr (enorm_ne_top (x := (1 / 2 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => ?_
  have hfR := (hf n).comp_measurePreserving measurePreserving_negFst
  have hcf : AEStronglyMeasurable (fun z : ℝ × ℝ => c (f n (-z.1, z.2))) volume :=
    c.continuous.comp_aestronglyMeasurable hfR
  calc eLpNorm (fun z : ℝ × ℝ => (1 / 2 : ℝ) • (f n z + c (f n (-z.1, z.2)))) p volume
      = ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (f n + fun z : ℝ × ℝ => c (f n (-z.1, z.2))) p volume := by
        rw [← eLpNorm_const_smul]
        rfl
    _ ≤ ‖(1 / 2 : ℝ)‖ₑ * ((1 + ENNReal.ofReal ‖c‖) * eLpNorm (f n) p volume) := by
        gcongr
        rw [add_mul, one_mul]
        refine (eLpNorm_add_le (hf n) hcf hp).trans (add_le_add le_rfl ?_)
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (Eventually.of_forall fun z : ℝ × ℝ => c.le_opNorm (f n (-z.1, z.2))) p).trans (le_of_eq ?_)
        exact congrArg _ (eLpNorm_comp_measurePreserving (hf n) measurePreserving_negFst)

/-- A reflected map is invariant under its reflection, off the edge. -/
theorem reflectEdge_invariant {c : V →L[ℝ] V} (hc : ∀ x, c (c x) = x) (u : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    c (reflectEdge c u (-z.1, z.2)) = reflectEdge c u z := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [reflectEdge, h.not_ge, h.le]
  · simp [reflectEdge, h.le, h.not_ge, hc]

/-- The partial derivative of a symmetrised map. -/
theorem fderiv_symmetrise {b : ℝ × ℝ → V} (hb : Differentiable ℝ b) (σ : V →L[ℝ] V)
    (z v : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => (1 / 2 : ℝ) • (b z + σ (b (-z.1, z.2)))) z v =
      (1 / 2 : ℝ) • (fderiv ℝ b z v + σ (fderiv ℝ b (-z.1, z.2) (-v.1, v.2))) := by
  have hR : HasFDerivAt (fun z : ℝ × ℝ => ((-z.1, z.2) : ℝ × ℝ))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => (1 / 2 : ℝ) • (b z + σ (b (-z.1, z.2))))
      ((1 / 2 : ℝ) • (fderiv ℝ b z + σ.comp ((fderiv ℝ b (-z.1, z.2)).comp
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))))) z :=
    ((hb z).hasFDerivAt.add (σ.hasFDerivAt.comp z ((hb _).hasFDerivAt.comp z hR))).const_smul _
  rw [h1.fderiv]
  simp

variable [CompleteSpace V]

/-- **Density on the half plane.** A map of the half plane with weak partials in `L^p` and edge
values fixed by the involution `σ` is a limit, with both derivatives, of smooth compactly supported
maps with edge values fixed by `σ`. -/
theorem exists_contDiff_tendsto_halfPlane (hp : 1 ≤ p) (hp' : p ≠ (⊤ : ℝ≥0∞)) {σ : V →L[ℝ] V}
    (hσ : ∀ x, σ (σ x) = x) {u u₁ u₂ : ℝ × ℝ → V}
    (hu : ContinuousOn u (Ici (0 : ℝ) ×ˢ univ))
    (hu₀ : MemLp u p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₁ : MemLp u₁ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₂ : MemLp u₂ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (h₁ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (1, 0) u u₁)
    (h₂ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (0, 1) u u₂)
    (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    ∃ a : ℕ → ℝ × ℝ → V, (∀ n, ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n) ∧
        ∀ t, σ (a n (0, t)) = a n (0, t)) ∧
      Tendsto (fun n => eLpNorm (a n - u) p (volume.restrict (Ici (0 : ℝ) ×ˢ univ))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (1, 0)) - u₁) p
        (volume.restrict (Ici (0 : ℝ) ×ˢ univ))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (a n) x (0, 1)) - u₂) p
        (volume.restrict (Ici (0 : ℝ) ×ˢ univ))) atTop (𝓝 0) := by
  obtain ⟨hw₁, hw₂⟩ := hasWeakPartial_univ_reflectEdge hp hu hu₁ hu₂ h₁ h₂ hb
  have hH : (Ici (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)) = {z | 0 ≤ z.1} := by ext z; simp
  rw [hH] at hu₀ hu₁ hu₂ ⊢
  have hσn : ∀ x, (-σ) ((-σ) x) = x := fun x => by simp [hσ]
  obtain ⟨b, hb₀, t₀, t₁, t₂⟩ := exists_contDiff_tendsto_plane hp hp' (memLp_reflectEdge σ hu₀)
    (memLp_reflectEdge (-σ) hu₁) (memLp_reflectEdge σ hu₂) hw₁ hw₂
  have hbd : ∀ n, Differentiable ℝ (b n) := fun n => (hb₀ n).1.differentiable (by simp)
  have hdc : ∀ n (v : ℝ × ℝ), Continuous fun z => fderiv ℝ (b n) z v := fun n v =>
    ((hb₀ n).1.continuous_fderiv (by simp)).clm_apply continuous_const
  set a : ℕ → ℝ × ℝ → V := fun n z => (1 / 2 : ℝ) • (b n z + σ (b n (-z.1, z.2))) with ha
  have finish : ∀ (c : V →L[ℝ] V), (∀ x, c (c x) = x) →
      ∀ (A B : ℕ → ℝ × ℝ → V) (w : ℝ × ℝ → V),
      (∀ n z, A n z = (1 / 2 : ℝ) • (B n z + c (B n (-z.1, z.2)))) →
      (∀ n, AEStronglyMeasurable (B n - reflectEdge c w) volume) →
      Tendsto (fun n => eLpNorm (B n - reflectEdge c w) p volume) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (A n - w) p (volume.restrict {z : ℝ × ℝ | 0 ≤ z.1})) atTop
        (𝓝 0) := by
    intro c hc A B w hA hm h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_symmetrise hp c hm h) (fun n => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_fst),
      ae_restrict_of_ae ae_fst_ne_zero] with z hz hz0
    have hw : reflectEdge c w z = w z := if_pos hz
    simp only [Pi.sub_apply, hA, map_sub, reflectEdge_invariant hc w hz0, hw, smul_add, smul_sub]
    have : (1 / 2 : ℝ) • w z + (1 / 2 : ℝ) • w z = w z := by rw [← add_smul]; norm_num
    conv_lhs => rw [← this]
    abel
  refine ⟨a, fun n => ⟨?_, ?_, fun t => ?_⟩, ?_, ?_, ?_⟩
  · exact ((hb₀ n).1.add (σ.contDiff.comp
      ((hb₀ n).1.comp (contDiff_fst.neg.prodMk contDiff_snd)))).const_smul _
  · exact (((hb₀ n).2.add (((hb₀ n).2.comp_homeomorph
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))).comp_left (map_zero σ))).smul_left)
  · simp [ha, hσ, add_comm]
  · exact finish σ hσ a b u (fun n z => rfl)
      (fun n => (hb₀ n).1.continuous.aestronglyMeasurable.sub (memLp_reflectEdge σ hu₀).1) t₀
  · refine finish (-σ) hσn _ (fun n z => fderiv ℝ (b n) z (1, 0)) u₁ (fun n z => ?_)
      (fun n => (hdc n _).aestronglyMeasurable.sub (memLp_reflectEdge (-σ) hu₁).1) t₁
    rw [ha, fderiv_symmetrise (hbd n)]
    simp only [neg_apply, ← map_neg σ, ← map_neg (fderiv ℝ (b n) _), Prod.neg_mk, neg_zero]
  · refine finish σ hσ _ (fun n z => fderiv ℝ (b n) z (0, 1)) u₂ (fun n z => ?_)
      (fun n => (hdc n _).aestronglyMeasurable.sub (memLp_reflectEdge σ hu₂).1) t₂
    rw [ha, fderiv_symmetrise (hbd n)]
    simp

omit [CompleteSpace V] in
/-- Products of a bounded continuous operator field with a sequence converging to zero in `L^p`
converge to zero. -/
theorem tendsto_eLpNorm_clm_apply_add (hp : 1 ≤ p) {μ : Measure (ℝ × ℝ)} {A B : ℝ × ℝ → V →L[ℝ] V}
    {c : ℝ} (hA : Continuous A) (hB : Continuous B) (hAc : ∀ x, ‖A x‖ ≤ c) (hBc : ∀ x, ‖B x‖ ≤ c)
    {f g : ℕ → ℝ × ℝ → V} (hfm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hgm : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => A x (f n x) + B x (g n x)) p μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal c * eLpNorm (f n) p μ +
      ENNReal.ofReal c * eLpNorm (g n) p μ) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => ?_
  refine (eLpNorm_add_le
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hfm n)))
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk (hgm n))) hp).trans (add_le_add ?_ ?_)
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Eventually.of_forall fun x => (A x).le_of_opNorm_le (hAc x) _) p
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Eventually.of_forall fun x => (B x).le_of_opNorm_le (hBc x) _) p

omit [CompleteSpace V] in
/-- The derivative of a cutoff in `s` times a field in `t`, applied to a vector. -/
theorem fderiv_cutoff_field {θ : ℝ → ℝ} {L : ℝ → V →L[ℝ] V} (hθ : Differentiable ℝ θ)
    (hL : Differentiable ℝ L) (x v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => θ y.1 • L y.2) x v =
      θ x.1 • (v.2 • deriv L x.2) + (deriv θ x.1 * v.1) • L x.2 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => θ y.1)
      (deriv θ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hθ x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => L y.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv L x.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hL x.2).hasDerivAt.hasFDerivAt.comp x hasFDerivAt_snd
  rw [(h1.fun_smul h2).fderiv]
  simp

omit [CompleteSpace V] in
/-- A cutoff in `s` times a field in `t`, and its derivative, are bounded. -/
theorem norm_cutoff_field_le {θ : ℝ → ℝ} {L : ℝ → V →L[ℝ] V} {c b : ℝ}
    (hθd : Differentiable ℝ θ) (hLd : Differentiable ℝ L)
    (hθ : ∀ s, |θ s| ≤ c ∧ |deriv θ s| ≤ c) (hL : ∀ t, ‖L t‖ ≤ b ∧ ‖deriv L t‖ ≤ b)
    {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (x : ℝ × ℝ) :
    ‖θ x.1 • L x.2‖ ≤ 2 * (c * b) ∧ ‖fderiv ℝ (fun y : ℝ × ℝ => θ y.1 • L y.2) x v‖ ≤ 2 * (c * b) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hθ 0).1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hL 0).1
  have hcb : 0 ≤ c * b := mul_nonneg hc0 hb0
  constructor
  · rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul (hθ x.1).1 (hL x.2).1 (norm_nonneg _) hc0]
  · rw [fderiv_cutoff_field hθd hLd, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hθ x.1).1 (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans (hL x.2).2)
        (by positivity) hc0
      exact (norm_snd_le v).trans hv
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ?_ |>.trans (hθ x.1).2) (hL x.2).1
        (norm_nonneg _) hc0
      exact (norm_fst_le v).trans hv

variable [FiniteDimensional ℝ V]

/-- **Density near an edge.** For a map of the strip with weak partials in `L^p` and with edge
values at `s = 0` carried by the frame `N` to vectors fixed by `σ`, the map times a cutoff `χ`
supported in `s ≤ 3/4` is a limit, with both derivatives, of smooth compactly supported maps with
the same edge condition that vanish from `s = 9/10` on. -/
theorem exists_contDiff_tendsto_edge (hp : 1 ≤ p) (hp' : p ≠ (⊤ : ℝ≥0∞)) {σ : V →L[ℝ] V}
    (hσ : ∀ x, σ (σ x) = x) {N M : ℝ → V →L[ℝ] V} {b : ℝ} (hN : ContDiff ℝ ∞ N)
    (hM : ContDiff ℝ ∞ M) (hMN : ∀ t v, M t (N t v) = v) (hNM : ∀ t v, N t (M t v) = v)
    (hNb : ∀ t, ‖N t‖ ≤ b ∧ ‖deriv N t‖ ≤ b) (hMb : ∀ t, ‖M t‖ ≤ b ∧ ‖deriv M t‖ ≤ b)
    {χ : ℝ → ℝ} {c : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ s, 3 / 4 ≤ s → χ s = 0)
    (hχb : ∀ s, |χ s| ≤ c ∧ |deriv χ s| ≤ c) {u u₁ u₂ : ℝ × ℝ → V}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hu₀ : MemLp u p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hu₁ : MemLp u₁ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hu₂ : MemLp u₂ p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (h₁ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) u u₁)
    (h₂ : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) u u₂)
    (hb : ∀ t, σ (N t (u (0, t))) = N t (u (0, t))) :
    ∃ a : ℕ → ℝ × ℝ → V, (∀ n, ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n) ∧
        (∀ t, σ (N t (a n (0, t))) = N t (a n (0, t))) ∧
        ∀ x : ℝ × ℝ, 9 / 10 ≤ x.1 → a n x = 0) ∧
      Tendsto (fun n => eLpNorm (fun x => a n x - χ x.1 • u x) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (a n) x (1, 0) -
        (χ x.1 • u₁ x + deriv χ x.1 • u x)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (a n) x (0, 1) - χ x.1 • u₂ x) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set H : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ with hH
  have hmH : MeasurableSet H := measurableSet_Ici.prod .univ
  have hmS : MeasurableSet S := measurableSet_Icc.prod .univ
  have hSH : S ⊆ H := fun x hx => ⟨hx.1.1, hx.2⟩
  have hoff : ∀ x ∈ H \ S, 1 < x.1 := fun x hx => by
    by_contra h
    exact hx.2 ⟨⟨hx.1.1, not_lt.1 h⟩, mem_univ _⟩
  have hdχ : ∀ s, 3 / 4 < s → deriv χ s = 0 := fun s hs => by
    have he : χ =ᶠ[𝓝 s] fun _ => 0 := (eventually_gt_nhds hs).mono fun y hy => hχ0 y hy.le
    rw [he.deriv_eq, deriv_const]
  set Φ : ℝ × ℝ → V →L[ℝ] V := fun x => χ x.1 • N x.2 with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := (hχ.comp contDiff_fst).smul (hN.comp contDiff_snd)
  have hΦ0 : ∀ x : ℝ × ℝ, x ∉ {x : ℝ × ℝ | x.1 ≤ 3 / 4} → Φ x = 0 := fun x hx => by
    simp [hΦdef, hχ0 x.1 (not_le.1 hx).le]
  have hKU : {x : ℝ × ℝ | x.1 ≤ 3 / 4} ∩ interior H ⊆ interior S := fun x hx => by
    have h := hx.2
    rw [hH, interior_prod_eq, interior_Ici, interior_univ] at h
    rw [hS, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨⟨h.1, lt_of_le_of_lt hx.1 (by norm_num)⟩, mem_univ _⟩
  have hloc : LocallyIntegrable u (volume.restrict S) := hu₀.locallyIntegrable hp
  have hrule : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → V}, HasWeakPartial S v u g →
      HasWeakPartial H v (fun x => Φ x (u x)) (fun x => Φ x (g x) + fderiv ℝ Φ x v (u x)) :=
    fun hw => hasWeakPartial_clm_apply hmH hSH (isClosed_le continuous_fst continuous_const) hKU
      hΦ hΦ0 hloc hw
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hNd : Differentiable ℝ N := hN.differentiable (by simp)
  have hMd : Differentiable ℝ M := hM.differentiable (by simp)
  have hΦd0 : ∀ v, ∀ x ∈ H \ S, fderiv ℝ Φ x v = 0 := fun v x hx => by
    have h1 := hoff x hx
    rw [hΦdef, fderiv_cutoff_field hχd hNd, hχ0 x.1 (by linarith), hdχ x.1 (by linarith)]
    simp
  have hΦS : ∀ x ∈ H \ S, Φ x = 0 := fun x hx => hΦ0 x fun h => by
    have h' : x.1 ≤ 3 / 4 := h
    linarith [hoff x hx]
  have toH : ∀ w : ℝ × ℝ → V, (∀ x ∈ H \ S, w x = 0) → MemLp w p (volume.restrict S) →
      MemLp w p (volume.restrict H) := by
    intro w h0 hw
    rw [← memLp_indicator_iff_restrict hmH]
    rw [← memLp_indicator_iff_restrict hmS] at hw
    convert hw using 1
    funext x
    by_cases hxH : x ∈ H
    · by_cases hxS : x ∈ S
      · simp [hxH, hxS]
      · simp [hxH, hxS, h0 x ⟨hxH, hxS⟩]
    · simp [hxH, indicator_of_notMem (fun hxS : x ∈ S => hxH (hSH hxS))]
  have hbd : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ∀ x, ‖Φ x‖ ≤ 2 * (c * b) ∧
      ‖fderiv ℝ Φ x v‖ ≤ 2 * (c * b) := fun v hv x => norm_cutoff_field_le hχd hNd hχb hNb hv x
  have hmem : ∀ (A : ℝ × ℝ → V →L[ℝ] V), Continuous A → (∀ x, ‖A x‖ ≤ 2 * (c * b)) →
      ∀ w : ℝ × ℝ → V, MemLp w p (volume.restrict S) →
        MemLp (fun x => A x (w x)) p (volume.restrict S) := fun A hA hAb w hw =>
    MemLp.of_le_mul hw ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hw.1))
      (Eventually.of_forall fun x => (A x).le_of_opNorm_le (hAb x) _)
  have e1n : ‖((1, 0) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  have e2n : ‖((0, 1) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  have hdc : ∀ v : ℝ × ℝ, Continuous fun x => fderiv ℝ Φ x v := fun v =>
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv₀ : MemLp (fun x => Φ x (u x)) p (volume.restrict H) :=
    toH _ (fun x hx => by simp [hΦS x hx])
      (hmem Φ hΦ.continuous (fun x => (hbd _ e1n x).1) u hu₀)
  have hvd : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → V}, ‖v‖ ≤ 1 → MemLp g p (volume.restrict S) →
      MemLp (fun x => Φ x (g x) + fderiv ℝ Φ x v (u x)) p (volume.restrict H) := fun hv hg =>
    toH _ (fun x hx => by simp [hΦS x hx, hΦd0 _ x hx])
      ((hmem Φ hΦ.continuous (fun x => (hbd _ hv x).1) _ hg).add
        (hmem _ (hdc _) (fun x => (hbd _ hv x).2) u hu₀))
  have hvc : ContinuousOn (fun x => Φ x (u x)) H := by
    have hA : ContinuousOn (fun x => Φ x (u x)) S := hΦ.continuous.continuousOn.clm_apply hu
    have hB : ContinuousOn (fun x => Φ x (u x)) {x : ℝ × ℝ | 3 / 4 ≤ x.1} := by
      refine (continuousOn_const (c := (0 : V))).congr fun x hx => ?_
      simp [hΦdef, hχ0 x.1 hx]
    refine (hA.union_of_isClosed hB (isClosed_Icc.prod isClosed_univ)
      (isClosed_le continuous_const continuous_fst)).mono fun x hx => ?_
    rcases le_or_gt x.1 1 with h | h
    · exact Or.inl ⟨⟨hx.1, h⟩, mem_univ _⟩
    · exact Or.inr (show (3 : ℝ) / 4 ≤ x.1 by linarith)
  obtain ⟨a, ha, t₀, t₁, t₂⟩ := exists_contDiff_tendsto_halfPlane hp hp' hσ hvc hv₀ (hvd e1n hu₁)
    (hvd e2n hu₂) (hrule h₁) (hrule h₂) fun t => by simp [hΦdef, hb t]
  set θ : ℝ → ℝ := fun s => Real.smoothTransition (9 - 10 * s) with hθdef
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hθ1 : ∀ s, s ≤ 4 / 5 → θ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθ0 : ∀ s, 9 / 10 ≤ s → θ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθχ : ∀ s, χ s * θ s = χ s := fun s => by
    rcases le_or_gt s (4 / 5) with h | h
    · simp [hθ1 s h]
    · simp [hχ0 s (by linarith)]
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  obtain ⟨cθ, hcθ⟩ : ∃ cθ, ∀ s, |θ s| ≤ cθ ∧ |deriv θ s| ≤ cθ := by
    have hcs : HasCompactSupport (deriv θ) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (4 : ℝ) / 5) (b := 9 / 10)) fun s hs => ?_
      rcases not_and_or.1 hs with h | h
      · have he : θ =ᶠ[𝓝 s] fun _ => 1 :=
          (eventually_lt_nhds (not_le.1 h)).mono fun y hy => hθ1 y hy.le
        rw [he.deriv_eq, deriv_const]
      · have he : θ =ᶠ[𝓝 s] fun _ => 0 :=
          (eventually_gt_nhds (not_le.1 h)).mono fun y hy => hθ0 y hy.le
        rw [he.deriv_eq, deriv_const]
    obtain ⟨C, hC⟩ := (hθ.continuous_deriv (by simp)).bounded_above_of_compact_support hcs
    refine ⟨max C 1, fun s => ⟨?_, (hC s).trans (le_max_left _ _)⟩⟩
    rw [hθdef, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (le_max_right _ _)
  set Ψ : ℝ × ℝ → V →L[ℝ] V := fun x => θ x.1 • M x.2 with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := (hθ.comp contDiff_fst).smul (hM.comp contDiff_snd)
  have hΨΦ : ∀ x w, Ψ x (Φ x w) = χ x.1 • w := fun x w => by
    simp [hΨdef, hΦdef, smul_smul, hMN, hθχ]
  have hΨΦd : ∀ x v w, Ψ x (fderiv ℝ Φ x v w) + fderiv ℝ Ψ x v (Φ x w) =
      (deriv χ x.1 * v.1) • w := fun x v w => by
    have h1 : HasFDerivAt (fun y => Ψ y (Φ y w))
        ((Ψ x).comp ((fderiv ℝ Φ x).flip w) + (fderiv ℝ Ψ x).flip (Φ x w)) x := by
      have h := (hΨ.differentiable (by simp) x).hasFDerivAt.clm_apply
        ((hΦ.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const w x))
      simpa using h
    have h2 : HasFDerivAt (fun y => Ψ y (Φ y w))
        ((deriv χ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w) x := by
      simp only [hΨΦ]
      exact ((hχd x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst).smul_const w
    have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] V => L v) (h1.unique h2)
    simpa using h3
  have hΨb : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ∀ x, ‖Ψ x‖ ≤ 2 * (cθ * b) ∧
      ‖fderiv ℝ Ψ x v‖ ≤ 2 * (cθ * b) := fun v hv x => norm_cutoff_field_le hθd hMd hcθ hMb hv x
  have hΨdc : ∀ v : ℝ × ℝ, Continuous fun x => fderiv ℝ Ψ x v := fun v =>
    (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hrestr : ∀ {f : ℕ → ℝ × ℝ → V},
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict H)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (f n) p (volume.restrict S)) atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
      fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hSH le_rfl)
  have m₀ : ∀ n, AEStronglyMeasurable (a n - fun x => Φ x (u x)) (volume.restrict S) := fun n =>
    (ha n).1.continuous.aestronglyMeasurable.sub
      (hv₀.1.mono_measure (Measure.restrict_mono hSH le_rfl))
  refine ⟨fun n x => Ψ x (a n x), fun n => ⟨hΨ.clm_apply (ha n).1,
    (ha n).2.1.mono fun x hx h => hx (by simp [h]), fun t => ?_, fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · simp [hΨdef, map_smul, hNM, (ha n).2.2 t]
  · simp [hΨdef, hθ0 x.1 hx]
  · refine (tendsto_eLpNorm_clm_apply_add hp hΨ.continuous continuous_zero
      (fun x => (hΨb _ e1n x).1) (fun x => by simpa using (norm_nonneg _).trans (hΨb _ e1n x).1)
      m₀ m₀ (hrestr t₀) (hrestr t₀)).congr fun n => eLpNorm_congr_ae
        (Eventually.of_forall fun x => ?_)
    simp [hΨΦ]
  · refine (tendsto_eLpNorm_clm_apply_add hp hΨ.continuous (hΨdc (1, 0))
       (fun x => (hΨb _ e1n x).1) (fun x => (hΨb _ e1n x).2)
       (fun n => ((((ha n).1.continuous_fderiv (by simp)).clm_apply
         continuous_const).aestronglyMeasurable).sub
           ((hvd e1n hu₁).1.mono_measure (Measure.restrict_mono hSH le_rfl)))
       m₀ (hrestr t₁) (hrestr t₀)).congr fun n => eLpNorm_congr_ae
         (Eventually.of_forall fun x => ?_)
    have hd : fderiv ℝ (fun y => Ψ y (a n y)) x (1, 0) =
        Ψ x (fderiv ℝ (a n) x (1, 0)) + fderiv ℝ Ψ x (1, 0) (a n x) := by
      rw [fderiv_clm_apply (hΨ.differentiable (by simp) x) ((ha n).1.differentiable (by simp) x)]
      simp
    have he := hΨΦd x (1, 0) (u x)
    simp only [mul_one] at he
    simp only [hd, Pi.sub_apply, map_sub, map_add, hΨΦ]
    rw [eq_sub_of_add_eq he]
    abel
  · refine (tendsto_eLpNorm_clm_apply_add hp hΨ.continuous (hΨdc (0, 1))
       (fun x => (hΨb _ e2n x).1) (fun x => (hΨb _ e2n x).2)
       (fun n => ((((ha n).1.continuous_fderiv (by simp)).clm_apply
         continuous_const).aestronglyMeasurable).sub
           ((hvd e2n hu₂).1.mono_measure (Measure.restrict_mono hSH le_rfl)))
       m₀ (hrestr t₂) (hrestr t₀)).congr fun n => eLpNorm_congr_ae
         (Eventually.of_forall fun x => ?_)
    have hd : fderiv ℝ (fun y => Ψ y (a n y)) x (0, 1) =
        Ψ x (fderiv ℝ (a n) x (0, 1)) + fderiv ℝ Ψ x (0, 1) (a n x) := by
      rw [fderiv_clm_apply (hΨ.differentiable (by simp) x) ((ha n).1.differentiable (by simp) x)]
      simp
    have he := hΨΦd x (0, 1) (u x)
    simp only [mul_zero, zero_smul] at he
    simp only [hd, Pi.sub_apply, map_sub, map_add, hΨΦ]
    rw [eq_neg_of_add_eq_zero_left he]
    abel

end FloerAnalysis.LP
