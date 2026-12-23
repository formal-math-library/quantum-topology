/-
Means over the sheets of bare maps.
-/
import Canon.Lemmas.BareCurves.Exact.Composition
import Canon.Lemmas.BareCurves.Exact.SmoothLink

/-!
# Means over the sheets of bare maps

The mean of a function over the points that are linked to `p`, as far as these are not few.

## Main definition

* `BareCurves.Sheets.sheetMean`: the mean.

## Main results

* `BareCurves.Sheets.sheetMean_eq_of_isPreconnected`: it is constant on connected sets if no point
  is half linked to one of their points.
* `BareCurves.Sheets.contMDiff_sheetMean`, `BareCurves.Sheets.tendsto_sheetMean`: it depends
  smoothly on the point and continuously on the map.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

/-- The function that is `0` up to `c / 4` and `1` from `c / 2` on. -/
def step (c x : ℝ) : ℝ := 1 - cutoff (x / c)

theorem contDiff_step (c : ℝ) : ContDiff ℝ ∞ (step c) :=
  contDiff_const.sub (contDiff_cutoff.comp (contDiff_id.div_const c))

theorem step_mem_Icc (c x : ℝ) : step c x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (cutoff_le_one _), sub_le_self _ (cutoff_nonneg _)⟩

theorem step_eq_zero {c x : ℝ} (hc : 0 < c) (h : x ≤ c / 4) : step c x = 0 := by
  rw [step, cutoff_eq_one, sub_self]
  rw [div_le_iff₀ hc]
  linarith

theorem step_eq_one {c x : ℝ} (hc : 0 < c) (h : c / 2 ≤ x) : step c x = 1 := by
  rw [step, cutoff_eq_zero, sub_zero]
  rw [le_div_iff₀ hc]
  linarith

/-- The inverse of `x`, as far as `x` is not small. -/
def inverse (c x : ℝ) : ℝ := step c x / x

theorem contDiff_inverse {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (inverse c) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < c / 4)] with y hy
    rw [inverse, step_eq_zero hc (le_of_lt hy), zero_div]
  · exact (contDiff_step c).contDiffAt.div contDiffAt_id hx

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The integral of `f` over the points that are linked to `p`. -/
def linkedIntegral (a κ : X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) (n : ℕ) (c t : ℝ)
    (v : BareMap L) (f : v.carrier → ℝ) (p : v.carrier) : ℝ :=
  ∫ z, step c (link a κ μ (n + 1) t v p z) * f z ∂μ t v

/-- **The mean** of `f` over the sheet of `p`, with the weight `ζ`. -/
def sheetMean (a κ ζ : X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) (n : ℕ) (c t : ℝ)
    (v : BareMap L) (f : v.carrier → ℝ) (p : v.carrier) : ℝ :=
  linkedIntegral a κ μ n c t v (fun z => ζ (v.toFun z) * f z) p *
    inverse c (linkedIntegral a κ μ n c t v (ζ ∘ v.toFun) p)

variable {a κ ζ : X → ℝ} {μ : ℝ → ∀ v : BareMap L, Measure v.carrier} {n : ℕ} {c t : ℝ}

/-- Means are not larger than the function. -/
theorem abs_sheetMean_le {v : BareMap L} [IsFiniteMeasure (μ t v)] (hζ : Continuous ζ)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hl : Continuous fun x : v.carrier × v.carrier =>
      link a κ μ (n + 1) t v x.1 x.2) {f : v.carrier → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B)
    (p : v.carrier) : |sheetMean a κ ζ μ n c t v f p| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf p)
  have h0 (z : v.carrier) : 0 ≤ step c (link a κ μ (n + 1) t v p z) * ζ (v.toFun z) :=
    mul_nonneg (step_mem_Icc _ _).1 (hζ0 _)
  have h1 : Continuous fun z => step c (link a κ μ (n + 1) t v p z) * ζ (v.toFun z) :=
    ((contDiff_step c).continuous.comp (hl.comp (.prodMk_right p))).mul
      (hζ.comp v.continuous_toFun)
  set I := linkedIntegral a κ μ n c t v (ζ ∘ v.toFun) p with hI
  have hI0 : 0 ≤ I := integral_nonneg h0
  have h2 : |linkedIntegral a κ μ n c t v (fun z => ζ (v.toFun z) * f z) p| ≤ B * I := by
    rw [hI, linkedIntegral, linkedIntegral, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun z => step c (link a κ μ (n + 1) t v p z) *
      (ζ (v.toFun z) * f z)) ((h1.const_mul B).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (.of_forall fun z => ?_)
    rw [← mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (h0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf z) (h0 z)
  rw [sheetMean, abs_mul, ← hI]
  refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_right hB ?_
  have h3 := step_mem_Icc c I
  rcases hI0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact zero_le_one
  · rw [inverse, abs_div, abs_of_nonneg h3.1, abs_of_pos h, mul_div_cancel₀ _ h.ne']
    exact h3.2

/-- **Means are constant** on connected sets if no point is half linked to one of them. -/
theorem sheetMean_eq_of_isPreconnected {v : BareMap L} (hc : 0 < c)
    (hl : Continuous fun x : v.carrier × v.carrier => link a κ μ (n + 1) t v x.1 x.2)
    {C : Set v.carrier} (hC : IsPreconnected C)
    (h : ∀ p ∈ C, ∀ z, ζ (v.toFun z) ≠ 0 → link a κ μ (n + 1) t v p z ∉ Icc (c / 4) (c / 2))
    (f : v.carrier → ℝ) {p q : v.carrier} (hp : p ∈ C) (hq : q ∈ C) :
    sheetMean a κ ζ μ n c t v f p = sheetMean a κ ζ μ n c t v f q := by
  have h1 (z : v.carrier) (hz : ζ (v.toFun z) ≠ 0) :
      step c (link a κ μ (n + 1) t v p z) = step c (link a κ μ (n + 1) t v q z) := by
    have h2 : IsPreconnected ((fun p => link a κ μ (n + 1) t v p z) '' C) :=
      hC.image _ (hl.comp (.prodMk_left z)).continuousOn
    have h3 (x : ℝ) (hx : x ∈ (fun p => link a κ μ (n + 1) t v p z) '' C) :
        x ∉ Icc (c / 4) (c / 2) := by
      obtain ⟨p, hp, rfl⟩ := hx
      exact h p hp z hz
    have h4 := mem_image_of_mem (fun p => link a κ μ (n + 1) t v p z) hp
    have h5 := mem_image_of_mem (fun p => link a κ μ (n + 1) t v p z) hq
    have h6 {x y : ℝ} (hx : x ∈ (fun p => link a κ μ (n + 1) t v p z) '' C)
        (hy : y ∈ (fun p => link a κ μ (n + 1) t v p z) '' C) (h : x ≤ c / 4) : y ≤ c / 4 := by
      by_contra! hy'
      exact h3 _ (h2.ordConnected.out hx hy ⟨h, hy'.le⟩) ⟨le_rfl, by linarith⟩
    by_cases h7 : link a κ μ (n + 1) t v p z ≤ c / 4
    · rw [step_eq_zero hc h7, step_eq_zero hc (h6 h4 h5 h7)]
    · have h8 {x : ℝ} (hx : x ∈ (fun p => link a κ μ (n + 1) t v p z) '' C)
          (hx' : ¬x ≤ c / 4) : c / 2 ≤ x := by
        by_contra! h9
        exact h3 x hx ⟨(not_le.1 hx').le, h9.le⟩
      rw [step_eq_one hc (h8 h4 h7), step_eq_one hc (h8 h5 fun h9 => h7 (h6 h5 h4 h9))]
  have h2 (f : v.carrier → ℝ) (hf : ∀ z, f z ≠ 0 → ζ (v.toFun z) ≠ 0) :
      linkedIntegral a κ μ n c t v f p = linkedIntegral a κ μ n c t v f q :=
    integral_congr_ae (.of_forall fun z => by
      by_cases hz : f z = 0
      · simp only [hz, mul_zero]
      · simp only [h1 z (hf z hz)])
  rw [sheetMean, sheetMean, h2 _ fun z => left_ne_zero_of_mul, h2 (ζ ∘ v.toFun) fun z => id]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  (ha : IsWeight a κ)
  (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun))
  (hμ : HasLimits σ J μ)

include ha hwin hμ

/-- Integrals over linked points depend smoothly on the point. -/
theorem contMDiff_linkedIntegral (n : ℕ) (c t : ℝ) {v : BareMap L} {f : v.carrier → ℝ}
    (hf : Continuous f) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (linkedIntegral a κ μ n c t v f) := by
  have := hμ.1 t v
  obtain ⟨G, hG, hG'⟩ := exists_contMDiff_link ha hwin hμ n t v
  let β : C(ℝ, ℝ) := ⟨step c, (contDiff_step c).continuous⟩
  have h (g : C(v.carrier, ℝ)) : Integrable (fun z => g z * f z) (μ t v) :=
    (g.continuous.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let T : C(v.carrier, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    ⟨⟨fun g => ∫ z, g z * f z ∂μ t v, fun g g' => by
      simp only [ContinuousMap.add_apply, add_mul]
      exact integral_add (h g) (h g')⟩, fun x g => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact integral_const_mul x _⟩ (B * (μ t v).real univ) fun g =>
        (norm_integral_le_of_norm_le_const (C := ‖g‖ * B) (.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul (g.norm_coe_le_norm z) (hB z (mem_univ z)) (norm_nonneg _)
            (norm_nonneg _))).trans_eq (by ring)
  have h1 : linkedIntegral a κ μ n c t v f = fun p => T (β.comp (G p)) := funext fun p => by
    show _ = ∫ z, step c (G p z) * f z ∂μ t v
    simp only [hG']
    rfl
  rw [h1]
  exact ((ContinuousLinearMap.contDiff (E := C(v.carrier, ℝ)) (F := ℝ) T).comp
    (contDiff_comp (contDiff_step c))).comp_contMDiff hG

/-- Means depend smoothly on the point. -/
theorem contMDiff_sheetMean (n : ℕ) (hc : 0 < c) (t : ℝ) {v : BareMap L} (hζ : Continuous ζ)
    {f : v.carrier → ℝ} (hf : Continuous f) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (sheetMean a κ ζ μ n c t v f) :=
  (contMDiff_linkedIntegral ha hwin hμ n c t ((hζ.comp v.continuous_toFun).mul hf)).mul
    ((contDiff_inverse hc).comp_contMDiff (contMDiff_linkedIntegral ha hwin hμ n c t
      (hζ.comp v.continuous_toFun)))

section Limits

variable {u : BareMap L} {P : Finset u.carrier} {ι : Type 1} {l : Filter ι}
  {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
  (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) {x : ∀ k, (b k).2.1.carrier} {x₀ : u.carrier}
  (hx : ConvergesOff l P b (fun k => link a κ μ (n + 1) (b k).1 (b k).2.1 (x k))
    (link a κ μ (n + 1) t u x₀)) {f : ∀ k, (b k).2.1.carrier → ℝ} {g : u.carrier → ℝ} {B : ℝ}
  (hf : ∀ k, Continuous (f k)) (hB : ∀ᶠ k in l, ∀ x, |f k x| ≤ B) (hg : Continuous g)
  (hfg : ConvergesOff l P b f g)

omit ha hwin hμ in
include hb in
/-- The values of a function on the target converge. -/
theorem convergesOff_comp {ζ : X → ℝ} (hζ : Continuous ζ) :
    ConvergesOff l P b (fun k => ζ ∘ (b k).2.1.toFun) (ζ ∘ u.toFun) := fun _ hO hP _ hε =>
  (hb.eventually (eventually_isNear hζ hO hP hε)).mono fun _ hk => hk.abs_sub_le

include hb hx hf hB hg hfg

/-- **Integrals over linked points** converge. -/
theorem tendsto_linkedIntegral : Tendsto (fun k => linkedIntegral a κ μ n c (b k).1 (b k).2.1 (f k)
    (x k)) l (𝓝 (linkedIntegral a κ μ n c t u g x₀)) := by
  have hl := isStable_link ha hwin hμ (n + 1)
  have hc := (contDiff_step c).continuous
  refine hμ.tendsto_integral hb (B := B)
    (fun k => (hc.comp ((hl.continuous _ _).comp (.prodMk_right (x k)))).mul (hf k))
    (hB.mono fun k hk y => ?_) ((hc.comp ((hl.continuous t u).comp (.prodMk_right x₀))).mul hg)
    (hx.comp₂ hfg ((hl.continuous t u).comp (.prodMk_right x₀)) hg (G := fun y => step c y.1 * y.2)
      ((hc.comp continuous_fst).mul continuous_snd))
  rw [abs_mul, abs_of_nonneg (step_mem_Icc _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (step_mem_Icc _ _).2).trans (hk y)

/-- **Means converge.** -/
theorem tendsto_sheetMean (hc : 0 < c) (hζ : Continuous ζ) (hζ' : ∀ x, |ζ x| ≤ 1) :
    Tendsto (fun k => sheetMean a κ ζ μ n c (b k).1 (b k).2.1 (f k) (x k)) l
      (𝓝 (sheetMean a κ ζ μ n c t u g x₀)) := by
  have h1 := convergesOff_comp hb hζ
  have h2 := hζ.comp u.continuous_toFun
  refine (tendsto_linkedIntegral ha hwin hμ hb hx (B := B) (fun k => (hζ.comp
    (b k).2.1.continuous_toFun).mul (hf k)) (hB.mono fun k hk y => ?_) (h2.mul hg)
      (h1.comp₂ hfg h2 hg continuous_mul)).mul (((contDiff_inverse hc).continuous.tendsto _).comp
        (tendsto_linkedIntegral ha hwin hμ hb hx (B := 1)
          (fun k => hζ.comp (b k).2.1.continuous_toFun) (.of_forall fun k y => hζ' _) h2 h1))
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hζ' _)).trans (hk y)

end Limits

end BareCurves.Sheets
