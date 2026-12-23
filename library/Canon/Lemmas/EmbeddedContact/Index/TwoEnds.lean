/-
The intersection number of two ends at one orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.ModelCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The intersection number of two ends

Two ends of surfaces at the same side of one closed orbit, the second one pushed off the orbit in a
fixed direction far from the puncture and in a turning direction near it, meet as often as the
direction turns, times the multiplicity of the first end.

## Main results

* `EmbeddedContact.exists_deformation_windingModel`: deformations of functions with an order at the
  puncture to the model.
* `EmbeddedContact.IsOrbitTube.hasIntersectionNumber_ends`: the intersection number.
-/

open BorderedFloer.Strips.Adjunction (windingModel)
open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The model with `k` as its order at the centre, there a power times an exponential. -/
theorem exists_reflect_windingModel (k : ℤ) : ∃ s : ℤˣ, k = -(s * k.natAbs) ∧
    ∃ c : ℂ → ℂ, ContinuousOn c {0}ᶜ ∧ ∀ᶠ ζ in 𝓝[≠] 0,
      reflect s (windingModel k.natAbs (2 * ζ)) = ζ ^ k * Complex.exp (c ζ) := by
  have h1 : BorderedFloer.Strips.Adjunction.HasOrder
      (fun ζ => windingModel k.natAbs (2 * ζ)) 0 (-k.natAbs) := by
    have h2 : BorderedFloer.Strips.Adjunction.HasOrder (fun ζ : ℂ => 2 * ζ - 0) 0 1 :=
      ((BorderedFloer.Strips.Adjunction.hasOrder_sub_zpow 0 1).const_mul two_ne_zero).congr
        (.of_forall fun ζ => by simp)
    have h3 : Tendsto (fun ζ : ℂ => 2 * ζ) (𝓝[≠] 0) (𝓝 0) := by
      have h4 : Continuous fun ζ : ℂ => 2 * ζ := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (BorderedFloer.Strips.Adjunction.hasOrder_windingModel k.natAbs).comp h2 h3
  obtain ⟨s, hs, h2⟩ : ∃ s : ℤˣ, k = -(s * k.natAbs) ∧ BorderedFloer.Strips.Adjunction.HasOrder
      (fun ζ => reflect s (windingModel k.natAbs (2 * ζ))) 0 k := by
    rcases le_total k 0 with hk | hk
    · have h3 : k = -k.natAbs := by omega
      rw [← h3] at h1
      exact ⟨1, by simpa using h3, h1.congr (.of_forall fun ζ => by simp [reflect])⟩
    · have h3 : k = k.natAbs := by omega
      refine ⟨-1, by simpa using h3, ?_⟩
      have h4 := h1.conj
      rw [neg_neg, ← h3] at h4
      exact h4.congr (.of_forall fun ζ => by simp [reflect, show (-1 : ℤˣ) ≠ 1 by decide])
  obtain ⟨c, hc, h3⟩ := h2.exists_exp
  exact ⟨s, hs, c, hc, by simpa using h3⟩

variable {X : Type*} [TopologicalSpace X] {S : Set X} {φ b g : X → ℂ} {δ ρ r : ℝ} {k : ℤ}

/-- **A deformation to the model** of a function with an order at the centre of a punctured disc:
near the centre and near the circle it keeps away from zero. -/
theorem exists_deformation_windingModel (hφ : ContinuousOn φ S) (hφ0 : ∀ x ∈ S, φ x ≠ 0)
    (hb : ContinuousOn b S) (hg : ContinuousOn g S) (hδ : 0 < δ) (hδρ : 5 * δ < ρ)
    (hbρ : ∀ x ∈ S, ‖b x‖ < ρ) (hb1 : ∀ x ∈ S, 1 / 2 ≤ ‖φ x‖ → δ ≤ (b x).re) (hr : 0 < r)
    (hb0 : ∀ x ∈ S, ‖φ x‖ ≤ r → δ ≤ ‖b x‖ ∧ b x = φ x ^ k * Complex.exp (g x)) :
    ∃ s : ℤˣ, k = -(s * k.natAbs) ∧ ∃ (B : ℝ → X → ℂ) (r₀ : ℝ), 0 < r₀ ∧
      ContinuousOn (fun q : ℝ × X => B q.1 q.2) (univ ×ˢ S) ∧
      (∀ x, B 0 x = δ * reflect s (windingModel k.natAbs (2 * φ x))) ∧ (∀ x ∈ S, B 1 x = b x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ‖B t x‖ < ρ ∧
        (‖φ x‖ ≤ r₀ ∨ 1 / 2 ≤ ‖φ x‖ → δ ≤ ‖B t x‖) := by
  obtain ⟨s, hs, c, hc, hcC⟩ := exists_reflect_windingModel k
  let C (x : X) : ℂ := δ * reflect s (windingModel k.natAbs (2 * φ x))
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hcC)
  obtain ⟨r₂, ⟨hr₂r, hr₂r₁, hr₂6⟩, hr₂⟩ : ∃ r₂ : ℝ, (r₂ ≤ r ∧ r₂ < r₁ ∧ r₂ ≤ 1 / 6) ∧ 0 < r₂ :=
    ⟨min (min r (r₁ / 2)) (1 / 6), by grind, by positivity⟩
  let e (x : X) : ℂ := g x - c (φ x) - Real.log δ
  have hC5 (x : X) : ‖C x‖ < ρ := by
    have h2 := BorderedFloer.Strips.Adjunction.norm_windingModel_le k.natAbs (2 * φ x)
    simp only [C, norm_mul, norm_reflect, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    nlinarith
  have hCδ {x : X} (hx : x ∈ S) (h : ‖φ x‖ ≤ r₂) : δ ≤ ‖C x‖ ∧ C x * Complex.exp (e x) = b x := by
    constructor
    · have h2 := BorderedFloer.Strips.Adjunction.one_le_norm_windingModel k.natAbs
        (mul_ne_zero two_ne_zero (hφ0 x hx)) (by rw [norm_mul, Complex.norm_ofNat]; linarith)
      simp only [C, norm_mul, norm_reflect, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      nlinarith
    · have h2 := h1 (y := φ x) (by rw [dist_zero_right]; linarith) (hφ0 x hx)
      rw [(hb0 x hx (h.trans hr₂r)).2]
      simp only [C, e, h2, Complex.exp_sub, Complex.ofReal_log hδ.le,
        Complex.exp_log (Complex.ofReal_ne_zero.2 hδ.ne')]
      have h3 := Complex.exp_ne_zero (c (φ x))
      have h4 := Complex.ofReal_ne_zero.2 hδ.ne'
      field_simp
  have hCre {x : X} (h : 1 / 2 ≤ ‖φ x‖) : δ ≤ (C x).re := by
    have h2 := BorderedFloer.Strips.Adjunction.one_le_re_windingModel k.natAbs
      (z := 2 * φ x) (by rw [norm_mul, Complex.norm_ofNat]; linarith)
    rw [Complex.re_ofReal_mul, re_reflect]
    nlinarith
  have hCc : ContinuousOn C S := by
    refine continuousOn_const.mul ((reflect s).continuous.comp_continuousOn fun x hx => ?_)
    exact (BorderedFloer.Strips.Adjunction.continuousAt_windingModel k.natAbs
      (mul_ne_zero two_ne_zero (hφ0 x hx))).comp_continuousWithinAt (f := fun x => 2 * φ x)
        (continuousWithinAt_const.mul (hφ x hx))
  let μ (x : X) : ℝ := max 0 (min 1 (2 - 2 * ‖φ x‖ / r₂))
  have hμ1 {x : X} (h : ‖φ x‖ ≤ r₂ / 2) : μ x = 1 := by
    have h2 : 2 * ‖φ x‖ / r₂ ≤ 1 := (div_le_one hr₂).2 (by linarith)
    simp only [μ, min_eq_left (by linarith : 1 ≤ 2 - 2 * ‖φ x‖ / r₂), max_eq_right zero_le_one]
  have hμ0 {x : X} (h : r₂ ≤ ‖φ x‖) : μ x = 0 := by
    have h2 : 2 ≤ 2 * ‖φ x‖ / r₂ := (le_div_iff₀ hr₂).2 (by linarith)
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hμI (x : X) : μ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hbet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ S) (h : ‖φ x‖ ≤ r₂) :
      δ ≤ ‖C x * Complex.exp (t * e x)‖ ∧ ‖C x * Complex.exp (t * e x)‖ < ρ := by
    obtain ⟨h2, h3⟩ := hCδ hx h
    have h4 := (hb0 x hx (h.trans hr₂r)).1
    have h5 := hbρ x hx
    rw [← h3, norm_mul, Complex.norm_exp] at h4 h5
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    rcases le_total 0 (e x).re with h6 | h6
    · exact ⟨h2.trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg ht.1 h6))), (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_of_le_one_left h6 ht.2)) (norm_nonneg _)).trans_lt h5⟩
    · exact ⟨h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (le_mul_of_le_one_left h6 ht.2)) (norm_nonneg _)), (mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 h6))).trans_lt (hC5 x)⟩
  have hlin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ S) :
      ‖t * b x + (1 - t) * C x‖ < ρ := by
    have h2 := convex_ball (0 : ℂ) ρ (mem_ball_zero_iff.2 (hbρ x hx)) (mem_ball_zero_iff.2 (hC5 x))
      ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)
    simpa using h2
  refine ⟨s, hs, fun t x => μ x * (C x * Complex.exp (t * e x)) +
    (1 - μ x) * (t * b x + (1 - t) * C x), r₂ / 2, by positivity, ?_, fun x => ?_, fun x hx => ?_,
    fun t ht x hx => ⟨?_, ?_⟩⟩
  · have hμc : ContinuousOn μ S := (by fun_prop : Continuous fun y : ℝ =>
      max 0 (min 1 (2 - 2 * y / r₂))).comp_continuousOn hφ.norm
    have hec : ContinuousOn e S := (hg.sub (hc.comp hφ hφ0)).sub continuousOn_const
    have h2 {f : X → ℂ} (hf : ContinuousOn f S) :
        ContinuousOn (fun q : ℝ × X => f q.2) (univ ×ˢ S) :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have h3 := h2 (Complex.continuous_ofReal.comp_continuousOn hμc)
    have h4 : ContinuousOn (fun q : ℝ × X => (q.1 : ℂ)) (univ ×ˢ S) := by fun_prop
    exact (h3.mul ((h2 hCc).mul (h4.mul (h2 hec)).cexp)).add ((continuousOn_const.sub h3).mul
      ((h4.mul (h2 hb)).add ((continuousOn_const.sub h4).mul (h2 hCc))))
  · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  · simp only [Complex.ofReal_one, one_mul]
    rcases le_total ‖φ x‖ r₂ with h | h
    · rw [(hCδ hx h).2]
      ring
    · rw [hμ0 h, Complex.ofReal_zero]
      ring
  · rcases le_total ‖φ x‖ r₂ with h | h
    · have h2 := convex_ball (0 : ℂ) ρ (mem_ball_zero_iff.2 (hbet ht hx h).2)
        (mem_ball_zero_iff.2 (hlin ht hx)) (hμI x).1 (sub_nonneg.2 (hμI x).2) (add_sub_cancel _ _)
      simpa only [mem_ball_zero_iff, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        using h2
    · simpa [hμ0 h] using hlin ht hx
  · rintro (h | h)
    · simpa [hμ1 h] using (hbet ht hx (by linarith)).1
    · refine le_trans ?_ (Complex.re_le_norm _)
      have h2 := hb1 x hx h
      have h3 := hCre h
      have h4 : (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      simp only [hμ0 (show r₂ ≤ ‖φ x‖ by linarith), Complex.ofReal_zero, zero_mul, zero_add,
        sub_zero, one_mul, Complex.add_re, h4, Complex.re_ofReal_mul]
      nlinarith [ht.1, ht.2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}

/-- **The intersection number of two ends** at the same orbit. -/
theorem IsOrbitTube.hasIntersectionNumber_ends [T2Space M] [T2Space D] [T2Space D']
    [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] (h : IsOrbitTube α γ T Ψ)
    (hinj : InjOn (cylinderPoint Ψ) {q | q.1 ≠ 0 ∧ ‖q.2‖ < ρ}) (hδ : 0 < δ) (hδρ : 5 * δ < ρ)
    {φ : D → ℂ} {U : Set D} (hφ : IsPuncturedDisc φ U) {φ' : D' → ℂ} {U' : Set D'}
    (hφ' : IsPuncturedDisc φ' U') {n n' : ℤ} (hn : 0 < n * n') {x a : D → ℂ} {y b g : D' → ℂ}
    (hx : ContinuousOn x U) (ha : ContinuousOn a U) (hy : ContinuousOn y U')
    (hb : ContinuousOn b U') (hg : ContinuousOn g U')
    (hlim : ∀ c : ℝ, ∃ s > 0, ∀ z ∈ U, ‖φ z‖ < s → n * (n * Real.log ‖φ z‖ + (x z).re) < c)
    (hxy : ∀ z ∈ U, ∀ w ∈ U', 1 / 2 ≤ ‖φ z‖ →
      n * (n' * Real.log ‖φ' w‖ + (y w).re) < n * (n * Real.log ‖φ z‖ + (x z).re))
    (haδ : ∀ z ∈ U, ‖a z‖ < δ) (hbρ : ∀ w ∈ U', ‖b w‖ < ρ)
    (hb1 : ∀ w ∈ U', 1 / 2 ≤ ‖φ' w‖ → δ ≤ (b w).re) (hr : 0 < r)
    (hb0 : ∀ w ∈ U', ‖φ' w‖ ≤ r → δ ≤ ‖b w‖ ∧ b w = φ' w ^ k * Complex.exp (g w)) :
    HasIntersectionNumber α (U ×ˢ U') (fun z => cylinderPoint Ψ (φ z ^ n * Complex.exp (x z), a z))
      (fun w => cylinderPoint Ψ (φ' w ^ n' * Complex.exp (y w), b w)) (-k * n.natAbs) := by
  have hφ0 {z : D} (hz : z ∈ U) : φ z ≠ 0 := (hφ.bijOn.mapsTo hz).1
  have hφ0' {w : D'} (hw : w ∈ U') : φ' w ≠ 0 := (hφ'.bijOn.mapsTo hw).1
  obtain ⟨s, hs, B, r₀, hr₀, hB, hB0, hB1, hBt⟩ := exists_deformation_windingModel
    hφ'.contMDiffOn.continuousOn (fun w hw => hφ0' hw) hb hg hδ hδρ hbρ hb1 hr hb0
  let G (t : ℝ) (z : D) : ℂ × ℂ := (φ z ^ n * Complex.exp (t * x z), t * a z)
  let H (t : ℝ) (w : D') : ℂ × ℂ :=
    (Complex.exp (-((1 - t) * n)) * φ' w ^ n' * Complex.exp (t * y w), B t w)
  have hG0 (t : ℝ) {z : D} (hz : z ∈ U) : (G t z).1 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (hφ0 hz)) (Complex.exp_ne_zero _)
  have hH0 (t : ℝ) {w : D'} (hw : w ∈ U') : (H t w).1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (hφ0' hw)))
      (Complex.exp_ne_zero _)
  have hmodel : HasIntersectionNumber α (U ×ˢ U') (fun z => cylinderPoint Ψ (G 0 z))
      (fun w => cylinderPoint Ψ (H 0 w)) (-k * n.natAbs) := by
    have h1 := h.hasIntersectionNumber_model hinj hδ hδρ hφ hφ' hn k.natAbs s
    rw [show (s : ℤ) * k.natAbs = -k by omega] at h1
    refine h1.congr (fun r _ => ?_) fun r _ => ?_
    · simp [G]
    · simp [H, hB0]
  -- common points lie in a compact set
  have hn2 : (0 : ℝ) < n * n' := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n * n := mul_self_pos.2 (left_ne_zero_of_mul hn2.ne')
  have hcom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : D} (hz : z ∈ U) {w : D'} (hw : w ∈ U')
      (he : cylinderPoint Ψ (G t z) = cylinderPoint Ψ (H t w)) : (r₀ < ‖φ' w‖ ∧ ‖φ' w‖ < 1 / 2) ∧
        t * (n * (n * Real.log ‖φ z‖ + (x z).re)) + (1 - t) * (n * n * Real.log ‖φ z‖) =
          t * (n * (n' * Real.log ‖φ' w‖ + (y w).re)) +
            (1 - t) * (n * n' * Real.log ‖φ' w‖ - n * n) := by
    have h1 : ‖t * a z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (haδ z hz)
    have h0 : G t z ∈ {q : ℂ × ℂ | q.1 ≠ 0 ∧ ‖q.2‖ < ρ} := ⟨hG0 t hz, h1.trans (by linarith)⟩
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hinj h0 ⟨hH0 t hw, (hBt t ht w hw).1⟩ he)
    have h4 : ¬(‖φ' w‖ ≤ r₀ ∨ 1 / 2 ≤ ‖φ' w‖) := fun h4 =>
      ((hBt t ht w hw).2 h4).not_gt (lt_of_eq_of_lt (congrArg norm h3.symm) h1)
    have h5 := congrArg (fun ξ : ℂ => Real.log ‖ξ‖) h2
    have h6 : (-((1 - t) * n) : ℂ) = ((-((1 - t) * n) : ℝ) : ℂ) := by push_cast; rfl
    simp only [G, H, norm_mul, norm_zpow, Complex.norm_exp, Complex.re_ofReal_mul, h6,
      Complex.ofReal_re] at h5
    have hz0 := zpow_ne_zero n (norm_ne_zero_iff.2 (hφ0 hz))
    have hw0 := zpow_ne_zero n' (norm_ne_zero_iff.2 (hφ0' hw))
    rw [Real.log_mul hz0 (Real.exp_pos _).ne', Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hw0)
      (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne' hw0, Real.log_exp, Real.log_exp,
      Real.log_exp, Real.log_zpow, Real.log_zpow] at h5
    push Not at h4
    exact ⟨h4, by linear_combination n * h5⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ w ∈ U', r₀ ≤ ‖φ' w‖ → ‖φ' w‖ ≤ 1 / 2 →
      c ≤ n * (n' * Real.log ‖φ' w‖ + (y w).re) ∧ c ≤ n * n' * Real.log ‖φ' w‖ - n * n := by
    have h1 : ContinuousOn (fun w => Real.log ‖φ' w‖) U' :=
      hφ'.contMDiffOn.continuousOn.norm.log fun w hw => norm_ne_zero_iff.2 (hφ0' hw)
    have h2 : ContinuousOn (fun w => n * (n' * Real.log ‖φ' w‖ + (y w).re)) U' :=
      continuousOn_const.mul ((continuousOn_const.mul h1).add
        (Complex.continuous_re.comp_continuousOn hy))
    obtain ⟨c, hc⟩ := ((hφ'.isCompact hr₀ one_half_lt_one).image_of_continuousOn
      (h2.mono fun w hw => hw.1)).bddBelow
    refine ⟨min c (n * n' * Real.log r₀ - n * n), fun w hw h3 h4 => ⟨(min_le_left _ _).trans
      (hc ⟨w, ⟨hw, h3, h4⟩, rfl⟩), (min_le_right _ _).trans ?_⟩⟩
    have h5 := mul_le_mul_of_nonneg_left (Real.log_le_log hr₀ h3) hn2.le
    linarith
  obtain ⟨s₀, hs₀, hs₀c⟩ := hlim c
  let r₁ := min s₀ (Real.exp (c / (n * n)))
  let K : Set (ℝ × D × D') := Icc 0 1 ×ˢ ({z ∈ U | r₁ ≤ ‖φ z‖ ∧ ‖φ z‖ ≤ 1 / 2} ×ˢ
    {w ∈ U' | r₀ ≤ ‖φ' w‖ ∧ ‖φ' w‖ ≤ 1 / 2})
  have hK : IsCompact K := isCompact_Icc.prod ((hφ.isCompact (lt_min hs₀ (Real.exp_pos _))
    one_half_lt_one).prod (hφ'.isCompact hr₀ one_half_lt_one))
  have hcomK {q : ℝ × D × D'} (ht : q.1 ∈ Icc (0 : ℝ) 1) (hq : q.2 ∈ U ×ˢ U')
      (he : cylinderPoint Ψ (G q.1 q.2.1) = cylinderPoint Ψ (H q.1 q.2.2)) : q ∈ K := by
    obtain ⟨h1, h2⟩ := hcom ht hq.1 hq.2 he
    have h0 := norm_pos_iff.2 (hφ0 hq.1)
    have h3 := hc _ hq.2 h1.1.le h1.2.le
    refine ⟨ht, ⟨hq.1, ?_, ?_⟩, hq.2, h1.1.le, h1.2.le⟩
    · by_contra h4
      have h5 := hs₀c _ hq.1 ((not_le.1 h4).trans_le (min_le_left _ _))
      have h6 := (not_le.1 h4).trans_le (min_le_right _ _)
      rw [← Real.log_lt_iff_lt_exp h0, lt_div_iff₀ hn1] at h6
      rcases ht.1.eq_or_lt with h7 | h7
      · rw [← h7] at h2
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h5 h7, mul_le_mul_of_nonneg_left h3.1 h7.le,
          mul_le_mul_of_nonneg_left h3.2 (sub_nonneg.2 ht.2),
          mul_le_mul_of_nonneg_left h6.le (sub_nonneg.2 ht.2)]
    · by_contra h4
      have h5 := hxy _ hq.1 _ hq.2 (not_le.1 h4).le
      have h6 : n * n' * Real.log ‖φ' q.2.2‖ - n * n < n * n * Real.log ‖φ q.2.1‖ := by
        have h7 : Real.log ‖φ' q.2.2‖ < 0 := Real.log_neg (norm_pos_iff.2 (hφ0' hq.2))
          (h1.2.trans one_half_lt_one)
        have h8 : -1 < Real.log ‖φ q.2.1‖ := by
          rw [Real.lt_log_iff_exp_lt h0]
          exact (Real.exp_neg_one_lt_half).trans (not_le.1 h4)
        nlinarith [mul_neg_of_pos_of_neg hn2 h7]
      rcases ht.1.eq_or_lt with h7 | h7
      · rw [← h7] at h2
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h5 h7,
          mul_le_mul_of_nonneg_left h6.le (sub_nonneg.2 ht.2)]
  have hGc : ContinuousOn (fun q : ℝ × D => cylinderPoint Ψ (G q.1 q.2)) (Icc 0 1 ×ˢ U) := by
    have h1 {f : D → ℂ} (hf : ContinuousOn f U) :
        ContinuousOn (fun q : ℝ × D => f q.2) (Icc 0 1 ×ˢ U) :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × D => (q.1 : ℂ)) (Icc 0 1 ×ˢ U) := by fun_prop
    exact continuousOn_cylinderPoint h.contMDiff h.map_add_one
      (((h1 (hφ.contMDiffOn.continuousOn.zpow₀ n fun z hz => .inl (hφ0 hz))).mul
        (h2.mul (h1 hx)).cexp).prodMk (h2.mul (h1 ha))) fun q hq => hG0 q.1 hq.2
  have hHc : ContinuousOn (fun q : ℝ × D' => cylinderPoint Ψ (H q.1 q.2)) (Icc 0 1 ×ˢ U') := by
    have h1 {f : D' → ℂ} (hf : ContinuousOn f U') :
        ContinuousOn (fun q : ℝ × D' => f q.2) (Icc 0 1 ×ˢ U') :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × D' => (q.1 : ℂ)) (Icc 0 1 ×ˢ U') := by fun_prop
    have h3 : Continuous fun q : ℝ × D' => Complex.exp (-((1 - q.1) * n)) := by fun_prop
    exact continuousOn_cylinderPoint h.contMDiff h.map_add_one (((h3.continuousOn.mul
      (h1 (hφ'.contMDiffOn.continuousOn.zpow₀ n' fun w hw => .inl (hφ0' hw)))).mul
        (h2.mul (h1 hy)).cexp).prodMk (hB.mono (prod_mono_left (subset_univ _))))
          fun q hq => hH0 q.1 hq.2
  have h1 := hmodel.of_homotopy (hφ.isOpen.prod hφ'.isOpen) subset_rfl
    (G := fun t z => cylinderPoint Ψ (G t z)) (H := fun t w => cylinderPoint Ψ (H t w)) hGc hHc ?_
  · refine h1.congr (fun r _ => ?_) fun r hr => ?_
    · simp [G]
    · simp [H, hB1 _ hr.2]
  · have h2 := hK.isClosed.isClosed_eq
      (hGc.comp (f := fun q : ℝ × D × D' => (q.1, q.2.1)) (by fun_prop) fun q hq =>
        ⟨hq.1, hq.2.1.1⟩)
      (hHc.comp (f := fun q : ℝ × D × D' => (q.1, q.2.2)) (by fun_prop) fun q hq =>
        ⟨hq.1, hq.2.2.1⟩)
    convert hK.of_isClosed_subset h2 fun q hq => hq.1 using 1
    ext q
    exact ⟨fun hq => ⟨hcomK hq.1 hq.2.1 hq.2.2, hq.2.2⟩,
      fun hq => ⟨hq.1.1, ⟨hq.1.2.1.1, hq.1.2.2.1⟩, hq.2⟩⟩

end EmbeddedContact
