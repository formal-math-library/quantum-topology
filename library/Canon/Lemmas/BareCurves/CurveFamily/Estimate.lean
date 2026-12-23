/-
Small solutions of Cauchy-Riemann equations.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Map
import Canon.Lemmas.BareCurves.Linear.Bounds

/-!
# Small solutions are small with their derivatives

## Main result

* `BareCurves.exists_norm_ofMap_lt`: a solution with small values is small in the Banach space.
-/

open Filter MeasureTheory Metric Set SkeinCount
open HolomorphicDisc (quasilinearMap symbolAt)
open scoped BoundedContinuousFunction Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ} {Q : Type} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {ρ : ℝ} {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)} (h : IsCurveFamily ρ j J b)
include h

/-- The equation with the coefficients at the origin. -/
theorem quasilinearMap_zero (x : Centre S) (w : realFunctions S n) :
    quasilinearMap (discSymbol x.1 j J b) (0, discJet x (ofMap S n w, 1)) =
      discForm x (ofForm S n (dbarForm w)) := by
  have h0 : (0 : Q × (ℂ →ᵇ (Fin n → ℂ))) ∈ ball (0 : Q) ρ ×ˢ ball (0 : ℂ →ᵇ (Fin n → ℂ)) ρ :=
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  let d (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w.1 p
  refine Lp.ext ?_
  filter_upwards [HolomorphicDisc.coeFn_quasilinearMap isOpen_ball (contDiffOn_discSymbol h x.1)
    (x := (0, discJet x (ofMap S n w, 1))) h0, coeFn_discJet x (ofMap S n w) 1,
    coeFn_discDeriv x w (d := d) fun p => rfl, coeFn_discForm x (dbarForm w)] with t e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  by_cases ht : t ∈ discPiece x.1
  · obtain ⟨h2, h3, -⟩ := mem_of_discCoord_mem ht
    have h5 := patchVector_I_mul h2 h3 1
    rw [mul_one] at h5
    rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, halfRetract_eq ht,
      discSymbol, discCutoff_eq_one ht, one_smul]
    refine (patchSymbol_zero h x.1 h2 h3 _ _).trans ?_
    rw [map_smul, HolomorphicDisc.dbar_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h5]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
    exact map_zero _

omit h in
theorem exists_norm_form_le (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [CompactSpace S] (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : FormSpace S n)
      (M : ℝ), 0 ≤ M → (∀ x : Centre S, ‖discForm x f‖ ≤ M) → ‖f‖ ≤ K * M := by
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_discForm S n
  exact ⟨K, K.coe_nonneg, fun f M hM h => (hK.le_mul_norm (map_zero _) f).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM).2 h) K.coe_nonneg)⟩

set_option maxSynthPendingDepth 3 in
/-- The Cauchy-Riemann derivative of a small solution. -/
theorem exists_norm_discForm_le (x : Centre S) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ (y : Q)
    (w : realFunctions S n), ‖y‖ < ε → ‖inclusion S n (ofMap S n w)‖ < ε →
      discMap x j J b (y, ofMap S n w) = 0 →
        ‖discForm x (ofForm S n (dbarForm w))‖ ≤ η * (‖ofMap S n w‖ + 1) := by
  let F := FloerAnalysis.fibreMul (V := (ℂ →L[ℝ] (Fin n → ℂ)) × ℝ) (U := Fin n → ℂ)
    (volume : Measure ℂ) 4
  let M : ℝ := ‖F‖ * ‖discJet (n := n) x‖
  have hM : 0 ≤ M := by positivity
  let c := discSymbol x.1 j J b
  have h0 : (0 : Q × (ℂ →ᵇ (Fin n → ℂ))) ∈ ball (0 : Q) ρ ×ˢ ball (0 : ℂ →ᵇ (Fin n → ℂ)) ρ :=
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  have h1 : ContinuousAt (symbolAt c) 0 :=
    (HolomorphicDisc.contDiffAt_symbolAt isOpen_ball (contDiffOn_discSymbol h x.1)
      (x := (0, (0 : Lp ((ℂ →L[ℝ] (Fin n → ℂ)) × ℝ) 4 (volume : Measure ℂ)))) h0).1.continuousAt
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.eventually (ball_mem_nhds _ (show 0 < η / (M + 1) by positivity)))
  refine ⟨ε, hε, fun y w hy hw he => ?_⟩
  let v : Q × (ℂ →ᵇ (Fin n → ℂ)) := (y, discValue x.1 (ofMap S n w))
  let l := discJet x (ofMap S n w, 1)
  have hv : v ∈ ball 0 ε := mem_ball_zero_iff.2 (max_lt hy ((norm_discValue_le _ _).trans_lt hw))
  have e1 : discForm x (ofForm S n (dbarForm w)) = F (symbolAt c 0 - symbolAt c v) l := by
    have e2 : F (symbolAt c v) l = 0 := he
    have e3 : F (symbolAt c 0) l = discForm x (ofForm S n (dbarForm w)) := quasilinearMap_zero h x w
    rw [map_sub, sub_apply, e2, e3, sub_zero]
  have e2 : ‖symbolAt c 0 - symbolAt c v‖ ≤ η / (M + 1) := by
    rw [← dist_eq_norm, dist_comm]
    exact (h2 v hv).le
  have e3 : ‖l‖ ≤ ‖discJet (n := n) x‖ * (‖ofMap S n w‖ + 1) := by
    refine ((discJet x).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le (by simp) (by simp)
  have e4 : M * (η / (M + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [e1]
  refine (F.le_opNorm₂ _ _).trans ?_
  calc ‖F‖ * ‖symbolAt c 0 - symbolAt c v‖ * ‖l‖
      ≤ ‖F‖ * (η / (M + 1)) * (‖discJet (n := n) x‖ * (‖ofMap S n w‖ + 1)) := by gcongr
    _ = M * (η / (M + 1)) * (‖ofMap S n w‖ + 1) := by ring
    _ ≤ η * (‖ofMap S n w‖ + 1) := by gcongr

/-- **Small solutions** are small with their derivatives. -/
theorem exists_norm_ofMap_lt {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ (y : Q) (w : realFunctions S n),
    ‖y‖ < ε → (∀ p, ‖w.1 p‖ < ε) → (∀ x : Centre S, discMap x j J b (y, ofMap S n w) = 0) →
      ‖ofMap S n w‖ < δ := by
  obtain ⟨C, hC⟩ := exists_norm_le S n
  obtain ⟨K, hK0, hK⟩ := exists_norm_form_le S n
  let a : ℝ := min (1 / 2) (δ / 8)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  let η : ℝ := a / (|C| * K + 1)
  have hη : 0 < η := by positivity
  choose ε hε h1 using fun x => exists_norm_discForm_le h x hη
  have hε' : 0 < δ / (8 * (|C| + 1)) := by positivity
  obtain ⟨ε₀, h2, hε₀⟩ : ∃ ε₀, (∀ x, ε₀ ≤ ε x) ∧ ε₀ ∈ Ioi (0 : ℝ) :=
    ((eventually_all.2 fun x => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε x))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨min ε₀ (δ / (8 * (|C| + 1))), lt_min hε₀ hε', fun y w hy hw he => ?_⟩
  have hw1 := norm_inclusion_ofMap_lt (lt_min hε₀ hε') hw
  have h3 (x : Centre S) := h1 x y w (hy.trans_le ((min_le_left _ _).trans (h2 x)))
    (hw1.trans_le ((min_le_left _ _).trans (h2 x))) (he x)
  have h4 := hK _ _ (by positivity) h3
  have h5 := hC (ofMap S n w)
  rw [operator_zero_ofMap] at h5
  have h6 := hw1.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h6
  have h7 : |C| * K * η ≤ a := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hN := norm_nonneg (ofMap S n w)
  have hI := norm_nonneg (inclusion S n (ofMap S n w))
  have h8 : ‖ofMap S n w‖ ≤ δ / 8 + a * (‖ofMap S n w‖ + 1) := by
    calc ‖ofMap S n w‖ ≤ |C| * (‖inclusion S n (ofMap S n w)‖ + K * (η * (‖ofMap S n w‖ + 1))) := by
          refine h5.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
          gcongr
      _ = |C| * ‖inclusion S n (ofMap S n w)‖ + |C| * K * η * (‖ofMap S n w‖ + 1) := by ring
      _ ≤ δ / 8 + a * (‖ofMap S n w‖ + 1) := by
          gcongr
          nlinarith [abs_nonneg C]
  have h9 : a ≤ 1 / 2 := min_le_left _ _
  have h10 : a ≤ δ / 8 := min_le_right _ _
  nlinarith

end BareCurves
