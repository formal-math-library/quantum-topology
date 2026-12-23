/-
A solution of nearby data near a solution of a segment of data, with the parameter, is that
solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingNearUnique
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterUniqueness

/-!
# Uniqueness near a solution along a segment of data

Along a segment of data with fixed frames the parameter is one more unknown.  Let `v` be the
column of the parameter along a solution: the data at the parameter `s` differ there from the
first by `s v` up to second order.  Where the adjoint equation has solutions of bounded integral
and the adjoint kernel has a path without function pairing to one with `v`, a solution of the data
at `s` with the same start that is near the first, `s` small, is the first and `s = 0`.  The
radius depends only on the bounds.

* `FarTopology.InstantonClosed.eq_zero_of_parameter_rows`: uniqueness from the rows.
* `FarTopology.InstantonClosed.exists_radius_eq_of_parameter_path`: uniqueness.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  {G : ℝ → Form M → Form M} {K₂ : ℝ} (hD : IsSliceData e F G K₂)

variable {α β γ : Form M} {Z B : ℝ → Form M} {a κ c c₀ C V K lo hi ε Yb s : ℝ} {y y' μ m : ℝ → ℝ}
  {v u₀ u₀' : ℝ → formFields e} {ν n : ℝ → ℝ}

include hD in
/-- **The rows give uniqueness**: the instance of uniqueness with a parameter. -/
theorem eq_zero_of_parameter_rows (hZ : IsPathSolution e F G α β Z)
    (hBc : ∀ t, IsConnection (B t)) (ha : 0 < a) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS₁ : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) (hνc : Continuous ν) (hν : ∀ t, 0 ≤ ν t)
    (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f, x⟫ +
            ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖)
    (hu₀ : ∀ t, HasDerivAt u₀ (u₀' t) t)
    (hrow₀ : ∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0)
    (horth₀ : ∀ t ψ, ⟪u₀ t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0)
    (hu₀0 : Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0))
    (hc₀ : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀)
    (hvc : Continuous v) (hv : ∀ t, ‖v t‖ ≤ V) (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0)
    (hone : ∫ t in lo..hi, ⟪u₀ t, v t⟫ = 1) {N : ℝ → formFields e}
    (hb : ∀ t, HasDerivAt (fun r => diffField e (hZ.1 r) (hBc r))
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (diffField e (hZ.1 t) (hBc t)) +
        (N t + s • v t)) t)
    (hNc : Continuous N) (hε : 0 ≤ ε)
    (hN : ∀ t, ‖N t‖ ≤ ε * (‖diffField e (hZ.1 t) (hBc t)‖ + |s|))
    (hbdd : ∃ S, ∀ t, ‖diffField e (hZ.1 t) (hBc t)‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪diffField e (hZ.1 t) (hBc t),
        scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      y t * ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hy : ∀ t, y t ∈ Icc 0 Yb) (hyd : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, y' t ≤ μ t * (‖diffField e (hZ.1 t) (hBc t)‖ + |s|)) (hμ : ∀ t, 0 ≤ μ t)
    {Km : ℝ} (hm : ∀ t, HasDerivAt m (μ t) t) (hmI : ∀ t, m t ∈ Icc 0 Km)
    (hy0 : Tendsto y atBot (𝓝 0))
    (hsmall : ε * (3 * (√C * (√a)⁻¹ + a⁻¹) * (c * (1 + V * c₀)) + c₀) *
      Real.exp (3 * (√C * (√a)⁻¹ + a⁻¹) * Km) < 1) :
    s = 0 ∧ ∀ t, diffField e (hZ.1 t) (hBc t) = 0 := by
  have hwt : ∀ r x, density hD r x ∈ Icc 0 C := fun r x => ⟨ha.le.trans (hw r x).1, (hw r x).2⟩
  obtain ⟨σ, Ω, hσc, hσ, hσ0, hΦ'⟩ := exists_densityRate_bound hD hwin fun r x => (hwt r x).1
  refine eq_zero_of_adjoint_parameter (X := formFields e) (Y := functionFields e)
    (Φ := fun r => scaleFunctions e (density hD r))
    (Φ' := fun r => scaleFunctions e (densityRate hD r)) (σ := σ)
    (κ := κ / √(C + 1)) (lo := lo) (hi := hi)
    (d := fun r => frameGauge (F r) (hZ.1 r))
    (G := fun r => scaleForms e (density hD r) ∘ₗ frameGauge (F r) (hZ.1 r))
    (H := fun r => movingHessian hD.smooth hD.slope r (hZ.1 r))
    (b := fun r => diffField e (hZ.1 r) (hBc r))
    ha (div_pos hκ (Real.sqrt_pos.2 (by linarith))) (by positivity) hc hε
    (fun r φ ψ => inner_scaleFields _ _ _)
    (fun r ψ => inner_scaleFunctions_density_nonneg hD (fun x => (hwt r x).1) ψ) hΦ' hσc hσ hlh
    hσ0 (fun r ψ => div_sqrt_mul_le hD hκ hC (hwt r) ψ (hκd r ψ))
    (fun r ψ => mul_norm_sq_le_inner_density hD (fun x => (hw r x).1) _)
    (fun r ψ => hasDerivAt_frameGauge hD hZ ψ r)
    (exists_lipschitz_frameGauge hD hZ hκ hκd hV hS₁ hνc hν hn hnK)
    (fun r u η hη => exists_density_decomp hD ha hw _ u hη) ?_ hu₀ hrow₀ horth₀ hu₀0 hc₀ hvc hv
    hv0 hone hb hNc hN hbdd hgauss hy hyd hy' hμ hm hmI hy0 hsmall
  intro ρ f l r hlr hρ hρs
  obtain ⟨w, hw', hw0, hw0', hrow, hrow', hint⟩ := hadj ρ f l r hlr hρ hρs
  obtain ⟨p'', hp, hq, hr, hu, hp', hp'', he, hd, hG, hp0, hp'0, hu0⟩ :=
    weightedPath_regularity hD hZ hC hwt hw' hw0 hw0'
  exact ⟨_, _, p'', _, _, hp, hq, hr, hu, hp', hp'', he, hd, hG, hrow, hrow', hp0, hp'0, hu0,
    hint⟩

include hD in
/-- **Uniqueness near a solution along a segment of data.**  There is a radius, depending only on
the bounds, such that a solution of data at a parameter `s` within it of a solution of the first
data with the same start, `s` within it of `0`, is that solution and `s = 0`: the bounds are those
of the density, the lowest value `κ` of the gauge action, the constants `c` and `c₀` of the
adjoint solutions, the bound `V` of the column, the constant `K₃` of the second order in the
parameter and the integral `K` of a bound of both curvature and gradient terms. -/
theorem exists_radius_eq_of_parameter_path (hK₂ : 0 ≤ K₂) {K₃ : ℝ} (hK₃ : 0 ≤ K₃) (ha : 0 < a)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hc₀0 : 0 ≤ c₀) (hV0 : 0 ≤ V) (hC : 0 ≤ C)
    (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) : ∃ r > 0,
    ∀ {G' : ℝ → Form M → Form M} {K' : ℝ} (hD' : IsSliceData e F G' K')
      {α β γ : Form M} {Z B : ℝ → Form M} (hZ : IsPathSolution e F G α β Z)
      (hB : IsPathSolution e F G' α γ B) {s : ℝ},
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f, x⟫ +
            ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    ∀ (v u₀ u₀' : ℝ → formFields e), (∀ t, HasDerivAt u₀ (u₀' t) t) →
    (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) →
    (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) →
    Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) →
    (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) →
    Continuous v → (∀ t, ‖v t‖ ≤ V) → (∀ t, t ∉ Icc lo hi → v t = 0) →
    (∫ t in lo..hi, ⟪u₀ t, v t⟫ = 1) →
    (∀ t, ‖moverField hD' t (hB.1 t) - moverField hD t (hB.1 t) - s • v t‖ ≤
      K₃ * |s| * (|s| + ‖diffField e (hZ.1 t) (hB.1 t)‖)) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t ∧ ‖moverForm e F G' t (B t) a x‖ ≤ ν t) →
    |s| ≤ r → (∀ t a x, ‖B t a x - Z t a x‖ ≤ r) → s = 0 ∧ B = Z := by
  let k := 3 + 2 * ‖hessianBracket‖ / κ
  let Q := C * (2 * k + 3) * Real.exp (k * K)
  let D₀ := 3 * (√C * (√a)⁻¹ + a⁻¹)
  have hQ0 : 0 ≤ Q := by positivity
  let W := D₀ * (c * (1 + V * c₀)) + c₀
  have hW0 : 0 ≤ W := by positivity
  let r := 1 / ((K₂ + K₃) * W * Real.exp (D₀ * (Q * K)) + 1)
  have hr0 : 0 < r := by positivity
  refine ⟨r, hr0, fun {G' K'} hD' {α β γ Z B} hZ hB {s} hκd hadj v u₀ u₀' hu₀ hrow₀ horth₀ hu₀0
    hc₀ hvc hv hv0 hone hcol ν n hν hν0 hn hnK hV hS hs hsup => ?_⟩
  let b : ℝ → formFields e := fun t => diffField e (hZ.1 t) (hB.1 t)
  let N : ℝ → formFields e := fun t => remainderField hD t (hZ.1 t) (hB.1 t) +
    (moverField hD' t (hB.1 t) - moverField hD t (hB.1 t) - s • v t)
  have hbd : ∀ t, HasDerivAt b (movingHessian hD.smooth hD.slope t (hZ.1 t) (b t) +
      (N t + s • v t)) t := fun t =>
    (hasDerivAt_diffField_pair hD hD' hZ hB t).congr_deriv (by simp only [N, b]; abel)
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hbd t).continuousAt
  let S₀ := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * r
  have hbS : ∀ t, ‖b t‖ ≤ S₀ := fun t => by
    rw [Submodule.coe_norm]
    refine norm_fields_le _ hr0.le fun x => ?_
    rw [toPair_diffField]
    exact ⟨by simpa using hr0.le, fun a => hsup t a x⟩
  have hN : ∀ t, ‖N t‖ ≤ (K₂ + K₃) * r * (‖b t‖ + |s|) := fun t => by
    refine (norm_add_le _ _).trans ((add_le_add (hD.remainder t (Z t) (B t - Z t) (hZ.1 t)
      (by simpa [sub_eq_add_neg] using (hB.1 t).add ((hZ.1 t).smul (-1))) r hr0
      (fun a x => hsup t a x) _) ((hcol t).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hK₃) (by positivity)))).trans ?_)
    show K₂ * r * ‖b t‖ + K₃ * r * (|s| + ‖b t‖) ≤ _
    have := mul_nonneg (mul_nonneg hK₂ hr0.le) (abs_nonneg s)
    linarith
  -- the primitive of the rate times the difference
  let μ : ℝ → ℝ := fun t => ν t * ‖b t‖
  obtain ⟨Y, Y₀, hYd, hY, hYI⟩ := exists_primitive_mul (f := fun t => ‖b t‖) hν hν0 hbc.norm
    (fun t => ⟨norm_nonneg _, hbS t⟩) hn hnK
  let y : ℝ → ℝ := fun t => Q * (Y t - Y₀)
  have hgauss : ∀ t ψ, |⟪b t, scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      y t * ‖frameGauge (F t) (hZ.1 t) ψ‖ := fun t ψ =>
    abs_inner_densityGauge_le hD hD' hZ hB hκ hκd
      (fun r x => ⟨ha.le.trans (hw r x).1, (hw r x).2⟩) hV hS hν0 hn hnK hYd hY hC ψ t
  have hzero := eq_zero_of_parameter_rows hD hZ hB.1 ha hκ hc hC hw hlh hwin hκd hV
    (fun t a x => (hS t a x).1) hν hν0 hn hnK hadj hu₀ hrow₀ horth₀ hu₀0 hc₀ hvc hv hv0 hone
    (y := y) (y' := fun t => Q * μ t) (μ := fun t => Q * ν t) (m := fun t => Q * n t)
    (Yb := Q * (S₀ * K)) (Km := Q * K) (N := N) hbd ?_ (by positivity) hN ⟨S₀, hbS⟩ hgauss
    (fun t => ⟨mul_nonneg hQ0 (hYI t).1,
      mul_le_mul_of_nonneg_left (hYI t).2 hQ0⟩)
    (fun t => ((hYd t).sub_const _).const_mul Q)
    (fun t => by
      simp only [μ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg s))
        (mul_nonneg hQ0 (hν0 t)))
    (fun t => mul_nonneg hQ0 (hν0 t)) (fun t => (hn t).const_mul Q)
    (fun t => ⟨mul_nonneg hQ0 (hnK t).1, mul_le_mul_of_nonneg_left (hnK t).2 hQ0⟩)
    (by simpa using (hY.sub_const Y₀).const_mul Q) ?_
  · refine ⟨hzero.1, funext fun t => ?_⟩
    have h := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) (hzero.2 t)
    simp only [toPair_diffField, ZeroMemClass.coe_zero, map_zero, Prod.snd_zero] at h
    exact sub_eq_zero.1 h
  · refine ((continuous_remainderField_pair hD hD' hZ hB).sub (hvc.const_smul s)).congr
      fun t => ?_
    simp only [N, Pi.sub_apply]
    abel
  · have hpos : 0 ≤ (K₂ + K₃) * W * Real.exp (D₀ * (Q * K)) := by positivity
    calc (K₂ + K₃) * r * W * Real.exp (D₀ * (Q * K))
        = (K₂ + K₃) * W * Real.exp (D₀ * (Q * K)) * r := by ring
      _ < 1 := by
        simp only [r]
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith

end FarTopology.InstantonClosed

end
