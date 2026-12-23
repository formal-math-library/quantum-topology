/-
Two solutions along a segment of data near one solution, with the same start and the same reading,
are equal.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingNearUnique
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterUniqueness

/-!
# Uniqueness of the point of a segment with a given reading

Along a segment of data with fixed frames let `Z` be a solution of one of them, `v` the column of
the parameter along it and `(β i, h i)` readings: the parameter times `β i` plus the pairing with
the path `h i`, orthogonal to the orbits along `Z`.  Where the adjoint equation along `Z` is
solved, up to the paths `h i` with multiples `m i`, by paths of bounded integral pairing with `v`
to `∑ i, m i β i`, and has a solution without forcing for which the pairing exceeds this by one,
two solutions near `Z` with the same start and the same readings are equal, with their parameters.
The radius depends only on the bounds, not on the data or the centre.

* `FarTopology.InstantonClosed.abs_inner_densityGauge_base_le`: the constraint of two solutions,
  moved to a third one near the first.
* `FarTopology.InstantonClosed.eq_zero_of_reading_rows`: uniqueness from the rows.
* `FarTopology.InstantonClosed.exists_radius_eq_of_readings`: uniqueness.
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
  {G G₁ G₂ : ℝ → Form M → Form M} {K₀ K₁ K₂ : ℝ} (hD : IsSliceData e F G K₀)
  {α γ γ₁ γ₂ : Form M} {Z B₁ B₂ : ℝ → Form M}

include hD

omit [T2Space M] in
/-- The linearised field of a solution at its difference to another one is continuous in time. -/
theorem continuous_movingHessian_diffField (hD₁ : IsSliceData e F G₁ K₁)
    (hZ : IsPathSolution e F G α γ Z) (hB : IsPathSolution e F G₁ α γ₁ B₁) :
    Continuous fun t => movingHessian hD.smooth hD.slope t (hZ.1 t)
      (diffField e (hZ.1 t) (hB.1 t)) := by
  set w : ℝ → formFields e := fun t =>
    movingHessian hD.smooth hD.slope t (hZ.1 t) (diffField e (hZ.1 t) (hB.1 t)) +
      (remainderField hD t (hZ.1 t) (hB.1 t) +
        (moverField hD₁ t (hB.1 t) - moverField hD t (hB.1 t)))
  have hw : ∀ t a x, (toPair (w t : PairFields e)).2 a x =
      formVelocity B₁ t a x - formVelocity Z t a x := fun t a x => by
    simp only [w, Submodule.coe_add, Submodule.coe_sub]
    rw [← add_assoc, map_add, Prod.snd_add, map_sub, Prod.snd_sub,
      movingHessian_add_remainderField hD, formVelocity_eq hZ, formVelocity_eq hB]
    simp only [moverField, toPair_toFormFields, Pi.add_apply, Pi.sub_apply, matForm, smul_sub,
      Finset.sum_sub_distrib]
    abel
  have hwc : Continuous w := continuous_induced_rng.2 (continuous_fields
    ((continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (w p.1).2) p.2).symm)
    fun a => (((isSmoothPath_formVelocity hB.2.1) a).continuous.sub
      ((isSmoothPath_formVelocity hZ.2.1) a).continuous).congr fun p => (hw p.1 a p.2).symm)
  exact (hwc.sub (continuous_remainderField_pair hD hD₁ hZ hB)).congr fun t =>
    add_sub_cancel_right _ _

/-- The constraint of two solutions of data with the same frames, moved to connections near the
first of them. -/
theorem abs_inner_densityGauge_base_le (hD₁ : IsSliceData e F G₁ K₁)
    (hD₂ : IsSliceData e F G₂ K₂) (hZc : ∀ t, IsConnection (Z t))
    (hB₁ : IsPathSolution e F G₁ α γ₁ B₁) (hB₂ : IsPathSolution e F G₂ α γ₂ B₂) {κ C K r : ℝ}
    (hκ : 0 < κ) (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZc t) ψ‖)
    (hw : ∀ t x, density hD t x ∈ Icc 0 C) {ν n : ℝ → ℝ}
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS : ∀ t a x,
      ‖moverForm e F G₁ t (B₁ t) a x‖ ≤ ν t ∧ ‖moverForm e F G₂ t (B₂ t) a x‖ ≤ ν t)
    (hν : ∀ t, 0 ≤ ν t) (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K)
    {Y : ℝ → ℝ} (hYd : ∀ t, HasDerivAt Y (ν t * ‖diffField e (hB₁.1 t) (hB₂.1 t)‖) t) {Y₀ : ℝ}
    (hY : Tendsto Y atBot (𝓝 Y₀)) (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hr : 4 * ‖hessianBracket‖ * r ≤ κ) (hd : ∀ t a x, ‖B₁ t a x - Z t a x‖ ≤ r) (t : ℝ)
    (hY0 : 0 ≤ Y t - Y₀) (ψ : functionFields e) :
    |⟪diffField e (hB₁.1 t) (hB₂.1 t),
        scaleForms e (density hD t) (frameGauge (F t) (hZc t) ψ)⟫| ≤
      (2 * (C * (2 * (3 + 2 * ‖hessianBracket‖ / (κ / 2)) + 3) *
          Real.exp ((3 + 2 * ‖hessianBracket‖ / (κ / 2)) * K)) * (Y t - Y₀) +
        2 * C * ‖hessianBracket‖ / κ * r * ‖diffField e (hB₁.1 t) (hB₂.1 t)‖) *
          ‖frameGauge (F t) (hZc t) ψ‖ := by
  have hbr : ∀ s (φ : functionFields e),
      ‖formProj (bracketMap (diffField e (hZc s) (hB₁.1 s)).1 φ.1)‖ ≤
        2 * ‖hessianBracket‖ / κ * r * ‖frameGauge (F s) (hZc s) φ‖ := fun s φ => by
    refine (norm_bracket_function_le hr0 (fun a x => ?_) φ).trans ?_
    · simpa [toPair_diffField] using hd s a x
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_assoc _ ‖φ‖ κ, mul_comm ‖φ‖ κ]
    exact mul_le_mul_of_nonneg_left (hκd s φ) (by positivity)
  have hj : 2 * ‖hessianBracket‖ / κ * r ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ]
    linarith
  have hsplit : ∀ s (φ : functionFields e), frameGauge (F s) (hB₁.1 s) φ =
      frameGauge (F s) (hZc s) φ + formProj (bracketMap (diffField e (hZc s) (hB₁.1 s)).1 φ.1) :=
    fun s φ => frameGauge_diffField (F s) (hZc s) (hB₁.1 s) φ
  have hκd₁ : ∀ s (φ : functionFields e), κ / 2 * ‖φ‖ ≤ ‖frameGauge (F s) (hB₁.1 s) φ‖ :=
    fun s φ => by
      have h1 := norm_le_norm_add_norm_sub' (frameGauge (F s) (hZc s) φ)
        (frameGauge (F s) (hB₁.1 s) φ)
      rw [hsplit s φ, sub_add_cancel_left, norm_neg, ← hsplit s φ] at h1
      linarith [hbr s φ, hκd s φ,
        mul_le_mul_of_nonneg_right hj (norm_nonneg (frameGauge (F s) (hZc s) φ))]
  have h1 : |⟪diffField e (hB₁.1 t) (hB₂.1 t),
      scaleForms e (density hD t) (frameGauge (F t) (hB₁.1 t) ψ)⟫| ≤ _ :=
    abs_inner_densityGauge_le hD₁ hD₂ hB₁ hB₂ (half_pos hκ) hκd₁ hw hV hS hν hn hnK hYd hY hC ψ t
  set u := diffField e (hB₁.1 t) (hB₂.1 t)
  have h2 : ‖frameGauge (F t) (hB₁.1 t) ψ‖ ≤ 2 * ‖frameGauge (F t) (hZc t) ψ‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith [hbr t ψ, norm_nonneg (frameGauge (F t) (hZc t) ψ),
      mul_le_mul_of_nonneg_right hj (norm_nonneg (frameGauge (F t) (hZc t) ψ))]
  have h3 : |⟪u, scaleForms e (density hD t)
      (formProj (bracketMap (diffField e (hZc t) (hB₁.1 t)).1 ψ.1))⟫| ≤
        ‖u‖ * (C * (2 * ‖hessianBracket‖ / κ * r * ‖frameGauge (F t) (hZc t) ψ‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_scaleFields_le _ hC (fun x => abs_le.2
        ⟨(neg_nonpos.2 hC).trans (hw t x).1, (hw t x).2⟩) _).trans
          (mul_le_mul_of_nonneg_left (hbr t ψ) hC)) (norm_nonneg _))
  rw [hsplit, map_add, inner_add_right] at h1
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * (2 * (3 + 2 * ‖hessianBracket‖ / (κ / 2))
    + 3) * Real.exp ((3 + 2 * ‖hessianBracket‖ / (κ / 2)) * K) * (Y t - Y₀) by positivity)
  rw [hsplit] at h4
  rw [abs_le] at h1 h3 ⊢
  rw [add_mul]
  constructor
  · linear_combination h1.1 + h3.2 + h4
  · linear_combination h1.2 + h3.1 + h4

variable {a κ c c₀ C K lo hi ε δ Yb s : ℝ} {y y' μ m ν n : ℝ → ℝ} {ι : Type} [Fintype ι]
  {h : ι → ℝ → formFields e} {β : ι → ℝ} {v b N : ℝ → formFields e}

/-- **The rows give uniqueness**: the instance of uniqueness with vanishing readings. -/
theorem eq_zero_of_reading_rows (hZ : IsPathSolution e F G α γ Z) (ha : 0 < a) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : ∀ t x, density hD t x ∈ Icc a C) (hlh : lo ≤ hi)
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hV : ∀ t x i j, |pathVelocity e F t x i j| ≤ ν t)
    (hS₁ : ∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) (hνc : Continuous ν) (hν : ∀ t, 0 ≤ ν t)
    (hn : ∀ t, HasDerivAt n (ν t) t) (hnK : ∀ t, n t ∈ Icc 0 K)
    (hh : ∀ i, Continuous (h i))
    (horth : ∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, q i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) = ∑ i, q i * β i ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖)
    (hker : ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) - ∑ i, q i • h i t,
          x⟫ + ⟪formProj (hu.fieldPath t),
            movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) - ∑ i, q i * β i = 1 ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ c₀)
    (hvc : Continuous v) (hv0 : ∀ t, t ∉ Icc lo hi → v t = 0)
    (hb : ∀ t, HasDerivAt b
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (b t) + (N t + s • v t)) t)
    (hNc : Continuous N) (hε : 0 ≤ ε) (hN : ∀ t, ‖N t‖ ≤ ε * (‖b t‖ + |s|))
    (hbdd : ∃ S, ∀ t, ‖b t‖ ≤ S)
    (hgauss : ∀ t ψ, |⟪b t, scaleForms e (density hD t) (frameGauge (F t) (hZ.1 t) ψ)⟫| ≤
      (y t + δ * ‖b t‖) * ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hδ : 0 ≤ δ) (hy : ∀ t, y t ∈ Icc 0 Yb) (hyd : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, y' t ≤ μ t * (‖b t‖ + |s|)) (hμ : ∀ t, 0 ≤ μ t) {Km : ℝ}
    (hm : ∀ t, HasDerivAt m (μ t) t) (hmI : ∀ t, m t ∈ Icc 0 Km)
    (hy0 : Tendsto y atBot (𝓝 0))
    (hphase : ∀ i, ∀ᶠ R in atTop, (∫ t in -R..R, ⟪b t, h i t⟫) + β i * s = 0)
    (hDδ : 3 * (√C * (√a)⁻¹ + a⁻¹) * δ < 1)
    (hsmall : ε * (3 * (√C * (√a)⁻¹ + a⁻¹) / (1 - 3 * (√C * (√a)⁻¹ + a⁻¹) * δ) * c + c₀) *
      Real.exp (3 * (√C * (√a)⁻¹ + a⁻¹) / (1 - 3 * (√C * (√a)⁻¹ + a⁻¹) * δ) * Km) < 1) :
    s = 0 ∧ ∀ t, b t = 0 := by
  have hwt : ∀ r x, density hD r x ∈ Icc 0 C := fun r x => ⟨ha.le.trans (hw r x).1, (hw r x).2⟩
  obtain ⟨σ, Ω, hσc, hσ, hσ0, hΦ'⟩ := exists_densityRate_bound hD hwin fun r x => (hwt r x).1
  obtain ⟨u₀, hu₀, q₀, hu₀0, hu₀0', hrow₀, hrow₀', hone, hc₀⟩ := hker
  obtain ⟨p₀'', hp₀, hq₀, -, hud₀, -, -, -, -, -, hp₀0, hp₀'0, hun₀⟩ :=
    weightedPath_regularity hD hZ hC hwt hu₀ hu₀0 hu₀0'
  refine eq_zero_of_adjoint_readings (X := formFields e) (Y := functionFields e)
    (Φ := fun r => scaleFunctions e (density hD r))
    (Φ' := fun r => scaleFunctions e (densityRate hD r)) (σ := σ)
    (κ := κ / √(C + 1)) (lo := lo) (hi := hi)
    (d := fun r => frameGauge (F r) (hZ.1 r))
    (G := fun r => scaleForms e (density hD r) ∘ₗ frameGauge (F r) (hZ.1 r))
    (H := fun r => movingHessian hD.smooth hD.slope r (hZ.1 r))
    ha (div_pos hκ (Real.sqrt_pos.2 (by linarith))) (by positivity) hc hε hδ hDδ
    (fun r φ ψ => inner_scaleFields _ _ _)
    (fun r ψ => inner_scaleFunctions_density_nonneg hD (fun x => (hwt r x).1) ψ) hΦ' hσc hσ hlh
    hσ0 (fun r ψ => div_sqrt_mul_le hD hκ hC (hwt r) ψ (hκd r ψ))
    (fun r ψ => mul_norm_sq_le_inner_density hD (fun x => (hw r x).1) _)
    (fun r ψ => hasDerivAt_frameGauge hD hZ ψ r)
    (exists_lipschitz_frameGauge hD hZ hκ hκd hV hS₁ hνc hν hn hnK)
    (fun r u η hη => exists_density_decomp hD ha hw _ u hη) hh horth ?_ hp₀ hq₀ hud₀ hrow₀
    hrow₀' hp₀0 hp₀'0 hun₀ hc₀ hvc hv0 hone hb hNc hN hbdd hgauss hy hyd hy' hμ hm hmI hy0
    hphase hsmall
  intro ρ f l r hlr hρ hρs
  obtain ⟨w, hw', q, hw0, hw0', hrow, hrow', hpair, hint⟩ := hadj ρ f l r hlr hρ hρs
  obtain ⟨p'', hp, hq, hr, hu, hp', hp'', he, hd, hG, hp0, hp'0, hu0⟩ :=
    weightedPath_regularity hD hZ hC hwt hw' hw0 hw0'
  exact ⟨_, _, p'', _, _, q, hp, hq, hr, hu, hp', hp'', he, hd, hG, hrow, hrow', hp0, hp'0, hu0,
    hpair, hint⟩

omit hD in
/-- **Uniqueness with the same readings.**  There is a radius, depending only on the bounds, such
that two solutions of data with the same frames within it of a third solution, with the same
start and the same readings, are equal with their parameters.  The parameters enter through their
difference `s`: the data of the two differ at the second solution by `s v` and the linearised
fields at the first and at the centre differ, both up to the radius, relative to the difference.
The bounds are those of the remainder, the density, the gauge action, the adjoint solutions and
the rate. -/
theorem exists_radius_eq_of_readings {a κ c c₀ C K K₁ K₃ K₄ : ℝ} (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hK₄ : 0 ≤ K₄) (ha : 0 < a) (hκ : 0 < κ) (hc : 0 ≤ c) (hc₀0 : 0 ≤ c₀) (hC : 0 ≤ C) :
    ∃ r₁ > 0, ∀ {F : ℝ → OrientedFrame o} {G G₁ G₂ : ℝ → Form M → Form M} {K₀ K₂ : ℝ}
      (hD : IsSliceData e F G K₀) (hD₁ : IsSliceData e F G₁ K₁) (hD₂ : IsSliceData e F G₂ K₂)
      {lo hi : ℝ}, lo ≤ hi → (∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) →
    (∀ t x, density hD t x ∈ Icc a C) →
    ∀ {α γ γ₁ γ₂ : Form M} {Z B₁ B₂ : ℝ → Form M} (hZ : IsPathSolution e F G α γ Z)
      (hB₁ : IsPathSolution e F G₁ α γ₁ B₁) (hB₂ : IsPathSolution e F G₂ α γ₂ B₂),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e) (β : ι → ℝ), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, frameGauge (F t) (hZ.1 t) ψ⟫ = 0) →
    ∀ (v : ℝ → formFields e), Continuous v → (∀ t, t ∉ Icc lo hi → v t = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f - ∑ i, q i • h i t,
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) = ∑ i, q i * β i ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    (∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : ι → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) - ∑ i, q i • h i t,
          x⟫ + ⟪formProj (hu.fieldPath t),
            movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) - ∑ i, q i * β i = 1 ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ c₀) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) → (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) →
    (∀ t a x, ‖moverForm e F G t (Z t) a x‖ ≤ ν t) →
    (∀ t a x, ‖moverForm e F G₁ t (B₁ t) a x‖ ≤ ν t ∧ ‖moverForm e F G₂ t (B₂ t) a x‖ ≤ ν t) →
    ∀ {r s : ℝ}, 0 < r → r ≤ r₁ →
    (∀ t a x, ‖B₁ t a x - Z t a x‖ ≤ r ∧ ‖B₂ t a x - Z t a x‖ ≤ r) →
    (∀ t, ‖moverField hD₂ t (hB₂.1 t) - moverField hD₁ t (hB₂.1 t) - s • v t‖ ≤
      K₃ * r * (|s| + ‖diffField e (hB₁.1 t) (hB₂.1 t)‖)) →
    (∀ t, ‖movingHessian hD₁.smooth hD₁.slope t (hB₁.1 t) (diffField e (hB₁.1 t) (hB₂.1 t)) -
        movingHessian hD.smooth hD.slope t (hZ.1 t) (diffField e (hB₁.1 t) (hB₂.1 t))‖ ≤
      K₄ * r * ‖diffField e (hB₁.1 t) (hB₂.1 t)‖) →
    (∀ i, ∀ᶠ R in atTop,
      (∫ t in -R..R, ⟪diffField e (hB₁.1 t) (hB₂.1 t), h i t⟫) + β i * s = 0) →
    s = 0 ∧ B₂ = B₁ := by
  let Q := C * (2 * (3 + 2 * ‖hessianBracket‖ / (κ / 2)) + 3) *
    Real.exp ((3 + 2 * ‖hessianBracket‖ / (κ / 2)) * K)
  let D₀ := 3 * (√C * (√a)⁻¹ + a⁻¹)
  have hQ0 : 0 ≤ Q := by positivity
  have hD₀0 : 0 < D₀ := by positivity
  let E := 2 * K₁ + K₄ + K₃
  let j := 2 * C * ‖hessianBracket‖ / κ
  let q := E * (2 * D₀ * c + c₀) * Real.exp (2 * D₀ * (2 * Q * K)) + 2 * D₀ * j +
    4 * ‖hessianBracket‖ / κ
  have hq0 : 0 ≤ q := by positivity
  refine ⟨1 / (q + 1), by positivity, fun {F G G₁ G₂ K₀ K₂} hD hD₁ hD₂ {lo hi} hlh hwin hw
    {α γ γ₁ γ₂ Z B₁ B₂} hZ hB₁ hB₂ hκd {ι} _ h β hh horth v hvc hv0 hadj hker ν n hν hν0 hn hnK hV
    hSZ hS {r s} hr0 hr hsup hcol hHess hphase => ?_⟩
  have hqr : q * r < 1 := by
    rw [le_div_iff₀ (by linarith)] at hr
    linarith
  have hj0 : 0 ≤ j := by positivity
  have hmain0 : 0 ≤ E * (2 * D₀ * c + c₀) * Real.exp (2 * D₀ * (2 * Q * K)) := by positivity
  have hB0 : 0 ≤ 4 * ‖hessianBracket‖ / κ := by positivity
  have hr₁ : 4 * ‖hessianBracket‖ * r ≤ κ := by
    have h1 : 4 * ‖hessianBracket‖ / κ * r ≤ 1 := by
      linarith [mul_nonneg hmain0 hr0.le, mul_nonneg (mul_nonneg hD₀0.le hj0) hr0.le]
    rwa [div_mul_eq_mul_div, div_le_one hκ] at h1
  have hr₂ : D₀ * (j * r) ≤ 1 / 2 := by
    linarith [mul_nonneg hmain0 hr0.le, mul_nonneg hB0 hr0.le]
  -- the difference
  let b : ℝ → formFields e := fun t => diffField e (hB₁.1 t) (hB₂.1 t)
  let N : ℝ → formFields e := fun t => remainderField hD₁ t (hB₁.1 t) (hB₂.1 t) +
    (moverField hD₂ t (hB₂.1 t) - moverField hD₁ t (hB₂.1 t) - s • v t) +
    (movingHessian hD₁.smooth hD₁.slope t (hB₁.1 t) (b t) -
      movingHessian hD.smooth hD.slope t (hZ.1 t) (b t))
  have hbd : ∀ t, HasDerivAt b
      (movingHessian hD.smooth hD.slope t (hZ.1 t) (b t) + (N t + s • v t)) t := fun t =>
    (hasDerivAt_diffField_pair hD₁ hD₂ hB₁ hB₂ t).congr_deriv (by simp only [N, b]; abel)
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hbd t).continuousAt
  have hd : ∀ t a x, ‖B₂ t a x - B₁ t a x‖ ≤ 2 * r := fun t a x => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z t a x) _).trans ?_
    rw [norm_sub_rev (Z t a x)]
    linarith [(hsup t a x).1, (hsup t a x).2]
  let S₀ := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * (2 * r)
  have hbS : ∀ t, ‖b t‖ ≤ S₀ := fun t => by
    rw [Submodule.coe_norm]
    refine norm_fields_le _ (by positivity) fun x => ?_
    rw [toPair_diffField]
    exact ⟨by simpa using hr0.le, fun a => hd t a x⟩
  have hN : ∀ t, ‖N t‖ ≤ E * r * (‖b t‖ + |s|) := fun t => by
    refine (norm_add₃_le).trans ((add_le_add (add_le_add (hD₁.remainder t (B₁ t) (B₂ t - B₁ t)
      (hB₁.1 t) (by simpa [sub_eq_add_neg] using (hB₂.1 t).add ((hB₁.1 t).smul (-1))) (2 * r)
      (by positivity) (fun a x => hd t a x) _) (hcol t)) (hHess t)).trans ?_)
    change K₁ * (2 * r) * ‖b t‖ + K₃ * r * (|s| + ‖b t‖) + K₄ * r * ‖b t‖ ≤ _
    have := mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hK₁) hK₄) hr0.le)
      (abs_nonneg s)
    linarith
  have hNc : Continuous N := by
    have hsub : ∀ t, b t = diffField e (hZ.1 t) (hB₂.1 t) - diffField e (hZ.1 t) (hB₁.1 t) :=
      fun t => formFields_ext <| by simp [b, toPair_diffField]
    refine (((continuous_remainderField_pair hD₁ hD₂ hB₁ hB₂).sub (hvc.const_smul s)).add
      ((continuous_movingHessian_diffField hD₁ hD₂ hB₁ hB₂).sub
        ((continuous_movingHessian_diffField hD hD₂ hZ hB₂).sub
          (continuous_movingHessian_diffField hD hD₁ hZ hB₁)))).congr fun t => ?_
    simp only [N, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [show diffField e (hB₁.1 t) (hB₂.1 t) = b t from rfl, hsub t, map_sub, map_sub]
    abel
  -- the primitive of the rate times the difference
  obtain ⟨Y, Y₀, hYd, hY, hYI⟩ := exists_primitive_mul (f := fun t => ‖b t‖) hν hν0 hbc.norm
    (fun t => ⟨norm_nonneg _, hbS t⟩) hn hnK
  have h2Q : 0 ≤ 2 * Q := by positivity
  have hden : 1 / 2 ≤ 1 - D₀ * (j * r) := by linarith
  have hD' : D₀ / (1 - D₀ * (j * r)) ≤ 2 * D₀ := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hden (mul_nonneg zero_le_two hD₀0.le)]
  have hK0 : 0 ≤ K := (hnK 0).1.trans (hnK 0).2
  have hzero := eq_zero_of_reading_rows hD hZ ha hκ hc hC hw hlh hwin hκd hV hSZ hν hν0 hn hnK hh
    horth hadj hker hvc hv0 hbd hNc (ε := E * r) (by positivity) hN ⟨S₀, hbS⟩
    (y := fun t => 2 * Q * (Y t - Y₀)) (δ := j * r)
    (fun t ψ => abs_inner_densityGauge_base_le hD hD₁ hD₂ hZ.1 hB₁ hB₂ hκ hκd
      (fun t x => ⟨ha.le.trans (hw t x).1, (hw t x).2⟩) hV hS hν0 hn hnK hYd hY hC hr0.le hr₁
      (fun t a x => (hsup t a x).1) t (hYI t).1 ψ)
    (by positivity) (Yb := 2 * Q * (S₀ * K)) (fun t => ⟨mul_nonneg h2Q (hYI t).1,
      mul_le_mul_of_nonneg_left (hYI t).2 h2Q⟩)
    (fun t => ((hYd t).sub_const _).const_mul (2 * Q)) (μ := fun t => 2 * Q * ν t)
    (m := fun t => 2 * Q * n t) (Km := 2 * Q * K)
    (fun t => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg s))
        (mul_nonneg h2Q (hν0 t)))
    (fun t => mul_nonneg h2Q (hν0 t)) (fun t => (hn t).const_mul (2 * Q))
    (fun t => ⟨mul_nonneg h2Q (hnK t).1, mul_le_mul_of_nonneg_left (hnK t).2 h2Q⟩)
    (by simpa using (hY.sub_const Y₀).const_mul (2 * Q)) hphase (by linarith) ?_
  · refine ⟨hzero.1, funext fun t => ?_⟩
    have h' := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) (hzero.2 t)
    simp only [b, toPair_diffField, ZeroMemClass.coe_zero, map_zero, Prod.snd_zero] at h'
    exact sub_eq_zero.1 h'
  · calc E * r * (D₀ / (1 - D₀ * (j * r)) * c + c₀) *
          Real.exp (D₀ / (1 - D₀ * (j * r)) * (2 * Q * K))
        ≤ E * r * (2 * D₀ * c + c₀) * Real.exp (2 * D₀ * (2 * Q * K)) := by gcongr
      _ = E * (2 * D₀ * c + c₀) * Real.exp (2 * D₀ * (2 * Q * K)) * r := by ring
      _ < 1 := by linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD₀0.le) hj0) hr0.le,
            mul_nonneg hB0 hr0.le]

end FarTopology.InstantonClosed

end
