/-
The whole linearisation, parameters included, in two chart families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation

/-!
# Surjectivity in the parameters and the section does not depend on the chart family

At a fixed point of the strip a change of chart families multiplies the equation of every value
of the parameters by one linear map, the fibre derivative of the change.  So it conjugates the
derivatives in the parameters as it does those in the section, and at a zero the derivative of the
equation in the parameters and the section is onto in one chart family when it is in the other.

## Main results

* `FloerAnalysis.Punctured.IsBoundedChange.fderiv_inl_ae`: the derivatives in the parameters.
* `FloerAnalysis.Punctured.surjective_fderiv_change`: surjectivity in both chart families.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {ξ ξ' : PuncturedSections d hC p}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {ρ ρ' R R' : ℝ} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
  {K : P → ℝ × ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P}

/-- The derivatives in the parameters differ by the fibre derivative of the change. -/
theorem IsBoundedChange.fderiv_inl_ae (hT : IsBoundedChange Φ Ψ' V W' ξ ξ') (hp : 2 < p)
    (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R a b) (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ c, ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K c x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K c x) (x, v))
    (hK' : ∀ c, ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K c x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K c x) (x, v))
    (w : P) :
    ∀ᵐ x ∂puncturedMeasure C, fderiv ℝ (puncturedMap a' b') (c, ξ') (w, 0) x =
      fibreField (GLUA.transition Φ Ψ') (x, rep ξ x)
        (fderiv ℝ (puncturedMap a b) (c, ξ) (w, 0) x) := by
  filter_upwards [fderiv_puncturedMap_ae hp hp' hab' (z := (c, ξ')) ⟨hc, hξ'⟩ (w, 0),
    fderiv_puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, hξ⟩ (w, 0),
    hT.jet_ae_eq hf hf' hsm hsm', Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure C)]
    with x h₁ h₂ h₃ h₄
  obtain ⟨hx, e, e'⟩ := h₃
  have hxs := interior_strip_subset (C := C) hx
  set τ := GLUA.transition Φ Ψ'
  set z₀ : TR.Jet d := (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))
  set Z : TR.Jet d := scaleJet (scale C x) z₀
  set Z' : TR.Jet d := scaleJet (scale C x) (GLUA.transitionJet τ x z₀)
  rw [h₁, h₂, e, e',
    show ((0 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x = 0 from h₄]
  have hb : Z.1 ∈ ball (0 : Fin d → ℂ) ρ :=
    let ⟨_, hr, hle⟩ := hξ
    mem_ball_zero_iff.2 ((hle x).trans_lt hr)
  have hb' : Z'.1 ∈ ball (0 : Fin d → ℂ) ρ' :=
    let ⟨_, hr, hle⟩ := hξ'
    mem_ball_zero_iff.2 (((congrArg norm (hT.eq_rep x hxs)).trans_le (hle x)).trans_lt hr)
  have hline : ∀ Z : TR.Jet d, HasDerivAt (fun r : ℝ => (c + r • w, Z)) (w, (0 : TR.Jet d)) 0 :=
    fun Z => by
      simpa using ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).smul_const w)).prodMk
        (hasDerivAt_const (0 : ℝ) Z)
  have d₁ := (differentiableAt_jetExpr hab hc hxs (z := Z) hb).2.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hline Z) (by simp)
  have d₂ :=
    (differentiableAt_jetExpr hab' hc hxs (z := Z') hb').2.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (hline Z') (by simp)
  refine d₂.unique (((fibreField τ (x, rep ξ x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    d₁).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  show TR.jetExpr a' (scaledZero C b') x (c + r • w, Z') =
    fibreField τ (x, rep ξ x) (TR.jetExpr a (scaledZero C b) x (c + r • w, Z))
  rw [jetExpr_scaleJet, jetExpr_scaleJet,
    jetExpr_change hf hf' (K := K (c + r • w)) (hK _) (hK' _) hxs (hT.mem x hxs), map_smul]
  rfl

/-- **Surjectivity in both chart families.**  At a zero, if the derivative in the parameters and
the section is onto in one chart family it is onto in the other. -/
theorem surjective_fderiv_change (hp : 2 < p) (hp' : p ≠ ⊤) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hT : IsBoundedChange Φ Ψ' V W' ξ ξ')
    (hT' : IsBoundedChange Φ' Ψ V' W ξ' ξ) (hab : IsPuncturedCoeff C U ρ R a b)
    (hab' : IsPuncturedCoeff C U ρ' R' a' b') (hc : c ∈ U)
    (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hK : ∀ c, ∀ x ∈ puncturedStrip C, ∀ v, a x (c, v) = GLUB.chartA Φ (K c x) (x, v) ∧
      b x (c, v) = GLUB.chartB Φ (K c x) (x, v))
    (hK' : ∀ c, ∀ x ∈ puncturedStrip C, ∀ v, a' x (c, v) = GLUB.chartA Φ' (K c x) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (K c x) (x, v))
    (hzero : puncturedMap a b (c, ξ) = 0)
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap a b) (c, ξ))) :
    puncturedMap a' b' (c, ξ') = 0 ∧
      Function.Surjective (fderiv ℝ (puncturedMap a' b') (c, ξ')) := by
  set τ := GLUA.transition Φ Ψ'
  have hinj : ∀ x ∈ puncturedStrip C, Function.Injective (fibreField τ (x, rep ξ x)) :=
    fun x hx => Function.LeftInverse.injective (hT.fibreField_inverse hf hf' hx)
  obtain ⟨G, -, hGe⟩ := exists_changeMap hp hp' hf hf' hT hsm
    fun x hx => hinj x (interior_strip_subset hx)
  obtain ⟨hzero', h0⟩ :=
    hT.eq_zero hp hp' hf hf' hab hab' hc hξ hξ' hsm hsm' (hK c) (hK' c) hzero
  obtain ⟨M, hM⟩ := hT.exists_fieldMap hf hf' hsm
  obtain ⟨M', hM'⟩ := hT'.exists_fieldMap hf' hf hsm'
  refine ⟨hzero', fun f => ?_⟩
  have hMM : M (M' f) = f := by
    refine Lp.ext ?_
    filter_upwards [hM (M' f), hM' f, ae_mem_interior C] with x h₁ h₂ hx
    rw [h₁, h₂]
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective
      (f := (fibreField τ (x, rep ξ x) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))
      (hinj x (interior_strip_subset hx)) (f x)
    refine (congrArg (fun a => fibreField τ (x, rep ξ x)
      (fibreField (GLUA.transition Φ' Ψ) (x, rep ξ' x) a)) hw.symm).trans ?_
    exact (congrArg _ (hT.fibreField_inverse hf hf' (interior_strip_subset hx) w)).trans hw
  obtain ⟨⟨w, δ⟩, hD⟩ := hsurj (M' f)
  refine ⟨(w, G δ), ?_⟩
  set D := fderiv ℝ (puncturedMap a b) (c, ξ)
  set D' := fderiv ℝ (puncturedMap a' b') (c, ξ')
  have hinl : D' (w, 0) = M (D (w, 0)) := Lp.ext <| by
    filter_upwards [hM (D (w, 0)),
      hT.fderiv_inl_ae hp hp' hf hf' hab hab' hc hξ hξ' hsm hsm' hK hK' w] with x h₁ h₂
    exact h₂.trans h₁.symm
  have hinr : D' (0, G δ) = M (D (0, δ)) := Lp.ext <| by
    filter_upwards [fderiv_puncturedMap_inr_ae hp hp' hab' hc hξ' (G δ), hM (D (0, δ)),
      hT.fderiv_ae hp hp' hf hf' hab hab' hc hξ hξ' hsm hsm' (hK c) (hK' c) h0 (hGe δ)]
      with x h₁ h₂ h₃
    exact (h₁.trans h₃).trans h₂.symm
  rw [show ((w, G δ) : P × PuncturedSections d hC p) = (w, 0) + (0, G δ) by simp, map_add, hinl,
    hinr, ← map_add, ← map_add, show ((w, 0) + (0, δ) : P × PuncturedSections d hC p) = (w, δ) by
      simp, hD, hMM]

end FloerAnalysis.Punctured
