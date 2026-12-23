/-
Regularity of a rectangle with free height does not depend on the chart family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEquationDerivative
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTransition

/-!
# The equation of rectangles of nearby heights in two chart families

At a point of the strip the equation of the rectangles of the heights `h + δ` is the expression
of the punctured strip with `δ χ'` times `∂ξ/∂s` added.  This last term also changes by the fibre
derivative of a change of charts, as it is the change at the zero structure.  So at a zero the
derivatives of the two equations in the parameters, the height and the section are conjugate,
and the derivative is bijective in one chart family exactly when it is in the other.

## Main definitions

* `FloerAnalysis.bandExpr`: the expression with the weighted term.

## Main results

* `FloerAnalysis.fderiv_rectangleEquation_ae`: the derivative of the equation is pointwise.
* `FloerAnalysis.exists_band_conjugation`: the conjugation.
* `FloerAnalysis.IsRectangleChart.bijective_fderiv_rectangleEquation_change`: bijectivity at the
  two sections of one rectangle.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff IsBoundedChange
  scaledZero scaleJet scale fibreField fieldJet rep)

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The expression with the term `δ w(t)` times `∂ξ/∂s` added, `δ` the last parameter. -/
def bandExpr (w : ℝ → ℝ) (a : TR.LeadCoeff d (P × ℝ)) (b : TR.ZeroCoeff d (P × ℝ)) (x : ℝ × ℝ)
    (z : (P × ℝ) × TR.Jet d) : Fin d → ℂ :=
  TR.jetExpr a b x z + (z.1.2 * w x.2) • z.2.2.1

section Expr

variable {C : Finset ℝ} {U : Set (P × ℝ)} {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)}
  {b : TR.ZeroCoeff d (P × ℝ)} {w : ℝ → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The stored expression is the scale times the classical one. -/
theorem bandExpr_scaleJet (x : ℝ × ℝ) (c : P × ℝ) (z : TR.Jet d) :
    bandExpr w a (scaledZero C b) x (c, scaleJet (scale C x) z) =
      scale C x • bandExpr w a b x (c, z) := by
  rw [bandExpr, bandExpr, Punctured.jetExpr_scaleJet, smul_add, Punctured.scaleJet_apply,
    smul_comm (scale C x)]

/-- The stored expression is differentiable, and so is its derivative computed. -/
theorem hasFDerivAt_bandExpr (hab : IsPuncturedCoeff C U ρ R a b) {x : ℝ × ℝ}
    (hx : x ∈ Punctured.puncturedStrip C) {z : (P × ℝ) × TR.Jet d} (hc : z.1 ∈ U)
    (hz : z.2.1 ∈ ball (0 : Fin d → ℂ) ρ) :
    DifferentiableAt ℝ (bandExpr w a (scaledZero C b) x) z ∧
      ∀ v : (P × ℝ) × TR.Jet d, fderiv ℝ (bandExpr w a (scaledZero C b) x) z v =
        fderiv ℝ (TR.jetExpr a (scaledZero C b) x) z v +
          (v.1.2 • w x.2 • z.2.2.1 + z.1.2 • w x.2 • v.2.2.1) := by
  obtain ⟨c, j⟩ := z
  set π : (P × ℝ) × TR.Jet d →L[ℝ] ℝ := (snd ℝ P ℝ).comp (fst ℝ (P × ℝ) (TR.Jet d))
  set N : (P × ℝ) × TR.Jet d →L[ℝ] (Fin d → ℂ) := w x.2 • ((fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    ((snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp (snd ℝ (P × ℝ) (TR.Jet d))))
  have h₂ : HasFDerivAt (fun q : (P × ℝ) × TR.Jet d => π q • N q)
      (π (c, j) • N + π.smulRight (N (c, j))) (c, j) :=
    π.hasFDerivAt.smul N.hasFDerivAt
  have he : bandExpr w a (scaledZero C b) x =
      fun q => TR.jetExpr a (scaledZero C b) x q + π q • N q :=
    funext fun q => congrArg (TR.jetExpr a (scaledZero C b) x q + ·) (mul_smul _ _ _)
  have h := (Punctured.differentiableAt_jetExpr hab hc hx hz).2.hasFDerivAt.fun_add h₂
  rw [he, h.fderiv]
  exact ⟨h.differentiableAt, fun v =>
    congrArg (fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c, j) v + ·) (add_comm _ _)⟩

end Expr

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {h : ℝ}
  {J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- **The change of the expression of rectangles.**  It is multiplied by the fibre derivative of
the change of charts. -/
theorem bandExpr_change (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    {x : ℝ × ℝ} (c : P × ℝ) {j : TR.Jet d} (hj : (x, j.1) ∈ GLUA.transitionDomain Φ V W') :
    bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ' J) (rectangleZero h Φ' J) x
        (c, GLUA.transitionJet (GLUA.transition Φ Ψ') x j) =
      fibreField (GLUA.transition Φ Ψ') (x, j.1)
        (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (rectangleZero h Φ J) x (c, j)) := by
  have t₁ := GLUA.chart_expression_transition hf hf'
    (fun _ => J c.1 (rectanglePoint h c.2 x)) hj j.2.1 j.2.2
  have t₀ := GLUA.chart_expression_transition hf hf' (fun _ _ => 0) hj j.2.1 j.2.2
  have hA : ∀ (F : (ℝ × ℝ) × (Fin d → ℂ) → X) (q : (ℝ × ℝ) × (Fin d → ℂ)),
      GLUB.chartA F (fun _ _ => 0) q = 0 := fun F q => by
    ext1 v
    simp [GLUB.chartA, GLUB.flatPath]
    exact map_zero _
  simp only [hA, zero_apply, add_zero] at t₀
  set τ := GLUA.transition Φ Ψ'
  have hL : ∀ v, fderiv ℝ τ (x, j.1) (0, v) = fibreField τ (x, j.1) v := fun v => rfl
  rw [hL] at t₀ t₁
  set κ := c.2 * deriv (rectangleBandWeight h) x.2 with hκ
  have key := congrArg₂ (fun u v => u + κ • v) t₁ t₀
  rw [← map_smul, ← map_add] at key
  simp only [bandExpr, TR.jetExpr, rectangleLead, rectangleZero, GLUA.transitionJet, ← hκ]
  refine Eq.trans ?_ (key.trans (congrArg _ ?_))
  · simp only [smul_add]
    abel
  · simp only [smul_add]
    abel

/-- At a zero the derivatives of the stored expressions in two chart families correspond. -/
theorem fderiv_bandExpr_change {C : Finset ℝ} {U : Set (P × ℝ)} {ρ ρ' R R' : ℝ} {z : P × ℝ}
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff C U ρ' R' (rectangleLead h Φ' J) (rectangleZero h Φ' J)) (hc : z ∈ U)
    {x : ℝ × ℝ} (hx : x ∈ Punctured.puncturedStrip C) {j : TR.Jet d}
    (hm : (x, j.1) ∈ GLUA.transitionDomain Φ V W') (hb : j.1 ∈ ball (0 : Fin d → ℂ) ρ)
    (hb' : GLUA.transition Φ Ψ' (x, j.1) ∈ ball (0 : Fin d → ℂ) ρ')
    (h0 : bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (rectangleZero h Φ J) x (z, j) = 0)
    (dz : P × ℝ) (η : TR.Jet d) :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ' J)
        (scaledZero C (rectangleZero h Φ' J)) x)
        (z, scaleJet (scale C x) (GLUA.transitionJet (GLUA.transition Φ Ψ') x j))
        (dz, scaleJet (scale C x)
          (fderiv ℝ (GLUA.transitionJet (GLUA.transition Φ Ψ') x) j η)) =
      fibreField (GLUA.transition Φ Ψ') (x, j.1)
        (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
          (scaledZero C (rectangleZero h Φ J)) x)
          (z, scaleJet (scale C x) j) (dz, scaleJet (scale C x) η)) := by
  set τ := GLUA.transition Φ Ψ'
  set O := GLUA.transitionDomain Φ V W'
  have hO : IsOpen O := GLUA.isOpen_transitionDomain hf hf'
  have hτ : ContDiffOn ℝ ∞ τ O := GLUA.contDiffOn_transition hf hf'
  set σ := scale C x
  set w := deriv (rectangleBandWeight h)
  have hE := (hasFDerivAt_bandExpr (w := w) hab hx (z := (z, scaleJet σ j)) hc hb).1
  have hE' := (hasFDerivAt_bandExpr (w := w) hab' hx
    (z := (z, scaleJet σ (GLUA.transitionJet τ x j))) hc hb').1
  have hg : HasFDerivAt (fun q : (P × ℝ) × TR.Jet d =>
      (q.1, scaleJet σ (GLUA.transitionJet τ x q.2))) _ (z, j) :=
    hasFDerivAt_fst.prodMk ((scaleJet σ).hasFDerivAt.comp (z, j)
      (HasFDerivAt.comp (f := Prod.snd) (z, j)
        (GLUA.fderiv_transitionJet hO hτ (x := x) (z := j) hm).1.hasFDerivAt hasFDerivAt_snd))
  have hs : HasFDerivAt (fun q : (P × ℝ) × TR.Jet d => (q.1, scaleJet σ q.2)) _ (z, j) :=
    hasFDerivAt_fst.prodMk ((scaleJet σ).hasFDerivAt.comp (z, j) hasFDerivAt_snd)
  have hπ : Continuous fun q : (P × ℝ) × TR.Jet d => (x, q.2.1) := by fun_prop
  have hπd : DifferentiableAt ℝ (fun q : (P × ℝ) × TR.Jet d => (x, q.2.1)) (z, j) := by fun_prop
  have hG : ContDiffOn ℝ ∞ (fibreField τ) O :=
    (hτ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const
  have hL : DifferentiableAt ℝ (fun q : (P × ℝ) × TR.Jet d => fibreField τ (x, q.2.1)) (z, j) :=
    DifferentiableAt.comp (g := fibreField τ) (z, j)
      ((hG.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)) hπd
  have hev : (fun q : (P × ℝ) × TR.Jet d =>
        bandExpr w (rectangleLead h Φ' J) (scaledZero C (rectangleZero h Φ' J)) x
          (q.1, scaleJet σ (GLUA.transitionJet τ x q.2))) =ᶠ[𝓝 (z, j)]
      fun q => fibreField τ (x, q.2.1)
        (bandExpr w (rectangleLead h Φ J) (scaledZero C (rectangleZero h Φ J)) x
          (q.1, scaleJet σ q.2)) :=
    mem_of_superset ((hO.preimage hπ).mem_nhds hm) fun q hq => by
      show bandExpr w _ _ x (q.1, scaleJet σ (GLUA.transitionJet τ x q.2)) =
        fibreField τ (x, q.2.1) (bandExpr w _ _ x (q.1, scaleJet σ q.2))
      rw [bandExpr_scaleJet, bandExpr_change hf hf' _ hq, bandExpr_scaleJet, map_smul]
  have key := congrArg (fun T : (P × ℝ) × TR.Jet d →L[ℝ] (Fin d → ℂ) => T (dz, η))
    (((hE'.hasFDerivAt.comp (z, j) hg).congr_of_eventuallyEq hev.symm).unique
      (hL.hasFDerivAt.clm_apply (hE.hasFDerivAt.comp (z, j) hs)))
  have hz0 : bandExpr w (rectangleLead h Φ J) (scaledZero C (rectangleZero h Φ J)) x
      (z, scaleJet σ j) = 0 := by
    rw [bandExpr_scaleJet, h0, smul_zero]
  simpa [hz0] using key

variable {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)] [FiniteDimensional ℝ P]
  {U : Set (P × ℝ)} {ρ ρ' R R' : ℝ} {c : P} {δ : ℝ} {ξ ξ' : PuncturedSections d hC p}

/-- The equation of rectangles and its derivative are pointwise. -/
theorem fderiv_rectangleEquation_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hh : 0 < h)
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hc : (c, δ) ∈ U) (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) :
    (rectangleEquation h Φ J ((c, δ), ξ) =ᵐ[puncturedMeasure C] fun x =>
      bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (scaledZero C (rectangleZero h Φ J)) x
        ((c, δ), (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) ∧
    ∀ (dz : P × ℝ) (η : PuncturedSections d hC p),
      fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ) (dz, η) =ᵐ[puncturedMeasure C] fun x =>
        fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
            (scaledZero C (rectangleZero h Φ J)) x)
          ((c, δ), (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x)
          (dz, (η : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have hw : Continuous (deriv (rectangleBandWeight h)) := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨B, -, hB⟩ := exists_bound_deriv_bandWeight hh
  have hz : ((c, δ), ξ) ∈ puncturedDomain (p := p) U ρ := ⟨hc, hξ⟩
  refine ⟨?_, fun ⟨r, t⟩ η => ?_⟩
  · filter_upwards [Lp.coeFn_add (puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J)
        ((c, δ), ξ)) (δ • bandTerm (deriv (rectangleBandWeight h)) ξ),
      Lp.coeFn_smul δ (bandTerm (deriv (rectangleBandWeight h)) ξ), coeFn_bandTerm hw hB ξ,
      Punctured.puncturedMap_ae hp hp' hab hz] with x h₁ h₂ h₃ h₄
    simp only [rectangleEquation]
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply,
      h₃, h₄, smul_smul]
    rfl
  have hd := ((Punctured.contDiffOn_puncturedMap (hC := hC) (p := p) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_rectangleEquation_apply hd]
  filter_upwards [Lp.coeFn_add
      (fderiv ℝ (puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J)) ((c, δ), ξ) ((r, t), η))
      (t • bandTerm (deriv (rectangleBandWeight h)) ξ + δ • bandTerm (deriv (rectangleBandWeight h)) η),
    Lp.coeFn_add (t • bandTerm (deriv (rectangleBandWeight h)) ξ) (δ • bandTerm (deriv (rectangleBandWeight h)) η),
    Lp.coeFn_smul t (bandTerm (deriv (rectangleBandWeight h)) ξ),
    Lp.coeFn_smul δ (bandTerm (deriv (rectangleBandWeight h)) η), coeFn_bandTerm hw hB ξ,
    coeFn_bandTerm hw hB η, Punctured.fderiv_puncturedMap_ae hp hp' hab hz ((r, t), η),
    Punctured.ae_mem_puncturedStrip C, Punctured.rep_ae_eq ξ]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hx hr
  obtain ⟨r', hr', hle⟩ := hξ
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₅, h₆, h₇]
  exact ((hasFDerivAt_bandExpr hab hx (z := ((c, δ), _)) hc
    (mem_ball_zero_iff.2 (((congrArg norm hr).trans_le (hle x)).trans_lt hr'))).2
      ((r, t), _)).symm

/-- **The conjugation.**  At a zero the change of charts conjugates the derivatives in the
parameters, the height and the section, by an injective map of sections and a surjective map of
`L^p`. -/
theorem exists_band_conjugation (hp : 2 < p) (hp' : p ≠ ⊤) (hh : 0 < h)
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hT : IsBoundedChange Φ Ψ' V W' ξ ξ') (hT' : IsBoundedChange Φ' Ψ V' W ξ' ξ)
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff C U ρ' R' (rectangleLead h Φ' J) (rectangleZero h Φ' J))
    (hc : (c, δ) ∈ U) (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r) (hξ' : ∃ r < ρ', ∀ x, ‖rep ξ' x‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip))
    (hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip))
    (hzero : rectangleEquation h Φ J ((c, δ), ξ) = 0) :
    rectangleEquation h Φ' J ((c, δ), ξ') = 0 ∧
      ∃ (G : PuncturedSections d hC p →ₗ[ℝ] PuncturedSections d hC p)
        (M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure C)),
        Function.Injective G ∧ Function.Surjective M ∧ ∀ (dz : P × ℝ) η,
          fderiv ℝ (rectangleEquation h Φ' J) ((c, δ), ξ') (dz, G η) =
            M (fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ) (dz, η)) := by
  set τ := GLUA.transition Φ Ψ'
  set O := GLUA.transitionDomain Φ V W'
  have hO : IsOpen O := GLUA.isOpen_transitionDomain hf hf'
  have hτ : ContDiffOn ℝ ∞ τ O := GLUA.contDiffOn_transition hf hf'
  have hinj : ∀ x ∈ Punctured.puncturedStrip C, Function.Injective (fibreField τ (x, rep ξ x)) :=
    fun x hx => Function.LeftInverse.injective (hT.fibreField_inverse hf hf' hx)
  obtain ⟨G, hG, hGe⟩ := Punctured.exists_changeMap hp hp' hf hf' hT hsm
    fun x hx => hinj x (Punctured.interior_strip_subset hx)
  obtain ⟨M, hM⟩ := hT.exists_fieldMap hf hf' hsm
  obtain ⟨M', hM'⟩ := hT'.exists_fieldMap hf' hf hsm'
  obtain ⟨hval, hder⟩ := fderiv_rectangleEquation_ae hp hp' hh hab hc hξ
  obtain ⟨hval', hder'⟩ := fderiv_rectangleEquation_ae hp hp' hh hab' hc hξ'
  have h0 : ∀ᵐ x ∂puncturedMeasure C,
      bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (rectangleZero h Φ J) x
        ((c, δ), (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1))) = 0 := by
    rw [hzero] at hval
    filter_upwards [hval, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C),
      hT.jet_ae_eq hf hf' hsm hsm'] with x h₁ h₂ h₃
    have h₀ := h₁.symm.trans h₂
    rw [h₃.2.1, bandExpr_scaleJet, Pi.zero_apply, smul_eq_zero] at h₀
    exact h₀.resolve_left (Punctured.scale_spec C x).1.ne'
  refine ⟨Lp.ext ?_, G, M, hG, fun f => ⟨M' f, Lp.ext ?_⟩, fun dz η => Lp.ext ?_⟩
  · filter_upwards [hval', h0, hT.jet_ae_eq hf hf' hsm hsm',
      Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, h₃.2.2, bandExpr_scaleJet, bandExpr_change hf hf' _
      (hT.mem x (Punctured.interior_strip_subset h₃.1)), h₂, map_zero, smul_zero]
    rfl
  · filter_upwards [hM (M' f), hM' f, Punctured.ae_mem_interior C] with x h₁ h₂ hx
    rw [h₁, h₂]
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective
      (f := (fibreField τ (x, rep ξ x) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)))
      (hinj x (Punctured.interior_strip_subset hx)) (f x)
    refine (congrArg (fun e => fibreField τ (x, rep ξ x)
      (fibreField (GLUA.transition Φ' Ψ) (x, rep ξ' x) e)) hv.symm).trans ?_
    exact (congrArg _
      (hT.fibreField_inverse hf hf' (Punctured.interior_strip_subset hx) v)).trans hv
  filter_upwards [hder' dz (G η), hder dz η, hM (fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ)
      (dz, η)), hGe η, hT.jet_ae_eq hf hf' hsm hsm', h0] with x h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨hx, e, e'⟩ := h₅
  have hxs := Punctured.interior_strip_subset (C := C) hx
  obtain ⟨η₀, eη⟩ : ∃ η₀, (η : Lp (TR.Jet d) p (puncturedMeasure C)) x =
      scaleJet (scale C x) η₀ :=
    ⟨_, (Punctured.scaleJet_inv (Punctured.scale_spec C x).1.ne' _).symm⟩
  have eG := (h₄.trans (congrArg (fieldJet _ _) eη)).trans (Punctured.fieldJet_scaleJet hO hτ
    ((hsm.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp))
    (hT.mem x hxs) (scale C x) η₀)
  rw [h₁, h₃, h₂, e, e', eG, eη]
  have hb : rep ξ x ∈ ball (0 : Fin d → ℂ) ρ :=
    let ⟨_, hr, hle⟩ := hξ
    mem_ball_zero_iff.2 ((hle x).trans_lt hr)
  have hb' : τ (x, rep ξ x) ∈ ball (0 : Fin d → ℂ) ρ' :=
    let ⟨_, hr, hle⟩ := hξ'
    mem_ball_zero_iff.2 (((congrArg norm (hT.eq_rep x hxs)).trans_le (hle x)).trans_lt hr)
  exact fderiv_bandExpr_change hf hf' hab hab' hc hxs
    (j := (rep ξ x, fderiv ℝ (rep ξ) x (1, 0), fderiv ℝ (rep ξ) x (0, 1)))
    (hT.mem x hxs) hb hb' h₆ dz η₀

variable {Ta Tb Tc Td : Set X} {x y z v : X} {hC : IsSpaced ({0, h} : Finset ℝ)}
  {ξ ξ' : PuncturedSections d hC p}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The section of a moved rectangle is smooth in the open strip when the rectangle is smooth
there. -/
theorem IsRectangleChart.contDiffOn_rep_band
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hξ : IsBandSection h Φ ρ δ (rep ξ) u)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) openStrip) :
    ContDiffOn ℝ ∞ (rep ξ) openStrip := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  have key : ∀ q ∈ openStrip, (q, stripForm u (bandPoint h δ q)) ∈ W ∧
      Ψ (q, stripForm u (bandPoint h δ q)) = rep ξ q := fun q hq => by
    have hq' := openStrip_subset_rectangleStrip h hq
    rw [hξ.2 q hq']
    exact H.left_inv (q, rep ξ q)
      (H.subset_source ⟨hq', mem_ball_zero_iff.2 ((hle q hq').trans_lt hr)⟩)
  refine contMDiffOn_iff_contDiffOn.1 ((H.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk
    (hs.comp ((contDiff_bandPoint h).comp (contDiff_prodMk_right δ)).contMDiff.contMDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩)) fun q hq => (key q hq).1).congr
        fun q hq => (key q hq).2.symm)

/-- **Regularity with free height does not depend on the chart family.**  At two sections of one
rectangle, a zero in one family with bijective derivative in the parameters, the height and the
section is one in the other. -/
theorem IsRectangleChart.bijective_fderiv_rectangleEquation_change [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {R₁ R₂ S : ℝ}
    (H' : IsRectangleChart Ta Tb Tc Td h x y z v Φ' Ψ' V' W' ρ' S) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R₁ (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ' R₂ (rectangleLead h Φ' J)
      (rectangleZero h Φ' J)) (hc : (c, δ) ∈ U) {u : C(closedBall (0 : ℂ) 1, X)} {k : ℝ}
    {Ju : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hu : IsSmoothRectangle Ta Tb Tc Td Ju x y z v k u)
    (hξ : IsBandSection h Φ ρ δ (rep ξ) u) (hξ' : IsBandSection h Φ' ρ' δ (rep ξ') u)
    (hzero : rectangleEquation h Φ J ((c, δ), ξ) = 0)
    (hbij : Function.Bijective (fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ))) :
    rectangleEquation h Φ' J ((c, δ), ξ') = 0 ∧
      Function.Bijective (fderiv ℝ (rectangleEquation h Φ' J) ((c, δ), ξ')) := by
  have hb := hξ.exists_norm_le
  have hb' := hξ'.exists_norm_le
  have hs := contMDiffOn_stripForm_openStrip (u := u) (hu.2.2.smooth.mono fun w hw =>
    ⟨ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners k) hw⟩)
  have heq : ∀ q ∈ rectangleStrip h, Φ (q, rep ξ q) = Φ' (q, rep ξ' q) := fun q hq =>
    (hξ.2 q hq).symm.trans (hξ'.2 q hq)
  have hT := H.isBoundedChange H' hp hp' hb hb' heq
  have hT' := H'.isBoundedChange H hp hp' hb' hb fun q hq => (heq q hq).symm
  have hsm : ContDiffOn ℝ ∞ (rep ξ) (interior strip) :=
    (H.contDiffOn_rep_band hξ hs).mono Punctured.interior_strip_eq_openStrip.subset
  have hsm' : ContDiffOn ℝ ∞ (rep ξ') (interior strip) :=
    (H'.contDiffOn_rep_band hξ' hs).mono Punctured.interior_strip_eq_openStrip.subset
  obtain ⟨hzero', G, M, -, hM, hGM⟩ := exists_band_conjugation hp hp' H.height_pos H.isChartFamily
    H'.isChartFamily hT hT' hab hab' hc hb hb' hsm hsm' hzero
  obtain ⟨-, G', M', hG', -, hGM'⟩ := exists_band_conjugation hp hp' H.height_pos H'.isChartFamily
    H.isChartFamily hT' hT hab' hab hc hb' hb hsm' hsm hzero'
  refine ⟨hzero', (injective_iff_map_eq_zero _).2 fun ⟨dz, η⟩ he => ?_, fun f => ?_⟩
  · have h₀ : ((dz, G' η) : (P × ℝ) × PuncturedSections d hC p) = 0 :=
      (injective_iff_map_eq_zero _).1 hbij.1 _ ((hGM' dz η).trans (by rw [he, map_zero]))
    obtain ⟨hdz, hη⟩ := Prod.ext_iff.1 h₀
    exact Prod.ext hdz (hG' (hη.trans (map_zero G').symm))
  · obtain ⟨g, rfl⟩ := hM f
    obtain ⟨⟨dz, η⟩, rfl⟩ := hbij.2 g
    exact ⟨(dz, G η), hGM dz η⟩

end FloerAnalysis
