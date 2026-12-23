/-
The derivative of the equation of a triangle on test sections and in the parameters.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TRI.FamilyPerturbationValue
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# The derivative of the equation of a triangle

At a section `ξ` of the punctured strip that is smooth in the open strip, the derivative of the
equation sends test sections to the scaled values of a Cauchy-Riemann expression, and sends the
parameters of a family with derivative `∑ aᵢ ψᵢ [Yᵢ, J]` to the scaled perturbation terms.

## Main results

* `FloerAnalysis.Punctured.exists_testOperator`: the derivative on test sections.
* `FloerAnalysis.fderiv_puncturedMap_parameter_of_fields`: the derivative in the parameters, for
  fields that may depend on the point.
* `FloerAnalysis.fderiv_puncturedMap_parameter`: its case of cut off fields.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer.PathCoefficients (coefficients)
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis

namespace Punctured

variable {C : Finset ℝ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C} {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P}
  {b : TR.ZeroCoeff d P}

/-- The open strip lies in the strip without the punctures. -/
theorem openStrip_subset_puncturedStrip : openStrip ⊆ puncturedStrip C :=
  interior_strip_eq_openStrip ▸ interior_strip_subset

/-- On the open strip the expression is smooth jointly in the point, the parameter and the jet. -/
theorem IsPuncturedCoeff.contDiffOn_jetExpr (h : IsPuncturedCoeff C U ρ R a b) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × TR.Jet d) => TR.jetExpr a b z.1 z.2)
      (openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))) := by
  set S : Set ((ℝ × ℝ) × (P × TR.Jet d)) := openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))
  set π : (ℝ × ℝ) × (P × TR.Jet d) → (ℝ × ℝ) × P × (Fin d → ℂ) :=
    fun z => (z.1, z.2.1, z.2.2.1)
  have hm : MapsTo π S (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := fun z hz =>
    ⟨openStrip_subset_puncturedStrip hz.1, hz.2.1, hz.2.2.1⟩
  have hpr : ContDiffOn ℝ ∞ π S :=
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
  have h₁ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × TR.Jet d) => z.2.2.2.1) S :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × TR.Jet d) => z.2.2.2.2) S :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have ha : ContDiffOn ℝ ∞ (fun z => a (π z).1 (π z).2) S :=
    h.contDiffOn_lead.comp (f := π) hpr hm
  have hb : ContDiffOn ℝ ∞ (fun z => b (π z).1 (π z).2) S :=
    h.contDiffOn_zero.comp (f := π) hpr hm
  exact ((h₁.add (ha.clm_apply h₂)).add hb).congr fun z _ => rfl

/-- At a point of the open strip the expression is differentiable in the parameter and the jet. -/
theorem IsPuncturedCoeff.differentiableAt_jetExpr (h : IsPuncturedCoeff C U ρ R a b) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) {z : P × TR.Jet d} (hz : z.1 ∈ U) (hz' : z.2.1 ∈ ball 0 ρ) :
    DifferentiableAt ℝ (TR.jetExpr a b q) z := by
  have hO : IsOpen (openStrip ×ˢ (U ×ˢ (ball (0 : Fin d → ℂ) ρ ×ˢ
      (univ : Set ((Fin d → ℂ) × (Fin d → ℂ)))))) :=
    isOpen_openStrip.prod (h.isOpen.prod (isOpen_ball.prod isOpen_univ))
  have hmem : (q, z) ∈ openStrip ×ˢ (U ×ˢ (ball (0 : Fin d → ℂ) ρ ×ˢ
      (univ : Set ((Fin d → ℂ) × (Fin d → ℂ))))) := ⟨hq, hz, hz', mem_univ _⟩
  exact ((h.contDiffOn_jetExpr.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).comp
    (f := fun w : P × TR.Jet d => (q, w)) z ((differentiableAt_const q).prodMk differentiableAt_id)

/-- The derivative of the expression in stored jets is the scaled derivative of that in classical
jets. -/
theorem fderiv_jetExpr_scaled {x : ℝ × ℝ} {c : P} {v S T : Fin d → ℂ}
    (hd : DifferentiableAt ℝ (TR.jetExpr a b x) (c, (v, S, T))) (w : P) (f f₁ f₂ : Fin d → ℂ) :
    fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c, (v, scale C x • S, scale C x • T))
        (w, (f, scale C x • f₁, scale C x • f₂)) =
      scale C x • fderiv ℝ (TR.jetExpr a b x) (c, (v, S, T)) (w, (f, f₁, f₂)) := by
  obtain ⟨hσ, -, -⟩ := scale_spec C x
  set σ := scale C x with hσdef
  set L : P × TR.Jet d →L[ℝ] P × TR.Jet d :=
    (ContinuousLinearMap.id ℝ P).prodMap ((ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
      (σ⁻¹ • ContinuousLinearMap.id ℝ ((Fin d → ℂ) × (Fin d → ℂ))))
  have hL : ∀ (k : P) (u u₁ u₂ : Fin d → ℂ), L (k, (u, σ • u₁, σ • u₂)) = (k, (u, u₁, u₂)) :=
    fun k u u₁ u₂ => by simp [L, smul_smul, inv_mul_cancel₀ hσ.ne']
  have hfun : TR.jetExpr a (scaledZero C b) x = fun z => σ • TR.jetExpr a b x (L z) := by
    funext z
    simp [TR.jetExpr, scaledZero, L, ← hσdef, smul_add, smul_smul, mul_inv_cancel₀ hσ.ne']
  have hd' : HasFDerivAt (TR.jetExpr a b x) (fderiv ℝ (TR.jetExpr a b x) (c, (v, S, T)))
      (L (c, (v, σ • S, σ • T))) := by
    rw [hL]
    exact hd.hasFDerivAt
  have h := (hd'.comp _ L.hasFDerivAt).const_smul σ
  rw [hfun, show (fun z => σ • TR.jetExpr a b x (L z)) = σ • (TR.jetExpr a b x ∘ L) from rfl,
    h.fderiv]
  simp [hL]

/-- **The derivative on test sections.**  At a section that is smooth in the open strip it is
`σ (f_s + a f_t + B f)` with `a` along the section and `B` continuous. -/
theorem exists_testOperator (hp' : p ≠ ⊤) (h : IsPuncturedCoeff C U ρ R a b) (h0 : (0 : P) ∈ U)
    {ξ : PuncturedSections d hC p} (hξ : ContDiffOn ℝ ∞ (rep ξ) openStrip)
    (hρ : ∀ q ∈ openStrip, rep ξ q ∈ ball 0 ρ)
    (hform : ∀ w : P × PuncturedSections d hC p,
      fderiv ℝ (puncturedMap a b) (0, ξ) w =ᵐ[puncturedMeasure C] fun q =>
        fderiv ℝ (TR.jetExpr a (scaledZero C b) q)
          (0, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q)
          (w.1, (w.2 : Lp (TR.Jet d) p (puncturedMeasure C)) q)) :
    ∃ B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContinuousOn B openStrip ∧
      ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ openStrip →
        ∀ hm : MemLp (fun q => scale C q • (fderiv ℝ f q (1, 0) +
          a q (0, rep ξ q) (fderiv ℝ f q (0, 1)) + B q (f q))) p (puncturedMeasure C),
          hm.toLp _ ∈ ((fderiv ℝ (puncturedMap a b) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p))).range := by
  set G : (ℝ × ℝ) × (P × TR.Jet d) → Fin d → ℂ := fun z => TR.jetExpr a b z.1 z.2
  set j : ℝ × ℝ → TR.Jet d := fun q =>
    (rep ξ q, fderiv ℝ (rep ξ) q (1, 0), fderiv ℝ (rep ξ) q (0, 1)) with hj
  set ι : (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × (P × TR.Jet d) :=
    (0 : (Fin d → ℂ) →L[ℝ] ℝ × ℝ).prod ((0 : (Fin d → ℂ) →L[ℝ] P).prod
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))
  have hξ1 : ContDiffOn ℝ 1 (rep ξ) openStrip := hξ.of_le (by simp)
  set O : Set ((ℝ × ℝ) × (P × TR.Jet d)) := openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))
  have hO : IsOpen O := isOpen_openStrip.prod (h.isOpen.prod (isOpen_ball.prod isOpen_univ))
  have hGs : ContDiffOn ℝ ∞ G O := h.contDiffOn_jetExpr
  have hzO : ∀ q ∈ openStrip, (q, ((0 : P), j q)) ∈ O := fun q hq =>
    ⟨hq, h0, hρ q hq, mem_univ _⟩
  refine ⟨fun q => (fderiv ℝ G (q, (0, j q))).comp ι, ?_, fun f hf hc hs hm => ?_⟩
  · have hjc : ContinuousOn j openStrip := by
      have hd := hξ1.continuousOn_fderiv_of_isOpen isOpen_openStrip le_rfl
      exact hξ1.continuousOn.prodMk
        ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))
    exact (((hGs.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk hjc)) hzO).clm_comp continuousOn_const)
  obtain ⟨η, hη⟩ := exists_testSection (C := C) (hC := hC) (p := p) hp' hf hc hs
  refine ⟨η, Lp.ext ((hform (0, η)).trans (EventuallyEq.trans ?_ hm.coeFn_toLp.symm))⟩
  filter_upwards [jet_ae_eq_fderiv ξ hξ1, hη, ae_mem_interior C] with q e₁ e₂ hqi
  have hq : q ∈ openStrip := interior_strip_eq_openStrip ▸ hqi
  rw [e₁, e₂, fderiv_jetExpr_scaled (h.differentiableAt_jetExpr hq h0 (hρ q hq))]
  refine congrArg (scale C q • ·) ?_
  have hL : HasFDerivAt (TR.jetExpr a b q) ((fderiv ℝ G (q, (0, j q))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × TR.Jet d))) (0, j q) :=
    ((hGs.contDiffAt (hO.mem_nhds (hzO q hq))).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right q _)
  have hjet : ∀ w : (Fin d → ℂ) × (Fin d → ℂ),
      fderiv ℝ (TR.jetExpr a b q) (0, j q) (0, (0, w)) = w.1 + a q (0, rep ξ q) w.2 := by
    intro w
    have h2 : HasFDerivAt (fun w : (Fin d → ℂ) × (Fin d → ℂ) =>
        TR.jetExpr a b q (0, (rep ξ q, w))) (ContinuousLinearMap.fst ℝ _ _ +
          (a q (0, rep ξ q)).comp (ContinuousLinearMap.snd ℝ _ _)) (j q).2 :=
      ((hasFDerivAt_fst.fun_add
        ((a q (0, rep ξ q)).hasFDerivAt.comp (j q).2 hasFDerivAt_snd)).add_const
          (b q (0, rep ξ q))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have h3 := hL.comp (j q).2 ((hasFDerivAt_prodMk_right (0 : P) (j q)).comp _
      (hasFDerivAt_prodMk_right (rep ξ q) (j q).2))
    rw [hL.fderiv]
    exact DFunLike.congr_fun (h3.unique h2) w
  have hsplit : ((0 : P), (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1))) =
      (0, ((0 : Fin d → ℂ), (fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)))) + (0, (f q, 0)) := by
    simp
  show fderiv ℝ (TR.jetExpr a b q) (0, j q) _ = _
  rw [hsplit, map_add, hjet, hL.fderiv]
  rfl

end Punctured

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}
  {m : ℕ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coefficients of a multiple of a field are the multiples of its coefficients. -/
theorem coefficients_smul (Y : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ)
    (x₀ : X) (q : ℝ × (Fin d → ℂ)) :
    coefficients (fun _ y => r • Y 0 y) x₀ q = r • coefficients Y x₀ ((0 : ℝ), q.2) := by
  exact ContinuousLinearMap.ext fun v => (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2)).map_smul r _

/-- **The derivative in the parameters.**  For a family of families over the triangle with
derivative `∑ aᵢ [Yᵢ q, J]` over the point `q` of the strip, the fields depending on this point,
it is the combination of the scaled perturbation terms. -/
theorem fderiv_puncturedMap_parameter_of_fields {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {Y : Fin m → ℝ × ℝ → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Jt : EuclideanSpace ℝ (Fin m) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))} {ρ R : ℝ}
    (h : Punctured.IsPuncturedCoeff C U ρ R (triangleLead Φ Jt) (triangleZero Φ Jt)) (h0 : 0 ∈ U)
    {u : ℝ × ℝ → X}
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => coefficients (fun _ => Jt (r • a) (trianglePoint q)) (u q)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q)))
      (∑ i, a i •
        ((coefficients (Y i q) (u q) (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))) -
          (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (Y i q) (u q) (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))))) 0)
    {ξ : Punctured.PuncturedSections d hC p}
    (hΦ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, Punctured.rep ξ q))
    (hξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = u q)
    (hform : ∀ w : EuclideanSpace ℝ (Fin m) × Punctured.PuncturedSections d hC p,
      fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ) w
        =ᵐ[puncturedMeasure C] fun q =>
          fderiv ℝ (TR.jetExpr (triangleLead Φ Jt)
              (Punctured.scaledZero C (triangleZero Φ Jt)) q)
            (0, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q)
            (w.1, (w.2 : Lp (TR.Jet d) p (puncturedMeasure C)) q))
    (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ) (a, 0)
      =ᵐ[puncturedMeasure C] fun q => ∑ i, a i • Punctured.scale C q •
        chartPerturbation Φ (fun _ => J (trianglePoint q))
          (Y i q) u (Punctured.rep ξ) q := by
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  refine (hform (a, 0)).trans ?_
  filter_upwards [Punctured.jet_ae_eq_fderiv ξ (hξ.of_le (by simp)),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure C), Punctured.ae_mem_interior C]
    with q e₁ e₂ hqi
  have hq : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hqi
  set z := trianglePoint q
  have hfun : ∀ r : ℝ, e.symm (r • e a) = r • a := fun r => by
    rw [← map_smul, e.symm_apply_apply]
  have h1 := TR.hasDerivAt_jetExpr_conjugate (J := fun _ => J z)
    (Y := fun i => Y i q) (Jt := fun c _ => Jt (e.symm c) z) (a := e a) (u := u)
    (x := q) (ξ := Punctured.rep ξ) (by
      simp only [hfun]
      exact hder q hq a) (hΦ q hq)
    ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu)
  set zj : TR.Jet d := (Punctured.rep ξ q, fderiv ℝ (Punctured.rep ξ) q (1, 0),
    fderiv ℝ (Punctured.rep ξ) q (0, 1))
  have h2 : HasDerivAt (fun r : ℝ => ((r • a, zj) : EuclideanSpace ℝ (Fin m) × TR.Jet d))
      (a, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) zj)
  have hdiff := h.differentiableAt_jetExpr hq
    (z := ((0 : EuclideanSpace ℝ (Fin m)), zj)) h0 (hρ q hq)
  have h3 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have h4 : fderiv ℝ (TR.jetExpr (triangleLead Φ Jt) (triangleZero Φ Jt) q) (0, zj) (a, 0) =
      ∑ i, e a i • chartPerturbation Φ (fun _ => J z) (Y i q) u
        (Punctured.rep ξ) q := by
    refine h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
    show TR.jetExpr (triangleLead Φ Jt) (triangleZero Φ Jt) q (r • a, zj) = _
    simp only [TR.jetExpr, TR.chartLead, TR.chartZero, triangleLead, triangleZero, hfun]
    rfl
  rw [e₁, show ((0 : Punctured.PuncturedSections d hC p) :
    Lp (TR.Jet d) p (puncturedMeasure C)) q = 0 from e₂,
    show (0 : TR.Jet d) = ((0 : Fin d → ℂ), Punctured.scale C q • (0 : Fin d → ℂ),
      Punctured.scale C q • (0 : Fin d → ℂ)) by simp; rfl,
    Punctured.fderiv_jetExpr_scaled hdiff]
  rw [show ((0 : Fin d → ℂ), (0 : Fin d → ℂ), (0 : Fin d → ℂ)) = (0 : TR.Jet d) from rfl]
  rw [h4, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The derivative in the parameters for a family of families over the triangle with
derivative `∑ aᵢ ψᵢ [Yᵢ, J]` it is the combination of the scaled perturbation terms. -/
theorem fderiv_puncturedMap_parameter {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {Y : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ψ : Fin m → ℂ → ℝ}
    {Jt : EuclideanSpace ℝ (Fin m) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))} {ρ R : ℝ}
    (h : Punctured.IsPuncturedCoeff C U ρ R (triangleLead Φ Jt) (triangleZero Φ Jt)) (h0 : 0 ∈ U)
    {u : ℝ × ℝ → X}
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => coefficients (fun _ => Jt (r • a) (trianglePoint q)) (u q)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q)))
      (∑ i, (a i * ψ i (trianglePoint q)) •
        ((coefficients (Y i) (u q) (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))) -
          (coefficients (fun _ => J (trianglePoint q)) (u q)
              (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
            (coefficients (Y i) (u q) (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))))) 0)
    {ξ : Punctured.PuncturedSections d hC p}
    (hΦ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, Punctured.rep ξ q))
    (hξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = u q)
    (hform : ∀ w : EuclideanSpace ℝ (Fin m) × Punctured.PuncturedSections d hC p,
      fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ) w
        =ᵐ[puncturedMeasure C] fun q =>
          fderiv ℝ (TR.jetExpr (triangleLead Φ Jt)
              (Punctured.scaledZero C (triangleZero Φ Jt)) q)
            (0, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) q)
            (w.1, (w.2 : Lp (TR.Jet d) p (puncturedMeasure C)) q))
    (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ) (a, 0)
      =ᵐ[puncturedMeasure C] fun q => ∑ i, a i • Punctured.scale C q •
        chartPerturbation Φ (fun _ => J (trianglePoint q))
          (fun _ y => ψ i (trianglePoint q) • Y i 0 y) u (Punctured.rep ξ) q :=
  fderiv_puncturedMap_parameter_of_fields
    (Y := fun i q _ y => ψ i (trianglePoint q) • Y i 0 y) h h0 (fun q hq a => by
      refine (hder q hq a).congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
      simp [coefficients_smul, ContinuousLinearMap.smul_comp, smul_sub, mul_smul])
    hΦ hξ hρ hu hform a

end FloerAnalysis
