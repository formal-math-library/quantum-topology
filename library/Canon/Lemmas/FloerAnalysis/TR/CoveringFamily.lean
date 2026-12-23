/-
The derivative in the parameters of the equation depends only on that of the paths.
-/
import Canon.Lemmas.FloerAnalysis.TR.Slice
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Comparing families of paths

At a point of the strip the equation in a chart is affine in the value of the path there, so its
derivative in the parameters is that of the values of the paths, pulled back by the chart.  If
along a map of parameters `S` two families through one path have the same derivative, then the
derivative of the equation of the first at any section is that of the second composed with `S`,
so a family whose directions cover those of another has at least its range.

## Main results

* `FloerAnalysis.TR.hasDerivAt_jetExpr_param`: the derivative at a point.
* `FloerAnalysis.TR.fderiv_stripMap_comparison`: the comparison, from
  `FloerAnalysis.TR.fderiv_jetExpr_comparison` at a point.
* `FloerAnalysis.TR.surjective_fderiv_stripMap_of_covering`: so ontoness is inherited.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer ContinuousLinearMap

noncomputable section

namespace FloerAnalysis.TR

open GLUB

variable {d : ℕ} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- The expression of the equation is differentiable in the parameter and the jet. -/
theorem differentiableAt_jetExpr_of_mem_strip {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P}
    {b : ZeroCoeff d P}
    (hab : IsStripCoeff U ρ R a b) {x : ℝ × ℝ} (hx : x ∈ strip) {c : P} (hc : c ∈ U) {z : Jet d}
    (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) : DifferentiableAt ℝ (jetExpr a b x) (c, z) := by
  have hmem : U ×ˢ ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (c, z.1) :=
    prod_mem_nhds (hab.isOpen.mem_nhds hc) (isOpen_ball.mem_nhds hz)
  have hι : ContDiff ℝ ∞ fun q : P × (Fin d → ℂ) => (x, q) := contDiff_const.prodMk contDiff_id
  have ha : DifferentiableAt ℝ (a x) (c, z.1) :=
    ((hab.contDiffOn_lead.comp hι.contDiffOn fun q hq => ⟨hx, hq⟩).contDiffAt hmem).differentiableAt
      (by simp)
  have hb : DifferentiableAt ℝ (b x) (c, z.1) :=
    ((hab.contDiffOn_zero.comp hι.contDiffOn fun q hq => ⟨hx, hq⟩).contDiffAt hmem).differentiableAt
      (by simp)
  have hπ : DifferentiableAt ℝ (fun q : P × Jet d => (q.1, q.2.1)) (c, z) := by fun_prop
  have ha' := DifferentiableAt.comp (f := fun q : P × Jet d => (q.1, q.2.1)) (c, z) ha hπ
  have hb' := DifferentiableAt.comp (f := fun q : P × Jet d => (q.1, q.2.1)) (c, z) hb hπ
  have ht : DifferentiableAt ℝ (fun q : P × Jet d => q.2.2.2) (c, z) := by fun_prop
  have hs : DifferentiableAt ℝ (fun q : P × Jet d => q.2.2.1) (c, z) := by fun_prop
  exact (hs.add (ha'.clm_apply ht)).add hb'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Along a curve of parameters the expression of the equation moves with the value of the path
at the point, pulled back by the chart. -/
theorem hasDerivAt_jetExpr_param {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {γ : ℝ → P}
    {x : ℝ × ℝ} {z : Jet d} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : HasDerivAt (fun r => flatPath (J (γ r)) x.1 (Φ (x, z.1))) A 0) :
    HasDerivAt (fun r => jetExpr (chartLead Φ J) (chartZero Φ J) x (γ r, z))
      ((fibreDeriv Φ (x, z.1)).inverse
        (A (fibreDeriv Φ (x, z.1) z.2.2 + baseDeriv Φ (x, z.1) (0, 1)))) 0 := by
  set i := (fibreDeriv Φ (x, z.1)).inverse
  have h₁ := i.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h.clm_apply (hasDerivAt_const (0 : ℝ) (fibreDeriv Φ (x, z.1) z.2.2)))
  have h₂ := i.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((h.clm_apply
    (hasDerivAt_const (0 : ℝ) (baseDeriv Φ (x, z.1) (0, 1)))).const_add
      (baseDeriv Φ (x, z.1) (1, 0)))
  refine ((h₁.const_add z.2.1).add h₂).congr_deriv ?_
  simp only [map_zero, add_zero, map_add]

/-- At a point of the strip, two families through one path whose values there have along `a`
and `b` the same derivative give the expression of the equation the same derivative along
`(a, v)` and `(b, v)`. -/
theorem fderiv_jetExpr_comparison {F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {G : Q → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h₀ : G 0 = F 0) {x : ℝ × ℝ} {z : Jet d}
    (hF : DifferentiableAt ℝ (jetExpr (chartLead Φ F) (chartZero Φ F) x) (0, z))
    (hG : DifferentiableAt ℝ (jetExpr (chartLead Φ G) (chartZero Φ G) x) (0, z)) {a : P} {b : Q}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasDerivAt (fun r : ℝ => flatPath (F (r • a)) x.1 (Φ (x, z.1))) A 0)
    (hA' : HasDerivAt (fun r : ℝ => flatPath (G (r • b)) x.1 (Φ (x, z.1))) A 0) (v : Jet d) :
    fderiv ℝ (jetExpr (chartLead Φ G) (chartZero Φ G) x) (0, z) (b, v) =
      fderiv ℝ (jetExpr (chartLead Φ F) (chartZero Φ F) x) (0, z) (a, v) := by
  set f := jetExpr (chartLead Φ F) (chartZero Φ F) x
  set g := jetExpr (chartLead Φ G) (chartZero Φ G) x
  have hlF : HasDerivAt (fun r : ℝ => (r • a, z)) (a, (0 : Jet d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hlG : HasDerivAt (fun r : ℝ => (r • b, z)) (b, (0 : Jet d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).prodMk (hasDerivAt_const (0 : ℝ) z)
  have e₁ := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlF (by simp)).unique
    (hasDerivAt_jetExpr_param (J := F) hA)
  have e₂ := (hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlG (by simp)).unique
    (hasDerivAt_jetExpr_param (J := G) hA')
  have hfun : (fun w : Jet d => g ((0 : Q), w)) = fun w => f ((0 : P), w) := by
    funext w
    simp only [f, g, jetExpr, chartLead, chartZero, h₀]
  have e₃ : (fderiv ℝ g (0, z)).comp (inr ℝ Q (Jet d)) =
      (fderiv ℝ f (0, z)).comp (inr ℝ P (Jet d)) := by
    have h₁ : HasFDerivAt (fun w : Jet d => g ((0 : Q), w))
        ((fderiv ℝ g (0, z)).comp (inr ℝ Q (Jet d))) z :=
      hG.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Q) z)
    rw [hfun] at h₁
    exact h₁.unique (hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : P) z))
  rw [show (b, v) = (b, (0 : Jet d)) + ((0 : Q), v) by simp,
    show (a, v) = (a, (0 : Jet d)) + ((0 : P), v) by simp, map_add, map_add, e₂.trans e₁.symm]
  exact congrArg _ (DFunLike.congr_fun e₃ v)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Comparison of two families.**  Let `F` and `G` pass through one path and let the values of
`G` along `S a` have at `0` the derivative of those of `F` along `a`.  Then the derivative of
the equation of `G` at a section is, along `S`, that of `F`. -/
theorem fderiv_stripMap_comparison [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hp : 2 < p)
    (hp' : p ≠ ⊤) {F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {G : Q → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {U : Set P} {U' : Set Q} {ρ R : ℝ}
    (hF : IsStripCoeff U ρ R (chartLead Φ F) (chartZero Φ F))
    (hG : IsStripCoeff U' ρ R (chartLead Φ G) (chartZero Φ G)) (hU : (0 : P) ∈ U)
    (hU' : (0 : Q) ∈ U') (h₀ : G 0 = F 0) (S : P → Q)
    (hder : ∀ (a : P) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ z : X,
      ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivAt (fun r : ℝ => flatPath (F (r • a)) s z) A 0 ∧
          HasDerivAt (fun r : ℝ => flatPath (G (r • S a)) s z) A 0)
    {ξ : StripSections d p} (hξ : ((0 : P), ξ) ∈ stripDomain U ρ) (h : P × StripSections d p) :
    fderiv ℝ (stripMap (chartLead Φ G) (chartZero Φ G)) (0, ξ) (S h.1, h.2) =
      fderiv ℝ (stripMap (chartLead Φ F) (chartZero Φ F)) (0, ξ) h := by
  obtain ⟨-, r, hr, hle⟩ := hξ
  have hξG : ((0 : Q), ξ) ∈ stripDomain U' ρ := ⟨hU', r, hr, hle⟩
  have hξF : ((0 : P), ξ) ∈ stripDomain U ρ := ⟨hU, r, hr, hle⟩
  have hG' := fderiv_stripMap_ae (p := p) hp hp' hG hξG (S h.1, h.2)
  have hF' := fderiv_stripMap_ae (p := p) hp hp' hF hξF h
  refine Lp.ext ?_
  refine hG'.trans (EventuallyEq.trans ?_ hF'.symm)
  filter_upwards [CR.rep_ae_eq ξ, (ae_restrict_mem CR.measurableSet_strip :
    ∀ᵐ x ∂volume.restrict strip, x ∈ strip)] with x hrep hx
  set z : Jet d := CR.jet ξ x
  have hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hrep ▸ hle x : ‖z.1‖ ≤ r).trans_lt hr)
  obtain ⟨A, hA, hA'⟩ := hder h.1 x.1 hx.1 (Φ (x, z.1))
  exact fderiv_jetExpr_comparison h₀ (differentiableAt_jetExpr_of_mem_strip hF hx hU hz)
    (differentiableAt_jetExpr_of_mem_strip hG hx hU' hz) hA hA' (CR.jet h.2 x)

/-- So where the equation of `F` has an onto derivative, so does that of `G`. -/
theorem surjective_fderiv_stripMap_of_covering [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (hp : 2 < p) (hp' : p ≠ ⊤) {F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {G : Q → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {U : Set P} {U' : Set Q} {ρ R : ℝ}
    (hF : IsStripCoeff U ρ R (chartLead Φ F) (chartZero Φ F))
    (hG : IsStripCoeff U' ρ R (chartLead Φ G) (chartZero Φ G)) (hU : (0 : P) ∈ U)
    (hU' : (0 : Q) ∈ U') (h₀ : G 0 = F 0) (S : P → Q)
    (hder : ∀ (a : P) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ z : X,
      ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivAt (fun r : ℝ => flatPath (F (r • a)) s z) A 0 ∧
          HasDerivAt (fun r : ℝ => flatPath (G (r • S a)) s z) A 0)
    {ξ : StripSections d p} (hξ : ((0 : P), ξ) ∈ stripDomain U ρ)
    (hsurj : Function.Surjective (fderiv ℝ (stripMap (chartLead Φ F) (chartZero Φ F)) (0, ξ))) :
    Function.Surjective (fderiv ℝ (stripMap (chartLead Φ G) (chartZero Φ G)) (0, ξ)) := fun y => by
  obtain ⟨h, rfl⟩ := hsurj y
  exact ⟨(S h.1, h.2), fderiv_stripMap_comparison hp hp' hF hG hU hU' h₀ S hder hξ h⟩

end FloerAnalysis.TR
