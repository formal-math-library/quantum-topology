/-
The terms that the merging of two sheets adds to their equations.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.CorrectionTerm
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSplit
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The equation across the merging of two sheets

Near a join or shuffle end the readings of the two sheets are the two functions of `DoubleSplit`
with the small terms, cut off away from the puncture.  So the merging adds to the equation of
either sheet the derivative of the cut-off times an affine expression in the values of both
readings at the same point and at the puncture, with coefficients smooth in `(p, q)` of all signs.
It is smooth into `L^p` and vanishes at `p = q = 0`, so the equation of the curves near the end
extends smoothly across it, as `exists_end` needs.

## Main definitions

* `BorderedFloer.Strips.East.cutDerivative`: the derivative of the cut-off.
* `BorderedFloer.Strips.East.cutTerm`: its product with a small term.
* `BorderedFloer.Strips.East.coupledGain`, `BorderedFloer.Strips.East.coupledShift`: the
  coefficients of the two terms.

## Main results

* `BorderedFloer.Strips.East.equation_coupled`: the two equations.
* `BorderedFloer.Strips.East.exists_affineMap`: affine terms are smooth maps into `L^p`.
* `BorderedFloer.Strips.East.exists_pairTerm`: the term of a sheet.
* `BorderedFloer.Strips.East.contDiffAt_coupled`: its coefficients at a join or shuffle.
-/

open MeasureTheory Set Filter Metric HeegaardFloer FloerAnalysis
open scoped ContDiff Topology ENNReal

noncomputable section

namespace BorderedFloer.Strips.East

/-- The derivative `∂s φ + i ∂t φ` of a cut-off. -/
def cutDerivative (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  (fderiv ℝ φ x (1, 0) : ℂ) + Complex.I * fderiv ℝ φ x (0, 1)

/-- The derivative of the cut-off times a function of parameters and points. -/
def cutTerm {Q : Type*} (φ : ℝ × ℝ → ℝ) (h : Q → ℝ × ℝ → ℂ) (x : ℝ × ℝ) (c : Q) : ℂ :=
  cutDerivative φ x * h c x

/-- How the difference of two sheets enters their equations, for the mixing `μ` under the cut-off
`χ`. -/
def coupledGain (χ : ℝ) (μ : ℂ) : ℂ :=
  μ / (1 + 2 * χ * μ)

/-- How the small logarithms `k`, `k'` of a sheet and of the other enter its equation. -/
def coupledShift (χ : ℝ) (μ k k' : ℂ) : ℂ :=
  (k + χ * μ * (k + k')) / (1 + 2 * χ * μ)

variable {t₀ ρ : ℝ} {φ : ℝ × ℝ → ℝ}

/-- The equation of a cut off holomorphic function of the coordinate times a function. -/
theorem equation_cut_mul {h : ℂ → ℂ} {F : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hh : DifferentiableAt ℂ h (edgeCoord t₀ x)) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => (φ y : ℂ) * h (edgeCoord t₀ y) * F y) x (1, 0) +
        Complex.I * fderiv ℝ (fun y => (φ y : ℂ) * h (edgeCoord t₀ y) * F y) x (0, 1) =
      cutDerivative φ x * h (edgeCoord t₀ x) * F x +
        φ x * h (edgeCoord t₀ x) * (fderiv ℝ F x (1, 0) + Complex.I * fderiv ℝ F x (0, 1)) := by
  set D := deriv h (edgeCoord t₀ x)
  have hc : HasFDerivAt (fun y => h (edgeCoord t₀ y))
      (D • ((-Complex.I) • Complex.equivRealProdCLM.symm.toContinuousLinearMap)) x :=
    hh.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_edgeCoord x)
  have hm := (((Complex.ofRealCLM.hasFDerivAt).comp x hφ.hasFDerivAt).mul hc).mul hF.hasFDerivAt
  simp only [Pi.mul_def, Function.comp_def, Complex.ofRealCLM_apply] at hm
  rw [hm.fderiv]
  simp only [cutDerivative, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination (-(φ x : ℂ) * F x) * D * Complex.I * Complex.I_sq

/-- **The two equations.**  Two readings corrected by the cut off small terms are holomorphic at a
point exactly when their own equations hold with the two affine terms. -/
theorem equation_coupled {m k₁ k₂ : ℂ → ℂ} {F₁ F₂ : ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hm : DifferentiableAt ℂ m (edgeCoord t₀ x))
    (hk₁ : DifferentiableAt ℂ k₁ (edgeCoord t₀ x)) (hk₂ : DifferentiableAt ℂ k₂ (edgeCoord t₀ x))
    (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hne : 1 + 2 * (φ x : ℂ) * m (edgeCoord t₀ x) ≠ 0) :
    let dbar := fun F : ℝ × ℝ → ℂ => fderiv ℝ F x (1, 0) + Complex.I * fderiv ℝ F x (0, 1)
    let G := coupledGain (φ x) (m (edgeCoord t₀ x))
    let S := fun k k' : ℂ → ℂ => coupledShift (φ x) (m (edgeCoord t₀ x)) (k (edgeCoord t₀ x))
      (k' (edgeCoord t₀ x))
    (dbar (fun y => F₁ y + ((φ y : ℂ) * k₁ (edgeCoord t₀ y) +
          φ y * m (edgeCoord t₀ y) * (F₁ y - F₂ y))) = 0 ∧
        dbar (fun y => F₂ y + ((φ y : ℂ) * k₂ (edgeCoord t₀ y) -
          φ y * m (edgeCoord t₀ y) * (F₁ y - F₂ y))) = 0) ↔
      dbar F₁ + cutDerivative φ x * (S k₁ k₂ + G * (F₁ x - F₂ x)) = 0 ∧
        dbar F₂ + cutDerivative φ x * (S k₂ k₁ - G * (F₁ x - F₂ x)) = 0 := by
  intro dbar G S
  have hd : ∀ {A B : ℝ × ℝ → ℂ}, DifferentiableAt ℝ A x → DifferentiableAt ℝ B x →
      dbar (fun y => A y + B y) = dbar A + dbar B ∧ dbar (fun y =>
        A y - B y) = dbar A - dbar B := by
    intro A B hA hB
    refine ⟨?_, ?_⟩
    · simp only [dbar, fderiv_fun_add hA hB, add_apply]; ring
    · simp only [dbar, fderiv_fun_sub hA hB, sub_apply]; ring
  have hc : DifferentiableAt ℝ (edgeCoord t₀) x := (hasFDerivAt_edgeCoord x).differentiableAt
  have hφc : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ
  have hk : ∀ {k : ℂ → ℂ}, DifferentiableAt ℂ k (edgeCoord t₀ x) →
      DifferentiableAt ℝ (fun y => (φ y : ℂ) * k (edgeCoord t₀ y)) x ∧
        dbar (fun y => (φ y : ℂ) * k (edgeCoord t₀ y)) =
          cutDerivative φ x * k (edgeCoord t₀ x) := fun {k} hk => by
    refine ⟨hφc.mul ((hk.restrictScalars ℝ).comp x hc), ?_⟩
    simpa [dbar] using equation_cut_mul (F := fun _ => (1 : ℂ)) hφ hk (differentiableAt_const _)
  have hΔ : DifferentiableAt ℝ (fun y => F₁ y - F₂ y) x := hF₁.sub hF₂
  have hM : DifferentiableAt ℝ
      (fun y => (φ y : ℂ) * m (edgeCoord t₀ y) * (F₁ y - F₂ y)) x := (hk hm).1.mul hΔ
  have hA : DifferentiableAt ℝ (fun y => (φ y : ℂ) * k₁ (edgeCoord t₀ y) +
      φ y * m (edgeCoord t₀ y) * (F₁ y - F₂ y)) x := (hk hk₁).1.add hM
  have hB : DifferentiableAt ℝ (fun y => (φ y : ℂ) * k₂ (edgeCoord t₀ y) -
      φ y * m (edgeCoord t₀ y) * (F₁ y - F₂ y)) x := (hk hk₂).1.sub hM
  rw [(hd hF₁ hA).1, (hd (hk hk₁).1 hM).1, (hd hF₂ hB).1, (hd (hk hk₂).1 hM).2,
    (hk hk₁).2, (hk hk₂).2,
    show dbar (fun y => (φ y : ℂ) * m (edgeCoord t₀ y) * (F₁ y - F₂ y)) = _ from
      equation_cut_mul hφ hm hΔ,
    show fderiv ℝ (fun y => F₁ y - F₂ y) x (1, 0) +
      Complex.I * fderiv ℝ (fun y => F₁ y - F₂ y) x (0, 1) = dbar F₁ - dbar F₂ from
        (hd hF₁ hF₂).2]
  simp only [G, S, coupledGain, coupledShift]
  set μ := m (edgeCoord t₀ x)
  set c₁ := k₁ (edgeCoord t₀ x)
  set c₂ := k₂ (edgeCoord t₀ x)
  set d := cutDerivative φ x
  set ν := 1 + 2 * (φ x : ℂ) * μ with hν
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp
      linear_combination ((1 + (φ x : ℂ) * μ) * h1 + (φ x : ℂ) * μ * h2)
    · field_simp
      linear_combination ((1 + (φ x : ℂ) * μ) * h2 + (φ x : ℂ) * μ * h1)
  · rintro ⟨h1, h2⟩
    field_simp at h1 h2
    refine ⟨mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_⟩
    · linear_combination (1 + (φ x : ℂ) * μ) * h1 - (φ x : ℂ) * μ * h2
    · linear_combination (1 + (φ x : ℂ) * μ) * h2 - (φ x : ℂ) * μ * h1

section

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {h : Q → ℝ × ℝ → ℂ} {U : Set Q}

/-- **The term is smooth up to the puncture.** -/
theorem contDiffOn_cutTerm (hφ : ContDiff ℝ ∞ φ)
    (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1)
    (hh : ∀ c ∈ U, ∀ x, 2 * ρ ≤ ‖edgeCoord t₀ x‖ →
      ContDiffAt ℝ ∞ (fun v : Q × (ℝ × ℝ) => h v.1 v.2) (c, x)) :
    ContDiffOn ℝ ∞ (fun v : (ℝ × ℝ) × Q => cutTerm φ h v.1 v.2) (univ ×ˢ U) := by
  rintro ⟨y, c⟩ ⟨-, hc⟩
  have hO : IsOpen {y | ‖edgeCoord t₀ y‖ < 2 * ρ} :=
    isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const
  rcases lt_or_ge ‖edgeCoord t₀ y‖ (2 * ρ) with hy | hy
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [(hO.preimage continuous_fst).mem_nhds (x := (y, c)) hy] with v hv
    have : φ =ᶠ[𝓝 v.1] fun _ => (1 : ℝ) := (hO.eventually_mem hv).mono fun z hz => hone z hz
    simp [cutTerm, cutDerivative, this.fderiv_eq]
  · have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right le_rfl
    have h1 : ContDiff ℝ ∞ (fun v : (ℝ × ℝ) × Q => cutDerivative φ v.1) :=
      ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)))).comp
          contDiff_fst
    exact (h1.contDiffAt.mul ((hh c hc _ hy).comp (f := fun v : (ℝ × ℝ) × Q => (v.2, v.1)) (y, c)
      (contDiff_snd.prodMk contDiff_fst).contDiffAt)).contDiffWithinAt

end

/-- The term vanishes where the cut-off is constant near the point. -/
theorem cutTerm_eq_zero {Q : Type*} {h : Q → ℝ × ℝ → ℂ} {c : Q} {x : ℝ × ℝ} {R : ℝ}
    (hsupp : tsupport φ ⊆ {y | |y.2| < R}) (hx : R ≤ |x.2|) : cutTerm φ h x c = 0 := by
  have : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.1 fun hy => (hsupp hy).not_ge hx
  simp [cutTerm, cutDerivative, this.fderiv_eq]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Affine terms of bounded support are smooth maps into `L^p`.** -/
theorem exists_affineMap {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set Q} (hU : IsOpen U)
    {m n : ℝ × ℝ → Q → ℂ} {R : ℝ}
    (hm : ContDiffOn ℝ ∞ (fun v : (ℝ × ℝ) × Q => m v.1 v.2) (strip ×ˢ U))
    (hn : ContDiffOn ℝ ∞ (fun v : (ℝ × ℝ) × Q => n v.1 v.2) (strip ×ˢ U))
    (hR : ∀ x : ℝ × ℝ, R ≤ |x.2| → ∀ c, m x c = 0 ∧ n x c = 0) :
    ∃ F : Q × TR.StripSections 1 p → Lp (Fin 1 → ℂ) p (volume.restrict strip),
      ContDiffOn ℝ ∞ F (U ×ˢ univ) ∧ ∀ z : Q × TR.StripSections 1 p, z.1 ∈ U →
        F z =ᵐ[volume.restrict strip] fun x =>
          scalarEquiv.symm (m x z.1 * scalarEquiv (CR.rep z.2 x) + n x z.1) := by
  set b : TR.ZeroCoeff 1 Q := fun x v => scalarEquiv.symm (m x v.1 * scalarEquiv v.2 + n x v.1)
  have hs : ∀ {ρ' : ℝ}, 0 < ρ' →
      TR.IsSmoothStripCoeff U ρ' (max R 0) (0 : TR.LeadCoeff 1 Q) b ∧
        TR.IsSmoothStripCoeff U ρ' (max R 0) (0 : TR.LeadCoeff 1 Q) (0 : TR.ZeroCoeff 1 Q) := by
    intro ρ' hρ'
    have hb0 : ∀ x : ℝ × ℝ, max R 0 ≤ |x.2| → ∀ v, b x v = 0 := fun x hx v => by
      simp [b, hR x ((le_max_left _ _).trans hx) v.1]
    have hproj : ContDiff ℝ ∞ (fun v : (ℝ × ℝ) × Q × (Fin 1 → ℂ) => (v.1, v.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    refine ⟨⟨hU, hρ', contDiffOn_const, ?_, fun s _ t ht z _ => ⟨rfl, ?_⟩,
      fun s _ t ht z _ => ⟨rfl, ?_⟩, fun x _ hx c _ => hb0 x hx _⟩,
      ⟨hU, hρ', contDiffOn_const, contDiffOn_const, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩⟩
    · exact scalarEquiv.symm.contDiff.comp_contDiffOn
        (((hm.comp hproj.contDiffOn fun v hv => ⟨hv.1, hv.2.1⟩).mul
          (scalarEquiv.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).add
          (hn.comp hproj.contDiffOn fun v hv => ⟨hv.1, hv.2.1⟩))
    all_goals
      have h0 : 0 ≤ max R 0 := le_max_right _ _
      rw [hb0 _ ?_, hb0 _ ?_]
      all_goals simp only [abs_neg, abs_of_nonneg h0, le_refl]
      exact le_abs.2 (by first | exact .inl ht | exact .inr (by linarith))
  refine ⟨fun z => TR.stripMap 0 b z - TR.stripMap 0 0 z, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨hsb, hs0⟩ := hs (ρ' := ‖TR.stripEval hp hp' z.2‖ + 1) (by positivity)
    have hmem : z ∈ TR.stripDomain U (‖TR.stripEval hp hp' z.2‖ + 1) :=
      ⟨hz.1, _, lt_add_one _, fun x => TR.norm_rep_le_stripEval hp hp' z.2 x⟩
    exact ((((hsb.contDiffOn_stripMap hp hp').contDiffAt
      ((TR.isOpen_stripDomain hp hp' hU _).mem_nhds hmem)).sub
        ((hs0.contDiffOn_stripMap hp hp').contDiffAt
          ((TR.isOpen_stripDomain hp hp' hU _).mem_nhds hmem)))).contDiffWithinAt
  · obtain ⟨hsb, hs0⟩ := hs (ρ' := ‖TR.stripEval hp hp' z.2‖ + 1) (by positivity)
    have hmem : z ∈ TR.stripDomain U (‖TR.stripEval hp hp' z.2‖ + 1) :=
      ⟨hz, _, lt_add_one _, fun x => TR.norm_rep_le_stripEval hp hp' z.2 x⟩
    filter_upwards [Lp.coeFn_sub (TR.stripMap 0 b z) (TR.stripMap 0 0 z),
      hsb.stripMap_ae hp hp' hmem, hs0.stripMap_ae hp hp' hmem, CR.rep_ae_eq z.2]
      with x hx hx1 hx2 hx3
    rw [hx, Pi.sub_apply, hx1, hx2]
    simp only [TR.jetExpr, b, ← hx3]
    simp

/-- **The term of a sheet.**  For the cut-off `φ`, the coefficient functions `h` and `k` smooth
outside the disc where it is one and vanishing at zero, and a function `g` smooth on the strip:
the term is smooth in the parameters and both readings and vanishes with the parameters. -/
theorem exists_pairTerm {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set Q} (hU : IsOpen U)
    (hφ : ContDiff ℝ ∞ φ) (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) (hρ : 0 < ρ)
    {R : ℝ} (hsupp : tsupport φ ⊆ {y | |y.2| < R}) {h k : Q → ℝ × ℝ → ℂ}
    (hh : ∀ c ∈ U, ∀ x, 2 * ρ ≤ ‖edgeCoord t₀ x‖ →
      ContDiffAt ℝ ∞ (fun v : Q × (ℝ × ℝ) => h v.1 v.2) (c, x))
    (hk : ∀ c ∈ U, ∀ x, 2 * ρ ≤ ‖edgeCoord t₀ x‖ →
      ContDiffAt ℝ ∞ (fun v : Q × (ℝ × ℝ) => k v.1 v.2) (c, x))
    (h0 : ∀ x, edgeCoord t₀ x ≠ 0 → h 0 x = 0) (k0 : ∀ x, edgeCoord t₀ x ≠ 0 → k 0 x = 0)
    {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g strip) :
    ∃ F : Q × TR.StripSections 1 p × TR.StripSections 1 p →
        Lp (Fin 1 → ℂ) p (volume.restrict strip),
      ContDiffOn ℝ ∞ F (U ×ˢ univ) ∧ (∀ ξ η, (0 : Q) ∈ U → F (0, ξ, η) = 0) ∧
      ∀ c ∈ U, ∀ ξ η, F (c, ξ, η) =ᵐ[volume.restrict strip] fun x => scalarEquiv.symm
        (cutTerm φ k x c + cutTerm φ h x c *
          (g x + scalarEquiv (CR.rep ξ x) - scalarEquiv (CR.rep η x) -
            (g (1, t₀) + scalarEquiv (CR.rep ξ (1, t₀)) - scalarEquiv (CR.rep η (1, t₀))))) := by
  have hH := (contDiffOn_cutTerm hφ hone hh).mono (prod_mono (subset_univ strip) Subset.rfl)
  have hK := (contDiffOn_cutTerm hφ hone hk).mono (prod_mono (subset_univ strip) Subset.rfl)
  have hR : ∀ x : ℝ × ℝ, R ≤ |x.2| → ∀ c, cutTerm φ h x c = 0 ∧ cutTerm φ k x c = 0 :=
    fun x hx c => ⟨cutTerm_eq_zero hsupp hx, cutTerm_eq_zero hsupp hx⟩
  -- the value at the puncture is a further parameter
  have hfst : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × Q × ℂ => (v.1, v.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hsnd : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × Q × ℂ => v.2.2 := contDiff_snd.comp contDiff_snd
  have hH' : ContDiffOn ℝ ∞ (fun v : (ℝ × ℝ) × Q × ℂ => cutTerm φ h v.1 v.2.1)
      (strip ×ˢ U ×ˢ univ) := hH.comp hfst.contDiffOn fun v hv => ⟨hv.1, hv.2.1⟩
  obtain ⟨A, hA, hAv⟩ := exists_affineMap (m := fun x (c : Q × ℂ) => cutTerm φ h x c.1)
    (n := fun x (c : Q × ℂ) => cutTerm φ k x c.1 +
      cutTerm φ h x c.1 * (g x - g (1, t₀) - c.2)) hp hp' (hU.prod isOpen_univ) hH'
    ((hK.comp hfst.contDiffOn fun v hv => ⟨hv.1, hv.2.1⟩).add (hH'.mul
      (((hg.comp contDiffOn_fst fun v hv => hv.1).sub contDiffOn_const).sub hsnd.contDiffOn)))
    fun x hx c => ⟨(hR x hx c.1).1, by simp [hR x hx c.1]⟩
  set e : TR.StripSections 1 p →L[ℝ] ℂ := scalarEquiv.toContinuousLinearMap.comp
    ((BoundedContinuousFunction.evalCLM ℝ (1, t₀)).comp (TR.stripEval hp hp'))
  have he : ∀ ξ, e ξ = scalarEquiv (CR.rep ξ (1, t₀)) := fun ξ => by
    have hm : ((1 : ℝ), t₀) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
    simp [e, TR.stripEval_apply, TR.stripClamp_of_mem hm]
  refine ⟨fun z => A ((z.1, e (z.2.1 - z.2.2)), z.2.1 - z.2.2), ?_, fun ξ η h0U => ?_,
    fun c hc ξ η => ?_⟩
  · have hd : ContDiff ℝ ∞ fun z : Q × TR.StripSections 1 p × TR.StripSections 1 p =>
        z.2.1 - z.2.2 := (contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)
    exact hA.comp ((contDiff_fst.prodMk (e.contDiff.comp hd)).prodMk hd).contDiffOn
      fun z hz => ⟨⟨hz.1, trivial⟩, trivial⟩
  · have hvan : ∀ x, cutTerm φ h x (0 : Q) = 0 ∧ cutTerm φ k x (0 : Q) = 0 := fun x => by
      by_cases hx : edgeCoord t₀ x = 0
      · have hev : φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm
            continuous_const).mem_nhds (show ‖edgeCoord t₀ x‖ < 2 * ρ by simp [hx, hρ])]
            with y hy using hone y hy
        simp [cutTerm, cutDerivative, hev.fderiv_eq]
      · simp [cutTerm, h0 _ hx, k0 _ hx]
    refine Lp.ext ?_
    filter_upwards [hAv ((0, e (ξ - η)), ξ - η) ⟨h0U, trivial⟩,
      Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)] with x h1 h2
    rw [h1, h2]
    simp [hvan x]
  · filter_upwards [hAv ((c, e (ξ - η)), ξ - η) ⟨hc, trivial⟩] with x hx
    rw [hx, map_sub e, he, he, map_sub CR.rep, Pi.sub_apply, map_sub scalarEquiv]
    congr 1
    ring

omit [Fact (1 ≤ p)] in
/-- **The coefficients of a join or shuffle are fit for `exists_pairTerm`.** -/
theorem contDiffAt_coupled (κ a b κ' a' b' : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφI : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {c : ℝ × ℝ} (hc : c ∈ ball (0 : ℝ × ℝ) (ρ / 4))
    {x : ℝ × ℝ} (hx : 2 * ρ ≤ ‖edgeCoord t₀ x‖) :
    ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
        coupledGain (φ v.2) (sheetMixing v.1.1 v.1.2 (edgeCoord t₀ v.2))) (c, x) ∧
      ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
        coupledShift (φ v.2) (sheetMixing v.1.1 v.1.2 (edgeCoord t₀ v.2))
          (sheetCorrection κ a b v.1.1 v.1.2 (edgeCoord t₀ v.2))
          (sheetCorrection κ' a' b' v.1.1 v.1.2 (edgeCoord t₀ v.2))) (c, x) := by
  obtain ⟨p, q⟩ := c
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hc
  have hp : |p| < ‖edgeCoord t₀ x‖ / 8 := by linarith [hc.1]
  have hq : |q| < ‖edgeCoord t₀ x‖ / 8 := by linarith [hc.2]
  have hchi : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) => (φ v.2 : ℂ)) ((p, q), x) :=
    (Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)).contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) => (v.1, edgeCoord t₀ v.2)) ((p, q), x) :=
    (contDiff_fst.prodMk (contDiff_edgeCoord.comp contDiff_snd)).contDiffAt
  obtain ⟨hk, hm⟩ := contDiffAt_sheetCorrection hp hq κ a b (n := (⊤ : ℕ∞))
  obtain ⟨hk', -⟩ := contDiffAt_sheetCorrection hp hq κ' a' b' (n := (⊤ : ℕ∞))
  have hm' : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
      sheetMixing v.1.1 v.1.2 (edgeCoord t₀ v.2)) ((p, q), x) :=
    hm.comp (f := fun v : (ℝ × ℝ) × (ℝ × ℝ) => (v.1, edgeCoord t₀ v.2)) ((p, q), x) harg
  have hden : 1 + 2 * (φ x : ℂ) * sheetMixing p q (edgeCoord t₀ x) ≠ 0 := fun h => by
    have h1 : ‖2 * (φ x : ℂ) * sheetMixing p q (edgeCoord t₀ x)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (hφI x).1] at h1
    nlinarith [norm_sheetMixing_lt hp hq, (hφI x).2, (hφI x).1,
      norm_nonneg (sheetMixing p q (edgeCoord t₀ x))]
  have hinv := (contDiffAt_const.add ((contDiffAt_const.mul hchi).mul hm')).inv hden
  have hk1 : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
      sheetCorrection κ a b v.1.1 v.1.2 (edgeCoord t₀ v.2)) ((p, q), x) :=
    hk.comp (f := fun v : (ℝ × ℝ) × (ℝ × ℝ) => (v.1, edgeCoord t₀ v.2)) ((p, q), x) harg
  have hk2 : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
      sheetCorrection κ' a' b' v.1.1 v.1.2 (edgeCoord t₀ v.2)) ((p, q), x) :=
    hk'.comp (f := fun v : (ℝ × ℝ) × (ℝ × ℝ) => (v.1, edgeCoord t₀ v.2)) ((p, q), x) harg
  exact ⟨hm'.mul hinv, (hk1.add ((hchi.mul hm').mul (hk1.add hk2))).mul hinv⟩

end BorderedFloer.Strips.East
