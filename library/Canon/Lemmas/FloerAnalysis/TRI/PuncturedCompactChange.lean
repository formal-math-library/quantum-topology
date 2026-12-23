/-
The derivative of the equation of the punctured strip under a change of the coefficients inside a
set of finite measure.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative

/-!
# Changes of coefficients inside a set of finite measure

Let coefficients `an i`, `bn i` agree with `a`, `b` outside a set `K` of finite measure of the
punctured strip and tend to them on `K` with the first derivative in the parameter and the value.
The pointwise derivatives of the two expressions differ by at most `ε` times the time derivative
of the direction, the time derivative of the point times the sizes of the direction, and the
indicator of `K`; so the derivatives of the equations converge in operator norm, jointly with
the point.

## Main results

* `FloerAnalysis.Punctured.norm_fderiv_jetExpr_sub_le`: the pointwise bound.
* `FloerAnalysis.Punctured.norm_fderiv_puncturedMap_sub_le`: the bound in operator norm.
* `FloerAnalysis.Punctured.tendsto_fderiv_puncturedMap_of_agree`: the derivatives converge.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set P} {ρ R : ℝ} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}

/-- The derivatives of two jet expressions with coefficients that are close with their first
derivatives differ little. -/
theorem norm_fderiv_jetExpr_sub_le {x : ℝ × ℝ} {c e : P} {z w : TR.Jet d}
    (ha : DifferentiableAt ℝ (a x) (c, z.1)) (ha' : DifferentiableAt ℝ (a' x) (c, z.1))
    (hb : DifferentiableAt ℝ (b x) (c, z.1)) (hb' : DifferentiableAt ℝ (b' x) (c, z.1))
    {ε σ M : ℝ} (hσ : |σ| ≤ 1) (h₀ : ‖a' x (c, z.1) - a x (c, z.1)‖ ≤ ε)
    (h₁ : ‖fderiv ℝ (a' x) (c, z.1) - fderiv ℝ (a x) (c, z.1)‖ ≤ ε)
    (h₂ : ‖fderiv ℝ (b' x) (c, z.1) - fderiv ℝ (b x) (c, z.1)‖ ≤ ε) (hM : ‖(e, w.1)‖ ≤ M) :
    ‖fderiv ℝ (TR.jetExpr a' (fun y q => σ • b' y q) x) (c, z) (e, w) -
        fderiv ℝ (TR.jetExpr a (fun y q => σ • b y q) x) (c, z) (e, w)‖ ≤
      ε * ‖w.2.2‖ + (ε * M * ‖z.2.2‖ + ε * M) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set π : P × TR.Jet d →L[ℝ] P × (Fin d → ℂ) :=
    (ContinuousLinearMap.id ℝ P).prodMap (ContinuousLinearMap.fst ℝ _ _)
  set s : P × TR.Jet d →L[ℝ] (Fin d → ℂ) := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) _).comp (ContinuousLinearMap.snd ℝ P (TR.Jet d)))
  set τ : P × TR.Jet d →L[ℝ] (Fin d → ℂ) := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) _).comp (ContinuousLinearMap.snd ℝ P (TR.Jet d)))
  have key : ∀ (α : TR.LeadCoeff d P) (β : TR.ZeroCoeff d P),
      DifferentiableAt ℝ (α x) (c, z.1) → DifferentiableAt ℝ (β x) (c, z.1) →
      fderiv ℝ (TR.jetExpr α (fun y q => σ • β y q) x) (c, z) (e, w) =
        w.2.1 + (α x (c, z.1) w.2.2 + fderiv ℝ (α x) (c, z.1) (e, w.1) z.2.2) +
          σ • fderiv ℝ (β x) (c, z.1) (e, w.1) := by
    intro α β hα hβ
    have hπ : (c, z.1) = π (c, z) := rfl
    rw [hπ] at hα hβ
    have hd := ((s.hasFDerivAt (x := (c, z))).add
      ((hα.hasFDerivAt.comp (c, z) π.hasFDerivAt).clm_apply (τ.hasFDerivAt (x := (c, z))))).add
        ((hβ.hasFDerivAt.comp (c, z) π.hasFDerivAt).const_smul σ)
    have hd' : HasFDerivAt (TR.jetExpr α (fun y q => σ • β y q) x) _ (c, z) := hd
    rw [hd'.fderiv]
    rfl
  rw [key a' b' ha' hb', key a b ha hb]
  rw [show w.2.1 + (a' x (c, z.1) w.2.2 + fderiv ℝ (a' x) (c, z.1) (e, w.1) z.2.2) +
        σ • fderiv ℝ (b' x) (c, z.1) (e, w.1) -
      (w.2.1 + (a x (c, z.1) w.2.2 + fderiv ℝ (a x) (c, z.1) (e, w.1) z.2.2) +
        σ • fderiv ℝ (b x) (c, z.1) (e, w.1)) =
      (a' x (c, z.1) - a x (c, z.1)) w.2.2 +
        ((fderiv ℝ (a' x) (c, z.1) - fderiv ℝ (a x) (c, z.1)) (e, w.1) z.2.2 +
          σ • (fderiv ℝ (b' x) (c, z.1) - fderiv ℝ (b x) (c, z.1)) (e, w.1)) by
    simp only [_root_.sub_apply, smul_sub]
    abel]
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₁ hM (norm_nonneg _) hε)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₂ hM (norm_nonneg _) hε))

variable [FiniteDimensional ℝ P] {ι : Type*} {l : Filter ι} {an : ι → TR.LeadCoeff d P}
  {bn : ι → TR.ZeroCoeff d P} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The time derivative of a section. -/
def timeDeriv : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL p _).comp
      (Submodule.subtypeL _)

omit [FiniteDimensional ℝ P] in
/-- It is the pointwise one. -/
theorem coeFn_timeDeriv (η : PuncturedSections d hC p) :
    timeDeriv η =ᵐ[puncturedMeasure C]
      fun x => ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 :=
  ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).coeFn_compLpL
      (η : Lp (TR.Jet d) p (puncturedMeasure C))

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- The norm of a multiple of the pointwise norm. -/
theorem norm_toLp_const_mul_norm {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] (g : Lp G p μ) {c : ℝ} (hc : 0 ≤ c) :
    ‖((Lp.memLp g).norm.const_mul c).toLp _‖ = c * ‖g‖ := by
  rw [Lp.norm_toLp, show (fun x => c * ‖g x‖) = c • fun x => ‖g x‖ from rfl, eLpNorm_const_smul,
    eLpNorm_norm, ENNReal.toReal_mul]
  simp [Lp.norm_def, abs_of_nonneg hc]

omit [FiniteDimensional ℝ P] in
/-- A function of `L^p` that is pointwise at most a combination of the norms of three others has
at most that combination of their norms. -/
theorem norm_le_of_ae_norm_le_combination {α F F₁ F₂ F₃ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    [NormedAddCommGroup F₃] (f : Lp F p μ) (f₁ : Lp F₁ p μ) (f₂ : Lp F₂ p μ) (f₃ : Lp F₃ p μ)
    {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖f₁ x‖ + (c₂ * ‖f₂ x‖ + c₃ * ‖f₃ x‖)) :
    ‖f‖ ≤ c₁ * ‖f₁‖ + (c₂ * ‖f₂‖ + c₃ * ‖f₃‖) := by
  have g₁ := (Lp.memLp f₁).norm.const_mul c₁
  have g₂ := (Lp.memLp f₂).norm.const_mul c₂
  have g₃ := (Lp.memLp f₃).norm.const_mul c₃
  have hle : ‖f‖ ≤ ‖g₁.toLp _ + (g₂.toLp _ + g₃.toLp _)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, Lp.coeFn_add (g₁.toLp _) (g₂.toLp _ + g₃.toLp _),
      Lp.coeFn_add (g₂.toLp _) (g₃.toLp _), g₁.coeFn_toLp, g₂.coeFn_toLp, g₃.coeFn_toLp]
      with x hx e₁ e₂ a₁ a₂ a₃
    rw [e₁, Pi.add_apply, e₂, Pi.add_apply, a₁, a₂, a₃]
    exact hx.trans (le_abs_self _)
  refine hle.trans ((norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_))
  rw [norm_toLp_const_mul_norm f₁ h₁, norm_toLp_const_mul_norm f₂ h₂,
    norm_toLp_const_mul_norm f₃ h₃]

/-- **The derivatives of two equations whose coefficients agree outside a set of finite measure
differ little when these are close on it with their first derivatives.** -/
theorem norm_fderiv_puncturedMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) {R' : ℝ} (hn : IsPuncturedCoeff C U ρ R' a' b')
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hμ : puncturedMeasure C K ≠ ⊤)
    (hagree : ∀ x ∈ puncturedStrip C, x ∉ K → ∀ q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a' x q = a x q ∧ b' x q = b x q)
    {z : P × PuncturedSections d hC p} (hzD : z ∈ puncturedDomain U ρ) {r ε : ℝ} (hε : 0 ≤ ε)
    (hrρ : r < ρ) (hzr : ‖sectionEval (d := d) (hC := hC) (p := p) hp hp' z.2‖ ≤ r)
    (hclose : ∀ x ∈ K ∩ openStrip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖a' x (z.1, v) - a x (z.1, v)‖ ≤ ε ∧
      ‖fderiv ℝ (a' x) (z.1, v) - fderiv ℝ (a x) (z.1, v)‖ ≤ ε ∧
      ‖fderiv ℝ (b' x) (z.1, v) - fderiv ℝ (b x) (z.1, v)‖ ≤ ε) :
    ‖fderiv ℝ (puncturedMap a' b') z - fderiv ℝ (puncturedMap a b) z‖ ≤
      ε * (‖(timeDeriv : PuncturedSections d hC p →L[ℝ] _)‖ +
        max 1 ‖sectionEval (d := d) (hC := hC) (p := p) hp hp'‖ *
          (‖timeDeriv z.2‖ + ‖indicatorConstLp p hK hμ (1 : ℝ)‖)) := by
  set E := sectionEval (d := d) (hC := hC) (p := p) hp hp'
  set χ := indicatorConstLp p hK hμ (1 : ℝ)
  set L : ℝ := max 1 ‖E‖
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  set M : ℝ := L * ‖w‖
  have hM : ‖w.1‖ ≤ M ∧ ‖E w.2‖ ≤ M :=
    ⟨(norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg w) (le_max_left _ _)),
      (E.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (norm_snd_le w) (norm_nonneg _) hL)⟩
  have hM0 : 0 ≤ M := mul_nonneg hL (norm_nonneg w)
  rw [_root_.sub_apply]
  refine (norm_le_of_ae_norm_le_combination _ (timeDeriv w.2) (timeDeriv z.2) χ hε
    (mul_nonneg hε hM0) (mul_nonneg hε hM0) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (fderiv ℝ (puncturedMap a' b') z w)
        (fderiv ℝ (puncturedMap a b) z w),
      fderiv_puncturedMap_ae hp hp' hn hzD w, fderiv_puncturedMap_ae hp hp' h hzD w,
      rep_ae_eq z.2, rep_ae_eq w.2, coeFn_timeDeriv w.2, coeFn_timeDeriv z.2,
      indicatorConstLp_coeFn (p := p) (hs := hK) (hμs := hμ) (c := (1 : ℝ)),
      ae_mem_interior C] with x hsub hfn hf hz hw hΛw hΛz hχ hxi
    have hx : x ∈ openStrip := interior_strip_eq_openStrip ▸ hxi
    rw [hsub, Pi.sub_apply, hfn, hf]
    set zx : TR.Jet d := (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x
    set wx : TR.Jet d := (w.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x
    have hzv : zx.1 ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2
      ((congrArg norm hz).trans_le ((norm_rep_le_sectionEval hp hp' _ x).trans hzr))
    have hmem : (z.1, zx.1) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
      ⟨hzD.1, closedBall_subset_ball hrρ hzv⟩
    have hUo : IsOpen (U ×ˢ ball (0 : Fin d → ℂ) ρ) := h.isOpen.prod isOpen_ball
    have hsl : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
        {f : ℝ × ℝ → P × (Fin d → ℂ) → α},
        ContDiffOn ℝ ∞ (fun y : (ℝ × ℝ) × P × (Fin d → ℂ) => f y.1 y.2)
          (puncturedStrip C ×ˢ (U ×ˢ ball 0 ρ)) → DifferentiableAt ℝ (f x) (z.1, zx.1) :=
      fun {α} _ _ {f} hf' => ((hf'.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y hy => ⟨openStrip_subset_puncturedStrip hx, hy⟩).contDiffAt
          (hUo.mem_nhds hmem)).differentiableAt (by simp)
    by_cases hxK : x ∈ K
    · have hχ1 : ‖χ x‖ = 1 := by
        rw [hχ, indicator_of_mem hxK]
        simp
      obtain ⟨c₀, c₁, c₂⟩ := hclose x ⟨hxK, hx⟩ zx.1 hzv
      have hbd := norm_fderiv_jetExpr_sub_le (w := wx) (e := w.1) (σ := scale C x) (M := M)
        (hsl h.contDiffOn_lead) (hsl hn.contDiffOn_lead) (hsl h.contDiffOn_zero)
        (hsl hn.contDiffOn_zero)
        (by rw [abs_of_pos (scale_spec C x).1]; exact (scale_spec C x).2.1) c₀ c₁ c₂
        (max_le hM.1 ((congrArg norm hw).trans_le
          ((norm_rep_le_sectionEval hp hp' _ x).trans hM.2)))
      have hjet : ∀ (α : TR.LeadCoeff d P) (β : TR.ZeroCoeff d P),
          TR.jetExpr α (fun y q => scale C x • β y q) x = TR.jetExpr α (scaledZero C β) x :=
        fun α β => funext fun _ => by simp only [TR.jetExpr, scaledZero]
      rw [hjet, hjet] at hbd
      refine le_of_le_of_eq hbd ?_
      rw [hΛw, hΛz, hχ1, mul_one]
    · have heq : TR.jetExpr a' (scaledZero C b') x =ᶠ[𝓝 (z.1, zx)]
          TR.jetExpr a (scaledZero C b) x := by
        have hc' : ContinuousAt (fun y : P × TR.Jet d => (y.1, y.2.1)) (z.1, zx) := by fun_prop
        filter_upwards [hc'.eventually_mem (hUo.mem_nhds hmem)] with y hy
        obtain ⟨ea, eb⟩ := hagree x (openStrip_subset_puncturedStrip hx) hxK _ hy
        simp only [TR.jetExpr, scaledZero, ea, eb]
      rw [heq.fderiv_eq, sub_self, norm_zero]
      exact add_nonneg (mul_nonneg hε (norm_nonneg _))
        (add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
          (mul_nonneg (by positivity) (norm_nonneg _)))
  · have hw2 : ‖timeDeriv w.2‖ ≤ ‖(timeDeriv : PuncturedSections d hC p →L[ℝ] _)‖ * ‖w‖ :=
      ((timeDeriv : PuncturedSections d hC p →L[ℝ] _).le_opNorm _).trans 
        (mul_le_mul_of_nonneg_left (norm_snd_le w) (ContinuousLinearMap.opNorm_nonneg _))
    calc ε * ‖timeDeriv w.2‖ + (ε * M * ‖timeDeriv z.2‖ + ε * M * ‖χ‖)
        ≤ ε * (‖(timeDeriv : PuncturedSections d hC p →L[ℝ] _)‖ * ‖w‖) +
          (ε * M * ‖timeDeriv z.2‖ + ε * M * ‖χ‖) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hw2 hε) _
      _ = _ := by simp only [M]; ring

/-- **The derivatives converge.**  When the coefficients agree outside a set of finite measure
and converge on it with the first derivatives, the derivatives of the equations converge in
operator norm, jointly with the point. -/
theorem tendsto_fderiv_puncturedMap_of_agree (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsPuncturedCoeff C U ρ R a b) (hn : ∀ i, ∃ R', IsPuncturedCoeff C U ρ R' (an i) (bn i))
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hμ : puncturedMeasure C K ≠ ⊤)
    (hagree : ∀ i, ∀ x ∈ puncturedStrip C, x ∉ K → ∀ q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      an i x q = a x q ∧ bn i x q = b x q)
    {z₀ : P × PuncturedSections d hC p} (hz₀ : z₀ ∈ puncturedDomain U ρ)
    (hclose : ∀ r < ρ, ∀ ε > 0, ∀ᶠ q : ι × P in l ×ˢ 𝓝 z₀.1, ∀ x ∈ K ∩ openStrip,
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖an q.1 x (q.2, v) - a x (q.2, v)‖ ≤ ε ∧
        ‖fderiv ℝ (an q.1 x) (q.2, v) - fderiv ℝ (a x) (q.2, v)‖ ≤ ε ∧
        ‖fderiv ℝ (bn q.1 x) (q.2, v) - fderiv ℝ (b x) (q.2, v)‖ ≤ ε) :
    Tendsto (fun q : ι × (P × PuncturedSections d hC p) =>
        fderiv ℝ (puncturedMap (an q.1) (bn q.1)) q.2) (l ×ˢ 𝓝 z₀)
      (𝓝 (fderiv ℝ (puncturedMap a b) z₀)) := by
  have hopen := isOpen_puncturedDomain (d := d) (hC := hC) (p := p) hp hp' h.isOpen ρ
  have hc := ((contDiffOn_puncturedMap (hC := hC) hp hp' h).continuousOn_fderiv_of_isOpen hopen
    (by simp)).continuousAt (hopen.mem_nhds hz₀)
  obtain ⟨r, hrE, hrρ⟩ := exists_between ((mem_puncturedDomain_iff hp hp').1 hz₀).2
  set T : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) := timeDeriv
  set χ := indicatorConstLp p hK hμ (1 : ℝ)
  set E := sectionEval (d := d) (hC := hC) (p := p) hp hp'
  set G : ℝ := ‖T‖ + max 1 ‖E‖ * ((‖T z₀.2‖ + 1) + ‖χ‖)
  refine (Metric.tendsto_nhds
    (α := P × PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))).2
      fun η hη => ?_
  have hG0 : 0 ≤ G := by positivity
  obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ε * G < η / 2 :=
    ⟨η / 2 / (G + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hclose r hrρ ε hε)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ puncturedDomain U ρ ∧ ‖E z.2‖ ≤ r ∧ z.1 ∈ B ∧
      ‖T z.2‖ ≤ ‖T z₀.2‖ + 1 ∧
      dist (fderiv ℝ (puncturedMap a b) z) (fderiv ℝ (puncturedMap a b) z₀) < η / 2 :=
    (hopen.eventually_mem hz₀).and <| (((E.continuous.comp continuous_snd).norm.continuousAt
      (x := z₀)).eventually (eventually_le_nhds hrE)).and <| ((continuous_fst.continuousAt
      (x := z₀)).eventually_mem hB).and <|
      (((T.continuous.comp continuous_snd).norm.continuousAt (x := z₀)).eventually
        (eventually_le_nhds (lt_add_one _))).and
      ((Metric.tendsto_nhds
        (α := P × PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C))).1
          hc.tendsto _ (half_pos hη))
  filter_upwards [prod_mem_prod hA hev] with q hq
  obtain ⟨hi, hzD, hzr, hzB, hz1, hdist⟩ := hq
  obtain ⟨R', hni⟩ := hn q.1
  have hcl : ∀ x ∈ K ∩ openStrip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖an q.1 x (q.2.1, v) - a x (q.2.1, v)‖ ≤ ε ∧
      ‖fderiv ℝ (an q.1 x) (q.2.1, v) - fderiv ℝ (a x) (q.2.1, v)‖ ≤ ε ∧
      ‖fderiv ℝ (bn q.1 x) (q.2.1, v) - fderiv ℝ (b x) (q.2.1, v)‖ ≤ ε :=
    hAB (a := (q.1, q.2.1)) (mk_mem_prod hi hzB)
  have hle := norm_fderiv_puncturedMap_sub_le (hC := hC) (p := p) (a := a) (b := b) (a' := an q.1)
    (b' := bn q.1) (z := q.2) (ε := ε) (r := r) hp hp' h hni hK hμ (hagree q.1) hzD hε.le hrρ hzr
    hcl
  have hle₁ := (dist_eq_norm (E := P × PuncturedSections d hC p →L[ℝ]
    Lp (Fin d → ℂ) p (puncturedMeasure C)) (fderiv ℝ (puncturedMap (an q.1) (bn q.1)) q.2)
      (fderiv ℝ (puncturedMap a b) q.2)).trans_le hle
  have hle' : ε * (‖T‖ + max 1 ‖E‖ * (‖T q.2.2‖ + ‖χ‖)) ≤ ε * G :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left hz1 _) (zero_le_one.trans (le_max_left _ _))) _) hε.le
  refine (dist_triangle _ (fderiv ℝ (puncturedMap a b) q.2) _).trans_lt ?_
  linarith

end FloerAnalysis.Punctured
