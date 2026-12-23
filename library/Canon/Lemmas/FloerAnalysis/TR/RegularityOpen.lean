/-
Regularity of discs in a chart family is open.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose
import Canon.Lemmas.FloerAnalysis.TR.CoefficientContinuity
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Regularity is open in a chart family

The linearisation of a quasilinear map depends continuously, in operator norm, on coefficients
that converge uniformly with their fibre derivatives and on the point.  In a chart family the
coefficients of converging paths converge so, hence the linearisation at converging sections
converges, and sections near a regular one with Fredholm linearisation are regular.

## Main results

* `FloerAnalysis.norm_deriv_sub_deriv_le_of_close`: two coefficient families at one point.
* `FloerAnalysis.TR.tendsto_fderiv_stripMap_slice`: continuity of the derivative of the equation.
* `FloerAnalysis.TR.tendsto_linearisation`: continuity of the linearisation.
* `FloerAnalysis.TR.eventually_surjective_linearisation`: regularity persists.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- At one point the linearisations for two families of coefficients that are `ε`-close on the
ball of its values differ by at most a multiple of `ε`. -/
theorem norm_deriv_sub_deriv_le_of_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (J : GLUB.Jets μ p V W)
    (c c' : GLUB.Coefficients μ p V) {w : W} (hw : c.InBall J w) (hw' : c'.InBall J w) {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ∀ᵐ q ∂μ, ‖c'.a q (J.val w q) - c.a q (J.val w q)‖ ≤ ε ∧
      ‖c'.Da q (J.val w q) - c.Da q (J.val w q)‖ ≤ ε ∧
      ‖c'.Db q (J.val w q) - c.Db q (J.val w q)‖ ≤ ε) :
    ‖c'.deriv J hw' - c.deriv J hw‖ ≤ ε * (‖J.dt‖ + J.supConst * ‖J.dt w‖ + ‖J.val‖) := by
  have hS := J.supConst_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := ![ε, ε * (J.supConst * ‖δ‖), ε])
    (g := ![J.dt δ, J.dt w, J.val δ]) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp <;> positivity
  · filter_upwards [Lp.coeFn_sub (c'.deriv J hw' δ) (c.deriv J hw δ), c.coeFn_deriv J hw δ,
      c'.coeFn_deriv J hw' δ, hclose, J.ae_norm_val_le δ] with q h₁ h₂ h₃ ⟨ha, hA, hB⟩ hδ
    rw [sub_apply, h₁, Pi.sub_apply, h₂, h₃]
    simp only [GLUB.Coefficients.derivFun, GLUB.quasilinearDeriv, Fin.sum_univ_three,
      Matrix.cons_val]
    have e : ∀ (g : V) (A A' D D' B B' : V), g + A' + D' + B' - (g + A + D + B) =
        (A' - A) + (D' - D) + (B' - B) := fun g A A' D D' B B' => by abel
    rw [e]
    refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [← sub_apply]
      exact ContinuousLinearMap.le_of_opNorm_le _ ha _
    · rw [← sub_apply, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA hδ (norm_nonneg _) hε)
    · rw [← sub_apply]
      exact ContinuousLinearMap.le_of_opNorm_le _ hB _
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    have h₁ := mul_le_mul_of_nonneg_left (J.dt.le_opNorm δ) hε
    have h₂ := mul_le_mul_of_nonneg_left (J.val.le_opNorm δ) hε
    linear_combination h₁ + h₂

/-- The linearisations for two families of coefficients at two points differ by at most a
multiple of the closeness of the families at the second point and of the distance of the points. -/
theorem norm_deriv_sub_deriv_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (J : GLUB.Jets μ p V W)
    (c c' : GLUB.Coefficients μ p V) {w₀ w : W} (hw₀ : c.InBall J w₀) (hw : c.InBall J w)
    (hw' : c'.InBall J w) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ᵐ q ∂μ, ‖c'.a q (J.val w q) - c.a q (J.val w q)‖ ≤ ε ∧
      ‖c'.Da q (J.val w q) - c.Da q (J.val w q)‖ ≤ ε ∧
      ‖c'.Db q (J.val w q) - c.Db q (J.val w q)‖ ≤ ε) :
    ‖c'.deriv J hw' - c.deriv J hw₀‖ ≤ ε * (‖J.dt‖ + J.supConst * ‖J.dt w‖ + ‖J.val‖) +
      c.bound * (J.supConst * ‖J.dt‖ + J.supConst * J.supConst * ‖J.dt w₀‖ +
        J.supConst * ‖J.val‖ + J.supConst * ‖J.dt‖) * ‖w - w₀‖ := by
  have hS := J.supConst_nonneg
  have hB := c.bound_nonneg
  have hsame : ‖c.deriv J hw - c.deriv J hw₀‖ ≤
      c.bound * (J.supConst * ‖J.dt‖ + J.supConst * J.supConst * ‖J.dt w₀‖ +
        J.supConst * ‖J.val‖ + J.supConst * ‖J.dt‖) * ‖w - w₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
    refine (GLUA.norm_deriv_sub_deriv_le (J := J) (c := c) (c' := c) hw₀ hw
      le_rfl (A := univ) (Eventually.of_forall fun q _ => ⟨rfl, rfl, rfl⟩)
      (ε := J.supConst * ‖w - w₀‖) (by positivity) ?_
      (e := J.dt (w - w₀)) ?_ δ (u := (c.deriv J hw - c.deriv J hw₀) δ) ?_).trans ?_
    · filter_upwards [J.ae_norm_val_le (w - w₀),
        (J.val.map_sub w w₀).symm ▸ Lp.coeFn_sub (J.val w) (J.val w₀)] with q h₁ h₂ _
      rw [h₂, Pi.sub_apply] at h₁
      rwa [norm_sub_rev]
    · filter_upwards [(J.dt.map_sub w w₀).symm ▸ Lp.coeFn_sub (J.dt w) (J.dt w₀)] with q h₂ _
      rw [h₂, Pi.sub_apply, norm_sub_rev]
    · filter_upwards [Lp.coeFn_sub (c.deriv J hw δ) (c.deriv J hw₀ δ)] with q h₂
      rw [indicator_of_mem (mem_univ q), sub_apply, h₂, Pi.sub_apply, norm_sub_rev]
    · linear_combination mul_le_mul_of_nonneg_left (J.dt.le_opNorm (w - w₀))
        (mul_nonneg hB (mul_nonneg hS (norm_nonneg δ)))
  have hmid := norm_deriv_sub_deriv_le_of_close J c c' hw hw' hε hclose
  have := norm_sub_le_norm_sub_add_norm_sub (c'.deriv J hw') (c.deriv J hw) (c.deriv J hw₀)
  linarith

/-- Uniform convergence in a normed group, in terms of the norm. -/
theorem eventually_forall_norm_sub_le {ι α : Type*} {l : Filter ι} {s : Set α} (E : Type*)
    [SeminormedAddCommGroup E] {F : ι → α → E} {f : α → E} (h : TendstoUniformlyOn F f l s)
    {e : ℝ} (he : 0 < e) : ∀ᶠ i in l, ∀ x ∈ s, ‖F i x - f x‖ ≤ e :=
  (Metric.tendstoUniformlyOn_iff.1 h e he).mono fun i hi x hx => by
    rw [← dist_eq_norm, dist_comm]
    exact (hi x hx).le

namespace TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Within the ball the derivative of the leading coefficient is the fibre derivative of the
family it comes from. -/
theorem ae_Da_eq_fderiv {C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
    {a : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (ha : ∀ x v, C.a x v = a x v)
    {r : ℝ} (hr : r < C.radius) :
    ∀ᵐ x ∂volume.restrict strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      C.Da x v = fderiv ℝ (a x) v := by
  filter_upwards [C.ae_hasFDeriv_a] with x hx v hv
  have hv' : v ∈ ball (0 : Fin d → ℂ) C.radius := closedBall_subset_ball hr hv
  rw [← funext (ha x)]
  exact ((hx v (ball_subset_closedBall hv')).hasFDerivAt
    (mem_of_superset (isOpen_ball.mem_nhds hv') ball_subset_closedBall)).fderiv.symm

omit [Fact (1 ≤ p)] in
/-- Coefficient families whose functions are close on a smaller ball, with their fibre
derivatives, are close at every map with values in it. -/
theorem ae_coefficients_close {C C' : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
    {a a' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b b' : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)} {R₂ r e : ℝ}
    (ha : ∀ x v, C.a x v = a x v) (ha' : ∀ x v, C'.a x v = a' x v)
    (hb : ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) R₂, C.Db x v = fderiv ℝ (b x) v)
    (hb' : ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) R₂, C'.Db x v = fderiv ℝ (b' x) v)
    (hR₂ : r ≤ R₂) (hr : r < C.radius) (hr' : r < C'.radius)
    (hclose : ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ‖a' x v - a x v‖ ≤ e ∧
      ‖fderiv ℝ (a' x) v - fderiv ℝ (a x) v‖ ≤ e ∧ ‖fderiv ℝ (b' x) v - fderiv ℝ (b x) v‖ ≤ e)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : ∀ᵐ q ∂volume.restrict strip, ‖f q‖ ≤ r) :
    ∀ᵐ q ∂volume.restrict strip, ‖C'.a q (f q) - C.a q (f q)‖ ≤ e ∧
      ‖C'.Da q (f q) - C.Da q (f q)‖ ≤ e ∧ ‖C'.Db q (f q) - C.Db q (f q)‖ ≤ e := by
  filter_upwards [hf, (ae_restrict_mem CR.measurableSet_strip :
    ∀ᵐ q ∂volume.restrict strip, q ∈ strip), ae_Da_eq_fderiv ha hr,
    ae_Da_eq_fderiv ha' hr'] with q hq hqs h₁ h₂
  have hv : f q ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 hq
  have hv₂ := closedBall_subset_closedBall hR₂ hv
  rw [ha', ha, h₁ _ hv, h₂ _ hv, hb' q hqs _ hv₂, hb q hqs _ hv₂]
  exact hclose q hqs _ hv

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {ι : Type*} {l : Filter ι} {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X] in
/-- **The derivative of the strip equation is continuous.**  Coefficients that converge uniformly
with their fibre derivatives on smaller balls, and converging sections, give derivatives in the
section that converge in operator norm. -/
theorem tendsto_fderiv_stripMap_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {R' : ℝ} {c : P} (hp : 2 < p) (hp' : p ≠ ⊤) (hc : c ∈ U)
    {a : ι → LeadCoeff d P} {b : ι → ZeroCoeff d P} {a₀ : LeadCoeff d P} {b₀ : ZeroCoeff d P}
    (hsc : ∀ i, IsStripCoeff U ρ R' (a i) (b i)) (hsc₀ : IsStripCoeff U ρ R' a₀ b₀)
    (hclose : ∀ r < ρ, ∀ e > 0, ∀ᶠ i in l, ∀ x ∈ strip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖a i x (c, v) - a₀ x (c, v)‖ ≤ e ∧
        ‖fderiv ℝ (fun v => a i x (c, v)) v - fderiv ℝ (fun v => a₀ x (c, v)) v‖ ≤ e ∧
        ‖fderiv ℝ (fun v => b i x (c, v)) v - fderiv ℝ (fun v => b₀ x (c, v)) v‖ ≤ e)
    {ξ : ι → StripSections d p} {ξ₀ : StripSections d p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r) (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto (fun i => fderiv ℝ (fun η => stripMap (a i) (b i) (c, η)) (ξ i)) l
      (𝓝 (fderiv ℝ (fun η => stripMap a₀ b₀ (c, η)) ξ₀)) := by
  obtain ⟨r, hrρ, hle⟩ := hξ₀
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hrρ
  obtain ⟨r₂, hr₂, hr₂ρ⟩ := exists_between hr₁ρ
  obtain ⟨Jt, -, hJt⟩ := exists_stripJets (d := d) hp hp'
  obtain ⟨C, hCr, hCa, hCb, hCD⟩ :=
    exists_coefficients_of_isStripCoeff p hsc₀ hc (show 0 < r₂ by linarith) hr₂ρ
  choose Cn hCnr hCna hCnb hCnD using fun i =>
    exists_coefficients_of_isStripCoeff p (hsc i) hc (show 0 < r₂ by linarith) hr₂ρ
  have hval : ∀ ζ : StripSections d p, ∀ᵐ q ∂volume.restrict strip,
      Jt.val ζ q = CR.rep ζ q := fun ζ => by
    filter_upwards [hJt ζ, CR.rep_ae_eq ζ] with q hq hq' using hq.1.trans hq'
  -- the values of nearby sections
  have hbd : ∀ {ζ : StripSections d p}, ‖stripEval hp hp' ζ‖ ≤ r₁ →
      ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ζ q‖ ≤ r₁ := fun {ζ} hζ =>
    (hval ζ).mono fun q hq => by rw [hq]; exact (norm_rep_le_stripEval hp hp' ζ q).trans hζ
  have hball₀ : ‖stripEval hp hp' ξ₀‖ ≤ r₁ :=
    ((BoundedContinuousFunction.norm_le hr0).2 fun q => by
      rw [stripEval_apply]; exact hle _).trans hr₁.le
  have hball : ∀ᶠ i in l, ‖stripEval hp hp' (ξ i)‖ ≤ r₁ :=
    (((stripEval hp hp').continuous.norm.tendsto ξ₀).comp hξ).eventually_le_const
      (((BoundedContinuousFunction.norm_le hr0).2 fun q => by
        rw [stripEval_apply]; exact hle _).trans_lt hr₁)
  have hin : ∀ {C' : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
      {ζ : StripSections d p}, C'.radius = r₂ → (∀ᵐ q ∂volume.restrict strip,
        ‖Jt.val ζ q‖ ≤ r₁) → C'.InBall Jt ζ := fun hC' hζ =>
    hζ.mono fun q hq => by rw [mem_closedBall_zero_iff, hC']; linarith
  set G : ℝ → ℝ := fun e => e * (‖Jt.dt‖ + Jt.supConst * (‖Jt.dt ξ₀‖ + ‖Jt.dt‖) + ‖Jt.val‖)
  refine (Metric.tendsto_nhds
    (α := StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip))).2 fun η hη => ?_
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    have : Continuous G := by fun_prop
    simpa [G] using this.tendsto 0
  obtain ⟨e, heη, he : 0 < e⟩ := (((hG.eventually_le_const (half_pos hη)).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set M : ℝ := C.bound * (Jt.supConst * ‖Jt.dt‖ + Jt.supConst * Jt.supConst * ‖Jt.dt ξ₀‖ +
    Jt.supConst * ‖Jt.val‖ + Jt.supConst * ‖Jt.dt‖) with hM
  have hδ : Tendsto (fun i => M * ‖ξ i - ξ₀‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hξ).const_mul M
  have hd : ∀ {C' : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
      {a' : LeadCoeff d P} {b' : ZeroCoeff d P} {ζ : StripSections d p} (hC' : C'.radius = r₂),
      (∀ x v, C'.a x v = a' x (c, v)) → (∀ x v, C'.b x v = b' x (c, v)) →
      ∀ (hζ : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ζ q‖ ≤ r₁),
        fderiv ℝ (fun η => stripMap a' b' (c, η)) ζ = C'.deriv Jt (hin hC' hζ) :=
    fun hC' ha hb hζ =>
    (fderiv_stripMap_slice Jt hJt ha hb (hin hC' hζ) (sub_pos.2 hr₂)
      (hζ.mono fun q hq => by rw [hC']; linarith)).fderiv
  filter_upwards [hball, hδ.eventually_lt_const (half_pos hη),
    (tendsto_iff_norm_sub_tendsto_zero.1 hξ).eventually_le_const one_pos,
    hclose r₁ hr₁ρ e he] with i hi hiδ hi1 hcl
  rw [hd (hCnr i) (hCna i) (hCnb i) (hbd hi), hd hCr hCa hCb (hbd hball₀)]
  refine (dist_eq_norm (E := StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip))
    _ _).trans_lt ?_
  have hclose' := ae_coefficients_close (a := fun q v => a₀ q (c, v))
    (a' := fun q v => a i q (c, v)) (b := fun q v => b₀ q (c, v))
    (b' := fun q v => b i q (c, v)) (e := e) hCa (hCna i) hCD (hCnD i) hr₂.le
    (hCr.symm ▸ hr₂) ((hCnr i).symm ▸ hr₂) hcl (hbd hi)
  refine (norm_deriv_sub_deriv_le_add Jt C (Cn i) (hin hCr (hbd hball₀)) (hin hCr (hbd hi))
    (hin (hCnr i) (hbd hi)) he.le hclose').trans_lt ?_
  have h₁ : ‖Jt.dt (ξ i)‖ ≤ ‖Jt.dt ξ₀‖ + ‖Jt.dt‖ := by
    have h₂ := norm_le_norm_sub_add (Jt.dt (ξ i)) (Jt.dt ξ₀)
    rw [← map_sub] at h₂
    have h₃ := (Jt.dt.le_opNorm (ξ i - ξ₀)).trans (mul_le_of_le_one_right Jt.dt.opNorm_nonneg hi1)
    linarith
  have h₂ : e * (‖Jt.dt‖ + Jt.supConst * ‖Jt.dt (ξ i)‖ + ‖Jt.val‖) ≤ G e := by
    have := mul_le_mul_of_nonneg_left h₁ Jt.supConst_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  linarith

/-- **The linearisation is continuous.**  In a chart family, converging paths and converging
sections give linearisations that converge in operator norm. -/
theorem tendsto_linearisation (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hsc : ∀ i, IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J i) (chartZero Φ fun _ => J i))
    (hsc₀ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J₀) (chartZero Φ fun _ => J₀))
    (ht : Tendsto J l (𝓝 J₀)) {ξ : ι → StripSections d p} {ξ₀ : StripSections d p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r) (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    Tendsto (fun i => linearisation Φ (J i) (ξ i)) l (𝓝 (linearisation Φ J₀ ξ₀)) := by
  have hlin : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X},
      IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
        (chartLead Φ fun _ => K) (chartZero Φ fun _ => K) →
      ∀ {ζ : StripSections d p}, (∃ r < ρ, ∀ q, ‖CR.rep ζ q‖ ≤ r) →
        linearisation Φ K ζ = fderiv ℝ (fun η : StripSections d p =>
          stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ζ := fun {K} hK {ζ} hζ =>
    (((contDiffOn_stripMap hp hp' hK).contDiffAt ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
      (x := ((0 : EuclideanSpace ℝ (Fin 0)), ζ)) ⟨trivial, hζ⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_right _ ζ) |>.fderiv.symm
  rw [hlin hsc₀ hξ₀]
  have hev : ∀ᶠ i in l, ∃ r < ρ, ∀ q, ‖CR.rep (ξ i) q‖ ≤ r := by
    have hO := (isOpen_stripDomain (d := d) (p := p) hp hp'
      (isOpen_univ : IsOpen (univ : Set (EuclideanSpace ℝ (Fin 0)))) ρ).preimage
        (Continuous.prodMk_right (0 : EuclideanSpace ℝ (Fin 0)))
    exact (hξ.eventually_mem (hO.mem_nhds ⟨trivial, hξ₀⟩)).mono fun i hi => hi.2
  refine (tendsto_fderiv_stripMap_slice hp hp' (mem_univ _) hsc hsc₀ (fun r hr e he => ?_) hξ₀
    hξ).congr' (hev.mono fun i hi => (hlin (hsc i) hi).symm)
  obtain ⟨hA, hA'⟩ := h.tendstoUniformlyOn_chartA hJ hJ₀ ht hr
  obtain ⟨-, hB'⟩ := h.tendstoUniformlyOn_chartB hJ hJ₀ ht hr
  filter_upwards [eventually_forall_norm_sub_le ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hA he,
    eventually_forall_norm_sub_le ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hA' he,
    eventually_forall_norm_sub_le ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hB' he]
    with i ha hDa hDb q hq v hv
  exact ⟨ha (q, v) ⟨hq, hv⟩, hDa (q, v) ⟨hq, hv⟩, hDb (q, v) ⟨hq, hv⟩⟩

/-- **Regularity persists.**  Sections converging to one at which the linearisation is onto and
Fredholm are, for the converging paths, eventually regular. -/
theorem eventually_surjective_linearisation (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hsc : ∀ i, IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J i) (chartZero Φ fun _ => J i))
    (hsc₀ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J₀) (chartZero Φ fun _ => J₀))
    (ht : Tendsto J l (𝓝 J₀)) {ξ : ι → StripSections d p} {ξ₀ : StripSections d p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r) (hξ : Tendsto ξ l (𝓝 ξ₀))
    (hfred : (linearisation Φ J₀ ξ₀).IsFredholm)
    (hsurj : Function.Surjective (linearisation Φ J₀ ξ₀)) :
    ∀ᶠ i in l, Function.Surjective (linearisation Φ (J i) (ξ i)) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have := hfred.finite_ker
  exact (tendsto_linearisation hp hp' h hJ hJ₀ hsc hsc₀ ht hξ₀ hξ).eventually
    (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))

end TR

end FloerAnalysis
