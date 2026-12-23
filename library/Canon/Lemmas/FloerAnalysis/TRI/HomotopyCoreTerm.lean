/-
The change of the equation with a parameter that moves the coefficients only over a core.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation

/-!
# A parameter that acts over a core

When coefficients with one real parameter are constant in it off the core of a punctured strip,
the difference of the equations at a parameter and at the base parameter is zero off the core and
there sees only the jets of the section.  So it is the same term for all sections that agree over
the core with a given one, it is strictly differentiable with the derivative in the parameter as
column, and it is at most a multiple of the parameter and the norm of the increment.

## Main results

* `FloerAnalysis.Punctured.exists_core_term`.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

/-- A smooth map of a point, a parameter and a value is Lipschitz in the parameter, uniformly over
a compact set of points and small parameters and values. -/
theorem exists_param_lipschitz {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {C : Finset ℝ} {U : Set ℝ}
    (hU : IsOpen U) {ρ r : ℝ} (hr : r < ρ) {f : ℝ × ℝ → ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × E => f q.1 q.2)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKS : K ⊆ puncturedStrip C) {c : ℝ} {δ : ℝ}
    (hδ : closedBall c δ ⊆ U) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ∀ t ∈ closedBall c δ, ∀ w ∈ closedBall (0 : E) r,
      ‖f x (t, w) - f x (c, w)‖ ≤ B * |t - c| := by
  set S := puncturedStrip C ×ˢ U ×ˢ ball (0 : E) ρ
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_puncturedStrip C).prod (hU.prod isOpen_ball).uniqueDiffOn
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsub : K ×ˢ closedBall c δ ×ˢ closedBall (0 : E) r ⊆ S :=
    prod_mono hKS (prod_mono hδ (closedBall_subset_ball hr))
  obtain ⟨B, hB⟩ := (hK.prod ((isCompact_closedBall c δ).prod
    (isCompact_closedBall (0 : E) r))).exists_bound_of_continuousOn
      ((hf.continuousOn_fderivWithin hS (by simp)).mono hsub)
  refine ⟨max B 0, le_max_right _ _, fun x hx t ht w hw => ?_⟩
  rcases lt_or_ge δ 0 with hδ0 | hδ0
  · exact absurd (mem_closedBall.1 ht) (not_le.2 (hδ0.trans_le dist_nonneg))
  set L : ℝ →L[ℝ] (ℝ × ℝ) × ℝ × E :=
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × E)).comp (ContinuousLinearMap.inl ℝ ℝ E)
  have hd : ∀ s ∈ closedBall c δ, HasFDerivWithinAt (fun s => f x (s, w))
      ((fderivWithin ℝ (fun q : (ℝ × ℝ) × ℝ × E => f q.1 q.2) S (x, s, w)).comp L)
      (closedBall c δ) s := fun s hs => by
    have hg : HasFDerivAt (fun s : ℝ => (x, (s, w))) L s :=
      (hasFDerivAt_prodMk_right x (s, w)).comp s (hasFDerivAt_prodMk_left s w)
    have hm : MapsTo (fun s : ℝ => (x, (s, w))) (closedBall c δ) S := fun s' hs' =>
      hsub ⟨hx, hs', hw⟩
    exact ((hf.differentiableOn (by simp) (x, s, w)
      (hsub ⟨hx, hs, hw⟩)).hasFDerivWithinAt).comp s hg.hasFDerivWithinAt hm
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun s => by
    simp [L, Prod.norm_def]
  refine ((convex_closedBall c δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun s hs => ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hL)).trans
        ((hB _ ⟨hx, hs, hw⟩).trans (le_max_left _ _)))
    (mem_closedBall_self hδ0) ht).trans_eq (by rw [Real.norm_eq_abs])

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {U : Set ℝ} {ρ R Rc r : ℝ}
  {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {c₀ : ℝ}

/-- The change of the expression between two parameters. -/
def coreChange (C : Finset ℝ) (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (c₀ t : ℝ)
    (x : ℝ × ℝ) (j : TR.Jet d) : Fin d → ℂ :=
  TR.jetExpr a (scaledZero C b) x (c₀ + t, j) - TR.jetExpr a (scaledZero C b) x (c₀, j)

/-- The change through the changes of the coefficients. -/
theorem coreChange_eq (C : Finset ℝ) (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (c₀ t : ℝ)
    (x : ℝ × ℝ) (j : TR.Jet d) :
    coreChange C a b c₀ t x j = (a x (c₀ + t, j.1) - a x (c₀, j.1)) j.2.2 +
      scale C x • (b x (c₀ + t, j.1) - b x (c₀, j.1)) := by
  simp only [coreChange, TR.jetExpr, scaledZero, sub_apply, smul_sub]
  abel

/-- Off the core the change vanishes; on it it is a multiple of the parameter. -/
theorem exists_coreChange_bound (hab : IsPuncturedCoeff C U ρ R a b) (hr : r < ρ) {δ : ℝ}
    (hδ : closedBall c₀ δ ⊆ U)
    (hconst : ∀ x ∈ puncturedStrip C, x ∉ core C Rc → ∀ t ∈ U, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      a x (t, w) = a x (c₀, w) ∧ b x (t, w) = b x (c₀, w)) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ puncturedStrip C, ∀ t : ℝ, |t| ≤ δ → ∀ j : TR.Jet d, ‖j.1‖ ≤ r →
      (x ∉ core C Rc → coreChange C a b c₀ t x j = 0) ∧
      ‖coreChange C a b c₀ t x j‖ ≤ B * |t| * (‖j‖ + (core C Rc).indicator (fun _ => 1) x) := by
  have hK := isCompact_core C Rc
  obtain ⟨B₁, hB₁, h₁⟩ := exists_param_lipschitz hab.isOpen hr hab.contDiffOn_lead hK
    core_subset hδ
  obtain ⟨B₂, hB₂, h₂⟩ := exists_param_lipschitz hab.isOpen hr hab.contDiffOn_zero hK
    core_subset hδ
  refine ⟨max B₁ B₂, le_max_of_le_left hB₁, fun x hx t ht j hj => ?_⟩
  have htU : c₀ + t ∈ closedBall c₀ δ := by
    rwa [mem_closedBall, Real.dist_eq, add_sub_cancel_left]
  have hw : j.1 ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 hj
  have hzero : x ∉ core C Rc → coreChange C a b c₀ t x j = 0 := fun hxc => by
    obtain ⟨e₁, e₂⟩ := hconst x hx hxc _ (hδ htU) _ (closedBall_subset_ball hr hw)
    rw [coreChange_eq, e₁, e₂, sub_self, sub_self, zero_apply, smul_zero, add_zero]
  refine ⟨hzero, ?_⟩
  by_cases hxc : x ∈ core C Rc
  · rw [indicator_of_mem hxc, coreChange_eq]
    have e₁ := h₁ x hxc _ htU _ hw
    have e₂ := h₂ x hxc _ htU _ hw
    rw [add_sub_cancel_left] at e₁ e₂
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, mul_add, mul_one]
    refine add_le_add (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (e₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))) ?_
      (norm_nonneg _) (by positivity)))) ?_
    · exact (norm_snd_le j.2).trans (norm_snd_le j)
    · rw [Real.norm_eq_abs, abs_of_pos (scale_spec C x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scale_spec C x).2.1).trans
        (e₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t)))
  · rw [hzero hxc, indicator_of_notMem hxc, norm_zero]
    positivity

variable {hC : IsSpaced C} {ξ₀ : PuncturedSections d hC p}

/-- The change as a map on increments and parameters. -/
def coreTerm (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (c₀ : ℝ)
    (ξ₀ : PuncturedSections d hC p) (z : PuncturedSections d hC p × ℝ) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  puncturedMap a b (c₀ + z.2, ξ₀ + z.1) - puncturedMap a b (c₀, ξ₀ + z.1)

/-- The derivative of the equation in the parameter. -/
def parameterColumn (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (c₀ : ℝ)
    (ξ₀ : PuncturedSections d hC p) : Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  fderiv ℝ (puncturedMap a b) (c₀, ξ₀) (1, 0)

/-- The change is strictly differentiable at the origin, with the column as its derivative. -/
theorem hasStrictFDerivAt_coreTerm (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hz : (c₀, ξ₀) ∈ puncturedDomain U ρ) :
    HasStrictFDerivAt (coreTerm a b c₀ ξ₀)
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight
        (parameterColumn a b c₀ ξ₀)) 0 := by
  have hd : HasStrictFDerivAt (puncturedMap a b) (fderiv ℝ (puncturedMap a b) (c₀, ξ₀))
      (c₀, ξ₀) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).hasStrictFDerivAt (by simp)
  set D := fderiv ℝ (puncturedMap a b) (c₀, ξ₀)
  have hg₁ : HasStrictFDerivAt (fun z : PuncturedSections d hC p × ℝ => (c₀ + z.2, ξ₀ + z.1))
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).prod
        (ContinuousLinearMap.fst ℝ (PuncturedSections d hC p) ℝ)) 0 :=
    (hasStrictFDerivAt_snd.const_add c₀).prodMk (hasStrictFDerivAt_fst.const_add ξ₀)
  have hg₂ : HasStrictFDerivAt (fun z : PuncturedSections d hC p × ℝ => (c₀, ξ₀ + z.1))
      ((0 : PuncturedSections d hC p × ℝ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.fst ℝ (PuncturedSections d hC p) ℝ)) 0 :=
    (hasStrictFDerivAt_const c₀ 0).prodMk (hasStrictFDerivAt_fst.const_add ξ₀)
  have e : (c₀ + (0 : PuncturedSections d hC p × ℝ).2,
      ξ₀ + (0 : PuncturedSections d hC p × ℝ).1) = (c₀, ξ₀) := by simp
  have h := ((e.symm ▸ hd).comp 0 hg₁).sub
    ((show (c₀, ξ₀) = (c₀, ξ₀ + (0 : PuncturedSections d hC p × ℝ).1) by simp) ▸ hd |>.comp 0 hg₂)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
    ContinuousLinearMap.smulRight_apply, parameterColumn, ← map_sub, ← map_smul]
  congr 1
  simp

/-- Where, high and low, the coefficients are constant in the parameter the column vanishes. -/
theorem parameterColumn_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hz : (c₀, ξ₀) ∈ puncturedDomain U ρ)
    (hconst : ∀ x ∈ puncturedStrip C, Rc < |x.2| → ∀ t ∈ U, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      a x (t, w) = a x (c₀, w) ∧ b x (t, w) = b x (c₀, w)) :
    ∀ᵐ x ∂puncturedMeasure C, Rc < |x.2| → parameterColumn a b c₀ ξ₀ x = 0 := by
  filter_upwards [fderiv_puncturedMap_ae hp hp' hab hz (1, 0), ae_mem_puncturedStrip C,
    rep_ae_eq ξ₀, Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure C)] with x hx hS hr h0 hR
  rw [parameterColumn, hx]
  set j : TR.Jet d := (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  obtain ⟨s, hs, hle⟩ := hz.2
  have hj : j.1 ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 ((hr ▸ hle x).trans_lt hs)
  have h0' : (((0 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) :
      ℝ × ℝ → TR.Jet d) x = 0 := h0
  rw [h0']
  by_cases hdf : DifferentiableAt ℝ (TR.jetExpr a (scaledZero C b) x) (c₀, j)
  · have hcomp : HasFDerivAt (fun t : ℝ => TR.jetExpr a (scaledZero C b) x (t, j))
        ((fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c₀, j)).comp
          (ContinuousLinearMap.inl ℝ ℝ (TR.Jet d))) c₀ :=
      HasFDerivAt.comp (f := fun t : ℝ => (t, j)) c₀ hdf.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := TR.Jet d) c₀ j)
    have hzero : HasFDerivAt (fun t : ℝ => TR.jetExpr a (scaledZero C b) x (t, j))
        (0 : ℝ →L[ℝ] Fin d → ℂ) c₀ :=
      (hasFDerivAt_const (TR.jetExpr a (scaledZero C b) x (c₀, j)) c₀).congr_of_eventuallyEq
        (eventually_of_mem (hab.isOpen.mem_nhds hz.1) fun t ht => by
          obtain ⟨e₁, e₂⟩ := hconst x hS hR t ht _ hj
          simp only [TR.jetExpr, scaledZero, e₁, e₂])
    have := congrArg (fun L : ℝ →L[ℝ] (Fin d → ℂ) => L 1) (hcomp.unique hzero)
    simpa using this
  · rw [fderiv_zero_of_not_differentiableAt hdf, zero_apply]

/-- The values of the change at increments. -/
theorem coreTerm_ae_self (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hr : r < ρ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : closedBall c₀ δ ⊆ U)
    {z : PuncturedSections d hC p × ℝ} (ht : |z.2| ≤ δ) (h₀ : ∀ x, ‖rep (ξ₀ + z.1) x‖ ≤ r) :
    coreTerm a b c₀ ξ₀ z =ᵐ[puncturedMeasure C] fun x => coreChange C a b c₀ z.2 x
      (((ξ₀ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have htU : c₀ + z.2 ∈ U := hδ (by rwa [mem_closedBall, Real.dist_eq, add_sub_cancel_left])
  have hcU : c₀ ∈ U := hδ (mem_closedBall_self hδ₀)
  filter_upwards [Lp.coeFn_sub (puncturedMap a b (c₀ + z.2, ξ₀ + z.1))
      (puncturedMap a b (c₀, ξ₀ + z.1)),
    puncturedMap_ae hp hp' hab (z := (c₀ + z.2, ξ₀ + z.1)) ⟨htU, r, hr, h₀⟩,
    puncturedMap_ae hp hp' hab (z := (c₀, ξ₀ + z.1)) ⟨hcU, r, hr, h₀⟩] with x e₁ e₂ e₃
  rw [coreTerm, e₁, Pi.sub_apply, e₂, e₃]
  rfl

/-- The values of the change at increments, for any section that agrees with `ξ₀` on the core. -/
theorem coreTerm_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b) (hr : r < ρ)
    {δ B : ℝ} (hδ₀ : 0 ≤ δ) (hδ : closedBall c₀ δ ⊆ U)
    (hB : ∀ x ∈ puncturedStrip C, ∀ t : ℝ, |t| ≤ δ → ∀ j : TR.Jet d, ‖j.1‖ ≤ r →
      (x ∉ core C Rc → coreChange C a b c₀ t x j = 0) ∧
      ‖coreChange C a b c₀ t x j‖ ≤ B * |t| * (‖j‖ + (core C Rc).indicator (fun _ => 1) x))
    {ξ : PuncturedSections d hC p}
    (hξ : ∀ᵐ x ∂puncturedMeasure C, x ∈ core C Rc →
      (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C)) x)
    {z : PuncturedSections d hC p × ℝ} (ht : |z.2| ≤ δ)
    (h₀ : ∀ x, ‖rep (ξ₀ + z.1) x‖ ≤ r) (h₁ : ∀ x, ‖rep (ξ + z.1) x‖ ≤ r) :
    coreTerm a b c₀ ξ₀ z =ᵐ[puncturedMeasure C] fun x => coreChange C a b c₀ z.2 x
      (((ξ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  filter_upwards [coreTerm_ae_self hp hp' hab hr hδ₀ hδ ht h₀,
    ae_mem_puncturedStrip C, rep_ae_eq (ξ₀ + z.1), rep_ae_eq (ξ + z.1), hξ,
    Lp.coeFn_add (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C))
      (z.1 : Lp (TR.Jet d) p (puncturedMeasure C)),
    Lp.coeFn_add (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
      (z.1 : Lp (TR.Jet d) p (puncturedMeasure C))] with x e₁ hS r₀ r₁ hcore a₀ a₁
  rw [e₁]
  by_cases hxc : x ∈ core C Rc
  · congr 1
    rw [Submodule.coe_add, Submodule.coe_add, a₀, a₁, Pi.add_apply, Pi.add_apply, hcore hxc]
  · rw [(hB x hS z.2 ht _ (r₀ ▸ h₀ x)).1 hxc, (hB x hS z.2 ht _ (r₁ ▸ h₁ x)).1 hxc]

/-- The change is at most a multiple of the parameter and the norm of the increment. -/
theorem norm_coreTerm_le (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hr : r < ρ) {δ B : ℝ} (hδ₀ : 0 ≤ δ) (hδ : closedBall c₀ δ ⊆ U) (hB₀ : 0 ≤ B)
    (hB : ∀ x ∈ puncturedStrip C, ∀ t : ℝ, |t| ≤ δ → ∀ j : TR.Jet d, ‖j.1‖ ≤ r →
      ‖coreChange C a b c₀ t x j‖ ≤ B * |t| * (‖j‖ + (core C Rc).indicator (fun _ => 1) x))
    {K : ℝ} (hK₁ : B ≤ K)
    (hK₂ : B * (‖ξ₀‖ + ‖indicatorConstLp p (isCompact_core C Rc).measurableSet
      (measure_core_lt_top C Rc).ne (((1 : Fin d → ℂ), 0, 0) : TR.Jet d)‖) ≤ K)
    {z : PuncturedSections d hC p × ℝ} (ht : |z.2| ≤ δ) (h₀ : ∀ x, ‖rep (ξ₀ + z.1) x‖ ≤ r) :
    ‖coreTerm a b c₀ ξ₀ z‖ ≤ K * |z.2| * (1 + ‖z.1‖) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show coreTerm a b c₀ ξ₀ z = 0 from
      Lp.ext (Eventually.of_forall fun x => Subsingleton.elim _ _), norm_zero]
    exact mul_nonneg (mul_nonneg (hB₀.trans hK₁) (abs_nonneg _))
      (add_nonneg zero_le_one (norm_nonneg _))
  set e := indicatorConstLp p (isCompact_core C Rc).measurableSet
    (measure_core_lt_top C Rc).ne (((1 : Fin d → ℂ), 0, 0) : TR.Jet d) with he
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := fun _ : Fin 2 => B * |z.2|)
    (g := ![((ξ₀ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)), e])
    (fun _ => by positivity) ?_).trans ?_
  · filter_upwards [coreTerm_ae_self hp hp' hab hr hδ₀ hδ ht h₀, ae_mem_puncturedStrip C,
      rep_ae_eq (ξ₀ + z.1),
      indicatorConstLp_coeFn (p := p) (hs := (isCompact_core C Rc).measurableSet)
        (hμs := (measure_core_lt_top C Rc).ne) (c := (((1 : Fin d → ℂ), 0, 0) : TR.Jet d))]
      with x hx hS hrx hex
    rw [hx, Fin.sum_univ_two]
    refine (hB x hS z.2 ht _ (hrx ▸ h₀ x)).trans (le_of_eq ?_)
    rw [mul_add]
    congr 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, he, hex]
    by_cases hxc : x ∈ core C Rc <;> simp [hxc]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have h : ‖ξ₀ + z.1‖ ≤ ‖ξ₀‖ + ‖z.1‖ := norm_add_le _ _
    rw [Submodule.coe_norm] at h
    have ht₀ := abs_nonneg z.2
    have hz₀ := norm_nonneg z.1
    have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hB₀ ht₀)
    have h₂ := mul_le_mul_of_nonneg_left hK₂ ht₀
    have h₃ := mul_le_mul_of_nonneg_right hK₁ (mul_nonneg ht₀ hz₀)
    linarith

/-- **The term of a parameter that acts over a core.** -/
theorem exists_core_term (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c₀ ∈ U) (hr₀ : 0 < r) (hr : r < ρ)
    (hξ₀ : ∀ x, 2 * ‖rep ξ₀ x‖ ≤ r)
    (hconst : ∀ x ∈ puncturedStrip C, x ∉ core C Rc → ∀ t ∈ U, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      a x (t, w) = a x (c₀, w) ∧ b x (t, w) = b x (c₀, w)) :
    (∀ᵐ x ∂puncturedMeasure C, Rc < |x.2| → parameterColumn a b c₀ ξ₀ x = 0) ∧
    ∃ K ≥ (0 : ℝ), ∃ δ > 0, δ ≤ r / 2 ∧ closedBall c₀ δ ⊆ U ∧ ∀ θ > 0, ∃ ρ₀ > 0,
      ∀ (C' : Finset ℝ) (h : IsSpaced C'), C' = C → ∀ ξ : PuncturedSections d h p,
      (∀ᵐ x ∂puncturedMeasure C', x ∈ core C Rc →
        (ξ : Lp (TR.Jet d) p (puncturedMeasure C')) x =
          (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C)) x) → (∀ x, 2 * ‖rep ξ x‖ ≤ r) →
      ∀ col : Lp (Fin d → ℂ) p (puncturedMeasure C'),
      (∀ᵐ x ∂puncturedMeasure C', col x = parameterColumn a b c₀ ξ₀ x) →
      ∃ F : PuncturedSections d h p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C'), F 0 = 0 ∧
        (∀ z ∈ closedBall (0 : PuncturedSections d h p × ℝ) ρ₀,
          ∀ z' ∈ closedBall (0 : PuncturedSections d h p × ℝ) ρ₀,
          ‖F z - F z' - (z.2 - z'.2) • col‖ ≤ θ * ‖z - z'‖) ∧
        ∀ z, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
          ‖F z‖ ≤ K * |z.2| * (1 + ‖z.1‖) ∧
          F z =ᵐ[puncturedMeasure C'] fun x => coreChange C a b c₀ z.2 x
            (((ξ + z.1 : PuncturedSections d h p) : Lp (TR.Jet d) p (puncturedMeasure C')) x) := by
  have hz : (c₀, ξ₀) ∈ puncturedDomain U ρ :=
    ⟨hc, r, hr, fun x => by linarith [hξ₀ x, norm_nonneg (rep ξ₀ x)]⟩
  refine ⟨parameterColumn_eq_zero hp hp' hab hz fun x hx hR => hconst x hx fun h =>
    absurd (abs_le.2 ⟨h.1.2.1, h.1.2.2⟩) (not_le.2 hR), ?_⟩
  obtain ⟨δ₁, hδ₁, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hab.isOpen.mem_nhds hc)
  set δ := min δ₁ (r / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hr₀)
  have hδU' : closedBall c₀ δ ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hδU
  obtain ⟨B, hB₀, hB⟩ := exists_coreChange_bound hab hr hδU' hconst
  set E := ‖ξ₀‖ + ‖indicatorConstLp p (isCompact_core C Rc).measurableSet
      (measure_core_lt_top C Rc).ne (((1 : Fin d → ℂ), 0, 0) : TR.Jet d)‖
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨B * E + B, by positivity, δ, hδ, min_le_right _ _, hδU', fun θ hθ => ?_⟩
  obtain ⟨ρ₁, hρ₁, hball'⟩ : ∃ ρ₁ > 0, ∀ z ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₁,
      ∀ z' ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₁,
      ‖coreTerm a b c₀ ξ₀ z - coreTerm a b c₀ ξ₀ z' -
        (z.2 - z'.2) • parameterColumn a b c₀ ξ₀‖ ≤ θ * ‖z - z'‖ := by
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1
      ((hasStrictFDerivAt_coreTerm hp hp' hab hz).isLittleO.def hθ)
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hs ht)
    refine ⟨ε, hε, fun z hz z' hz' => ?_⟩
    have := hst (mk_mem_prod (hεs hz).1 (hεs hz').2)
    simpa using this
  refine ⟨ρ₁, hρ₁, ?_⟩
  rintro C' h rfl ξ hξ hξr col hcol
  obtain rfl : col = parameterColumn a b c₀ ξ₀ := Lp.ext hcol
  refine ⟨coreTerm a b c₀ ξ₀, by simp [coreTerm], hball', fun z ht hzr => ?_⟩
  have hsum : ∀ η : PuncturedSections d h p, (∀ x, 2 * ‖rep η x‖ ≤ r) →
      ∀ x, ‖rep (η + z.1) x‖ ≤ r := fun η hη x => by
    rw [map_add, Pi.add_apply]
    linarith [norm_add_le (rep η x) (rep z.1 x), hη x, hzr x, min_le_right δ₁ (r / 2)]
  exact ⟨norm_coreTerm_le hp hp' hab hr hδ.le hδU' hB₀
      (fun x hx t ht j hj => (hB x hx t ht j hj).2) (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right hB₀) ht (hsum ξ₀ hξ₀),
    coreTerm_ae hp hp' hab hr hδ.le hδU' hB hξ ht (hsum ξ₀ hξ₀) (hsum ξ hξr)⟩

end FloerAnalysis.Punctured
