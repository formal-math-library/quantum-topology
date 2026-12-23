/-
The term of the height on a glued strip, near that of the rectangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWindow
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandPiece

/-!
# The band term of nearby coefficients

Let coefficients with one parameter be those of given ones on a wide band of heights and change
slowly with the parameter beyond it.  Then the term of the parameter in their equation with a band
term, at a section that is the given one on the band, is near the term of the given coefficients:
up to a small multiple of the increment its derivative is the given column cut off to the band
(Ozsváth and Szabó, proof of Theorem 8.16).

## Main definitions

* `FloerAnalysis.Punctured.IsBandNear`: the hypotheses on the nearby coefficients.

## Main results

* `FloerAnalysis.Punctured.eventually_norm_cut_sub_le`: cut off columns tend to the column.
* `FloerAnalysis.Punctured.exists_band_term_near`: the term.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

/-! ### The cut-off -/

/-- The cut-off is continuous. -/
theorem continuous_bandCut (Rb : ℝ) : Continuous (bandCut Rb) :=
  (contDiff_profile _ _).continuous.mul ((contDiff_profile _ _).continuous.comp continuous_neg)

/-- The cut-off vanishes beyond the widened band. -/
theorem bandCut_of_ge {Rb s : ℝ} (h : Rb + 1 ≤ |s|) : bandCut Rb s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [bandCut, profile_of_ge (lt_add_one _) h, zero_mul]
  · rw [bandCut, profile_of_ge (lt_add_one _) h, mul_zero]

/-- The cut-off takes its values in the unit interval. -/
theorem bandCut_mem_Icc (Rb s : ℝ) : bandCut Rb s ∈ Icc (0 : ℝ) 1 :=
  have h₁ := profile_mem_Icc Rb (Rb + 1) s
  have h₂ := profile_mem_Icc Rb (Rb + 1) (-s)
  ⟨mul_nonneg h₁.1 h₂.1, mul_le_one₀ h₁.2 h₂.1 h₂.2⟩

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ}

/-- Cut off to wide bands a function tends to itself in `L^p`. -/
theorem eventually_norm_cut_sub_le (hp' : p ≠ ⊤) (f : Lp (Fin d → ℂ) p (puncturedMeasure C))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Rb in atTop, ∀ f' : Lp (Fin d → ℂ) p (puncturedMeasure C),
      (f' =ᵐ[puncturedMeasure C] fun x => bandCut Rb x.2 • f x) → ‖f' - f‖ ≤ η := by
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' f (A := fun Rb => {t : ℝ | Rb ≤ |t|})
    (fun _ => (isClosed_le continuous_const continuous_abs).measurableSet)
    fun t => (eventually_gt_atTop |t|).mono fun Rb h => not_le.2 h
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const hη]
    with Rb hRb f' hf'
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hRb
  filter_upwards [Lp.coeFn_sub f' f, hf', hue Rb] with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂]
  by_cases hx : |x.2| ≤ Rb
  · rw [bandCut_of_abs_le hx, one_smul, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [h₃ (not_le.1 hx).le, show bandCut Rb x.2 • f x - f x = (bandCut Rb x.2 - 1) • f x by
      module, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h := bandCut_mem_Icc Rb x.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]

/-! ### Nearby coefficients -/

variable {hC : IsSpaced C} {U : Set ℝ} {a₀ a : TR.LeadCoeff d ℝ} {b₀ b : TR.ZeroCoeff d ℝ}
  {c δ r Rb ε B : ℝ} {g : ℝ × ℝ → ℝ} {w : ℝ → ℝ}

/-- The coefficients `a`, `b` are `a₀`, `b₀` on the band `|t| ≤ Rb + 1`; beyond `|t| = Rb` their
change with the parameter is at most `ε` times it, against the value and `g` for the term of order
zero, and `B`-Lipschitz in the value times the parameter. -/
structure IsBandNear (C : Finset ℝ) (a₀ : TR.LeadCoeff d ℝ) (b₀ : TR.ZeroCoeff d ℝ)
    (a : TR.LeadCoeff d ℝ) (b : TR.ZeroCoeff d ℝ) (c δ r Rb ε B : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  /-- On the band they are the given ones. -/
  eq_band : ∀ x ∈ puncturedStrip C, |x.2| ≤ Rb + 1 → ∀ t : ℝ, |t| ≤ δ →
    ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      a x (c + t, v) = a₀ x (c + t, v) ∧ b x (c + t, v) = b₀ x (c + t, v)
  /-- Beyond it the leading coefficient changes slowly. -/
  lead_le : ∀ x ∈ puncturedStrip C, Rb < |x.2| → ∀ t t' : ℝ, |t| ≤ δ → |t'| ≤ δ →
    ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ‖a x (c + t, v) - a x (c + t', v)‖ ≤ ε * |t - t'|
  /-- So does the term of order zero. -/
  zero_le : ∀ x ∈ puncturedStrip C, Rb < |x.2| → ∀ t t' : ℝ, |t| ≤ δ → |t'| ≤ δ →
    ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖scaledZero C b x (c + t, v) - scaledZero C b x (c + t', v)‖ ≤ ε * |t - t'| * (‖v‖ + g x)
  /-- The change of the leading coefficient is Lipschitz in the value. -/
  lead_change : ∀ x ∈ puncturedStrip C, Rb < |x.2| → ∀ t : ℝ, |t| ≤ δ →
    ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(a x (c + t, v) - a x (c, v)) - (a x (c + t, v') - a x (c, v'))‖ ≤ B * |t| * ‖v - v'‖
  /-- So is that of the term of order zero. -/
  zero_change : ∀ x ∈ puncturedStrip C, Rb < |x.2| → ∀ t : ℝ, |t| ≤ δ →
    ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(scaledZero C b x (c + t, v) - scaledZero C b x (c, v)) -
        (scaledZero C b x (c + t, v') - scaledZero C b x (c, v'))‖ ≤ B * |t| * ‖v - v'‖

/-- Beyond the band the change is small with the parameter and with the increment. -/
theorem IsBandNear.norm_coreChange_sub_le (h : IsBandNear C a₀ b₀ a b c δ r Rb ε B g)
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) (hxR : Rb < |x.2|) (hε : 0 ≤ ε) {t t' : ℝ}
    (ht : |t| ≤ δ) (ht' : |t'| ≤ δ) {j j' : TR.Jet d} (hj : ‖j.1‖ ≤ r) (hj' : ‖j'.1‖ ≤ r) :
    ‖coreChange C a b c t x j - coreChange C a b c t' x j'‖ ≤
      ε * |t - t'| * (2 * ‖j‖ + g x) + B * |t'| * ‖j.1 - j'.1‖ * (‖j‖ + 1) +
        ε * |t'| * ‖j - j'‖ := by
  have hv : j.1 ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 hj
  have hv' : j'.1 ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 hj'
  have e : coreChange C a b c t x j - coreChange C a b c t' x j' =
      (a x (c + t, j.1) - a x (c + t', j.1)) j.2.2 +
      ((a x (c + t', j.1) - a x (c, j.1)) - (a x (c + t', j'.1) - a x (c, j'.1))) j.2.2 +
      (a x (c + t', j'.1) - a x (c, j'.1)) (j.2.2 - j'.2.2) +
      ((scaledZero C b x (c + t, j.1) - scaledZero C b x (c + t', j.1)) +
      ((scaledZero C b x (c + t', j.1) - scaledZero C b x (c, j.1)) -
        (scaledZero C b x (c + t', j'.1) - scaledZero C b x (c, j'.1)))) := by
    simp only [coreChange, TR.jetExpr, sub_apply, map_sub]
    abel
  have hdt : ∀ i : TR.Jet d, ‖i.2.2‖ ≤ ‖i‖ := fun i => (norm_snd_le i.2).trans (norm_snd_le i)
  have n₁ : ‖(a x (c + t, j.1) - a x (c + t', j.1)) j.2.2‖ ≤ ε * |t - t'| * ‖j‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h.lead_le x hx hxR t t' ht ht' _ hv)
      (hdt j) (norm_nonneg _) (by positivity))
  have n₂ := (ContinuousLinearMap.le_opNorm ((a x (c + t', j.1) - a x (c, j.1)) -
    (a x (c + t', j'.1) - a x (c, j'.1))) j.2.2).trans (mul_le_mul
      (h.lead_change x hx hxR t' ht' _ hv _ hv') (hdt j) (norm_nonneg _)
      ((norm_nonneg _).trans (h.lead_change x hx hxR t' ht' _ hv _ hv')))
  have h₃ : ‖a x (c + t', j'.1) - a x (c, j'.1)‖ ≤ ε * |t'| := by
    simpa using h.lead_le x hx hxR t' 0 ht' (by simpa using (abs_nonneg t).trans ht) _ hv'
  have n₃ : ‖(a x (c + t', j'.1) - a x (c, j'.1)) (j.2.2 - j'.2.2)‖ ≤ ε * |t'| * ‖j - j'‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h₃ (hdt (j - j')) (norm_nonneg _) (by positivity))
  have n₄ := h.zero_le x hx hxR t t' ht ht' _ hv
  have n₅ := h.zero_change x hx hxR t' ht' _ hv _ hv'
  have n₆ : ε * |t - t'| * (‖j.1‖ + g x) ≤ ε * |t - t'| * (‖j‖ + g x) :=
    mul_le_mul_of_nonneg_left (by linarith [norm_fst_le j]) (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le (norm_add_le _ _)).trans ?_)
  linarith

/-- The coefficients are the given ones on the band, so is the change. -/
theorem IsBandNear.bandChange_eq (h : IsBandNear C a₀ b₀ a b c δ r Rb ε B g) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) (hxR : |x.2| ≤ Rb + 1) {t : ℝ} (ht : |t| ≤ δ) {j : TR.Jet d}
    (hj : ‖j.1‖ ≤ r) : bandChange C a b w c t x j = bandChange C a₀ b₀ w c t x j := by
  obtain ⟨e₁, e₂⟩ := h.eq_band x hx hxR t ht _ (mem_closedBall_zero_iff.2 hj)
  obtain ⟨e₃, e₄⟩ := h.eq_band x hx hxR 0 (by simpa using (abs_nonneg t).trans ht) _
    (mem_closedBall_zero_iff.2 hj)
  rw [add_zero] at e₃ e₄
  simp only [bandChange, coreChange_eq, e₁, e₂, e₃, e₄]

/-- The difference of two terms, on the band and beyond it, at one point. -/
theorem IsBandNear.norm_bandTerm_sub_le (h : IsBandNear C a₀ b₀ a b c δ r Rb ε B g)
    (hw₀ : ∀ s, Rb < |s| → w s = 0) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hg : ∀ y, 0 ≤ g y) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {t t' : ℝ}
    (ht : |t| ≤ δ) (ht' : |t'| ≤ δ) {j j' j₀ j₀' : TR.Jet d} (hj : ‖j.1‖ ≤ r) (hj' : ‖j'.1‖ ≤ r)
    (he : |x.2| ≤ Rb + 1 → j₀ = j ∧ j₀' = j') (κ : Fin d → ℂ) :
    ‖(1 + c * w x.2)⁻¹ • bandChange C a b w c t x j -
        (1 + c * w x.2)⁻¹ • bandChange C a b w c t' x j' - (t - t') • (bandCut Rb x.2 • κ)‖ ≤
      ‖(1 + c * w x.2)⁻¹ • bandChange C a₀ b₀ w c t x j₀ -
          (1 + c * w x.2)⁻¹ • bandChange C a₀ b₀ w c t' x j₀' - (t - t') • κ‖ +
        2 * (ε * |t - t'| * (2 * ‖j‖ + g x) + B * |t'| * ‖j.1 - j'.1‖ * (‖j‖ + 1) +
          ε * |t'| * ‖j - j'‖) := by
  set μ := (1 + c * w x.2)⁻¹
  set χ := bandCut Rb x.2
  set D := μ • bandChange C a b w c t x j - μ • bandChange C a b w c t' x j'
  set D₀ := μ • bandChange C a₀ b₀ w c t x j₀ - μ • bandChange C a₀ b₀ w c t' x j₀'
  have hfar : 0 ≤ ε * |t - t'| * (2 * ‖j‖ + g x) + B * |t'| * ‖j.1 - j'.1‖ * (‖j‖ + 1) +
      ε * |t'| * ‖j - j'‖ := by
    have := hg x
    positivity
  have e : D - (t - t') • (χ • κ) = χ • (D - (t - t') • κ) + (1 - χ) • D := by module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bandCut_mem_Icc _ _).1]
    by_cases hband : |x.2| ≤ Rb + 1
    · obtain ⟨e₁, e₂⟩ := he hband
      refine (mul_le_of_le_one_left (norm_nonneg _) (bandCut_mem_Icc _ _).2).trans ?_
      rw [show D = D₀ by
        simp only [D, D₀, e₁, e₂, h.bandChange_eq hx hband ht hj, h.bandChange_eq hx hband ht' hj']]
    · rw [bandCut_of_ge (not_le.1 hband).le, zero_mul]
      exact norm_nonneg _
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (bandCut_mem_Icc _ _).2)]
    by_cases hband : |x.2| ≤ Rb
    · rw [bandCut_of_abs_le hband, sub_self, zero_mul]
      exact mul_nonneg zero_le_two hfar
    · refine (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (bandCut_mem_Icc _ _).1)).trans ?_
      have hw := hw₀ _ (not_le.1 hband)
      simp only [D, μ, bandChange, hw, mul_zero, add_zero, inv_one, one_smul, zero_smul]
      linarith [h.norm_coreChange_sub_le hx (not_le.1 hband) hε ht ht' hj hj']

/-- The difference of the equations at two parameters, divided, is the divided change. -/
theorem heightMap_sub_ae (hp : 2 < p) (hp' : p ≠ ⊤) {ρ R : ℝ} (hab : IsPuncturedCoeff C U ρ R a b)
    (hr : r < ρ) (hδ₀ : 0 ≤ δ) (hδ : closedBall c δ ⊆ U) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x) {t : ℝ} (ht : |t| ≤ δ)
    {ξ : PuncturedSections d hC p} (hξ : ∀ x, ‖rep ξ x‖ ≤ r) :
    M (heightMap a b w (c + t, ξ) - heightMap a b w (c, ξ)) =ᵐ[puncturedMeasure C] fun x =>
      (1 + c * w x.2)⁻¹ • bandChange C a b w c t x
        ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have e : heightMap a b w (c + t, ξ) - heightMap a b w (c, ξ) =
      coreTerm a b c 0 (ξ, t) + t • FloerAnalysis.bandTerm w ξ := by
    simp only [heightMap, coreTerm, zero_add, add_smul]
    abel
  filter_upwards [hM (coreTerm a b c 0 (ξ, t) + t • FloerAnalysis.bandTerm w ξ),
    Lp.coeFn_add (coreTerm a b c 0 (ξ, t)) (t • FloerAnalysis.bandTerm w ξ),
    coreTerm_ae_self hp hp' hab hr hδ₀ hδ (ξ₀ := 0) (z := (ξ, t)) ht
      (fun x => by rw [zero_add]; exact hξ x),
    Lp.coeFn_smul t (FloerAnalysis.bandTerm w ξ),
    coeFn_bandTerm (hC := hC) (p := p) (d := d) hw hBw ξ] with x h₁ h₂ h₃ h₄ h₅
  rw [e, h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅, zero_add, bandChange, smul_smul t]

/-- A pointwise bound by the norms of four functions bounds the norm. -/
private theorem norm_le_of_ae_bound {μ : Measure (ℝ × ℝ)} {F D : Lp (Fin d → ℂ) p μ}
    {u₁ u₂ u₃ : Lp (TR.Jet d) p μ} {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (h : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖D x‖ + c₁ * ‖u₁ x‖ + c₂ * ‖u₂ x‖ + c₃ * ‖u₃ x‖) :
    ‖F‖ ≤ ‖D‖ + c₁ * ‖u₁‖ + c₂ * ‖u₂‖ + c₃ * ‖u₃‖ := by
  set L := ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  have hL : ∀ v, ‖L v‖ = ‖v‖ := fun v => by simp [L, Prod.norm_def]
  refine (GLUB.Lp_norm_le_sum_of_ae_le (V := TR.Jet d) (c := ![1, c₁, c₂, c₃])
    (g := ![L.compLp D, u₁, u₂, u₃]) (fun i => by fin_cases i <;> simp [h₁, h₂, h₃]) ?_).trans ?_
  · filter_upwards [h, L.coeFn_compLp D] with x hx hD
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    rwa [hD, hL]
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    gcongr
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [L.coeFn_compLp D] with x hx
    rw [hx, hL]

/-- The difference of two terms, pointwise almost everywhere. -/
theorem IsBandNear.ae_norm_term_sub_le (h : IsBandNear C a₀ b₀ a b c δ r Rb ε B g)
    (hw₀ : ∀ s, Rb < |s| → w s = 0) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hg : ∀ y, 0 ≤ g y) {S : ℝ}
    {ξ ξ₀ η η' : PuncturedSections d hC p} (hS : ∀ x, ‖rep (η - η') x‖ ≤ S) {t t' : ℝ}
    (ht : |t| ≤ δ) (ht' : |t'| ≤ δ) (hη : ∀ x, ‖rep (ξ + η) x‖ ≤ r)
    (hη' : ∀ x, ‖rep (ξ + η') x‖ ≤ r)
    (hband : ∀ᵐ x ∂puncturedMeasure C, |x.2| ≤ Rb + 1 →
      (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C)) x)
    {F F' F₀ F₀' κ κ' : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hF : F =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • bandChange C a b w c t x
      (((ξ + η : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    (hF' : F' =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • bandChange C a b w c t' x
      (((ξ + η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    (hF₀ : F₀ =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • bandChange C a₀ b₀ w c t x
      (((ξ₀ + η : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    (hF₀' : F₀' =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • bandChange C a₀ b₀ w c t' x
      (((ξ₀ + η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    (hκ' : κ' =ᵐ[puncturedMeasure C] fun x => bandCut Rb x.2 • κ x) :
    ∀ᵐ x ∂puncturedMeasure C, ‖(F - F' - (t - t') • κ' : Lp (Fin d → ℂ) p (puncturedMeasure C)) x‖ ≤
      ‖(F₀ - F₀' - (t - t') • κ : Lp (Fin d → ℂ) p (puncturedMeasure C)) x‖ +
        (4 * ε * |t - t'| + 2 * B * |t'| * S) *
          ‖((ξ + η : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x‖ +
        2 * ε * |t - t'| * g x + (2 * B + 2 * ε) * |t'| *
          ‖((η - η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x‖ := by
  have hadd : ∀ u v : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
      ((u + v : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x =
        (u : Lp (TR.Jet d) p (puncturedMeasure C)) x +
          (v : Lp (TR.Jet d) p (puncturedMeasure C)) x := fun u v => Lp.coeFn_add _ _
  filter_upwards [Lp.coeFn_sub (F - F') ((t - t') • κ'), Lp.coeFn_sub F F', hF, hF',
    Lp.coeFn_smul (t - t') κ', hκ', Lp.coeFn_sub (F₀ - F₀') ((t - t') • κ), Lp.coeFn_sub F₀ F₀',
    hF₀, hF₀', Lp.coeFn_smul (t - t') κ, ae_mem_puncturedStrip C, rep_ae_eq (ξ + η),
    rep_ae_eq (ξ + η'), hadd ξ η, hadd ξ η', hadd ξ₀ η, hadd ξ₀ η', hband,
    Lp.coeFn_sub (η : Lp (TR.Jet d) p (puncturedMeasure C))
      (η' : Lp (TR.Jet d) p (puncturedMeasure C)),
    rep_ae_eq (η - η')]
    with x e₁ e₂ e₃ e₄ e₅ e₆ f₁ f₂ f₃ f₄ f₅ hx r₁ r₂ a₁ a₂ a₃ a₄ hb hd hrd
  rw [e₁, Pi.sub_apply, e₂, Pi.sub_apply, e₃, e₄, e₅, Pi.smul_apply, e₆, f₁, Pi.sub_apply, f₂,
    Pi.sub_apply, f₃, f₄, f₅, Pi.smul_apply]
  set J := ((ξ + η : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x
  set J' := ((ξ + η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x
  set δJ := ((η - η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x with hδJ
  refine (h.norm_bandTerm_sub_le hw₀ hε hB hg hx ht ht' (j := J) (j' := J')
    (j₀ := ((ξ₀ + η : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x)
    (j₀' := ((ξ₀ + η' : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x)
    (r₁ ▸ hη x) (r₂ ▸ hη' x) (fun hxb => by rw [a₁, a₂, a₃, a₄, hb hxb]; exact ⟨rfl, rfl⟩)
    (κ x)).trans ?_
  have hdiff : J - J' = δJ := by
    rw [a₁, a₂, hδJ, Submodule.coe_sub, hd, Pi.sub_apply]
    abel
  have hd₁ : ‖J.1 - J'.1‖ ≤ S := by
    rw [← Prod.fst_sub, hdiff, hrd]
    exact hS x
  have hd₂ : ‖J.1 - J'.1‖ ≤ ‖δJ‖ := by
    rw [← Prod.fst_sub, hdiff]
    exact norm_fst_le _
  rw [hdiff]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd₁ (norm_nonneg J))
    (mul_nonneg hB (abs_nonneg t'))
  have h₂ := mul_le_mul_of_nonneg_left hd₂ (mul_nonneg hB (abs_nonneg t'))
  linarith

/-- The constants of the Lipschitz bound. -/
private theorem sum_le_theta {θ ε ρ₀ B S E N u v a t' n D : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hE : 0 ≤ E) (hρ : 0 ≤ ρ₀) (hN : 0 ≤ N) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεθ : 2 * ε * (3 * E + 2) ≤ θ / 4)
    (hρL : ρ₀ * (4 * (2 * B * S * (E + 1) + 2 * B + 2)) ≤ θ) (hD : D ≤ θ / 2 * N)
    (hu : u ≤ N) (hv : v ≤ N) (hv₀ : 0 ≤ v) (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (ht₀ : 0 ≤ t') (ht : t' ≤ ρ₀) (hn : n = v) :
    D + (4 * ε * u + 2 * B * t' * (S * v)) * (E + a) + 2 * ε * u * E +
      (2 * B + 2 * ε) * t' * n ≤ θ * N := by
  subst hn
  have t₁ : (4 * ε * u + 2 * B * t' * (S * n)) * (E + a) ≤
      (4 * ε * N + 2 * B * ρ₀ * (S * N)) * (E + 1) := by gcongr
  have t₂ : 2 * ε * u * E ≤ 2 * ε * N * E := by gcongr
  have t₃ : (2 * B + 2 * ε) * t' * n ≤ (2 * B + 2 * 1) * ρ₀ * N := by gcongr
  have u₁ := mul_le_mul_of_nonneg_right hεθ hN
  have u₂ := mul_le_mul_of_nonneg_right hρL hN
  linarith

/-- The constants of the bound by the parameter. -/
private theorem sum_le_const {K₀ ε E D t a : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hε : ε ≤ 1) (hD : D ≤ K₀ * t * (1 + a)) :
    D + 4 * ε * t * (E + a) + 2 * ε * t * E ≤ (K₀ + 6 * E + 4) * t * (1 + a) := by
  have h₁ : 4 * ε * t * (E + a) ≤ 4 * 1 * t * (E + a) := by gcongr
  have h₂ : 2 * ε * t * E ≤ 2 * 1 * t * E := by gcongr
  have h₃ : 0 ≤ t * a * E := by positivity
  linarith

/-- **The band term of nearby coefficients.**  For a term `F₀` of the given coefficients at `ξ₀`
with column `col` there are, for every `θ`, an `ε` and a radius such that for all coefficients
`ε`-near on some band and all sections that are `ξ₀` on it the term has, up to `θ` times the
increment, the cut off column as derivative, and it is at most a fixed multiple of the parameter. -/
theorem exists_band_term_near (hp : 2 < p) (hp' : p ≠ ⊤) {ρ : ℝ} (hr : r < ρ) (hδ₀ : 0 < δ)
    (hw : Continuous w) {Bw : ℝ} (hBw : ∀ s, |w s| ≤ Bw)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    {ξ₀ : PuncturedSections d hC p} (hδr : δ ≤ r / 2)
    {col : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    {F₀ : PuncturedSections d hC p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C)} {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z : PuncturedSections d hC p × ℝ, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
      ‖F₀ z‖ ≤ K₀ * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • bandChange C a₀ b₀ w c z.2 x
        (((ξ₀ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C)) x))
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ K ≥ (0 : ℝ), ∀ θ > 0, ∃ ε > 0, ∃ ρ₀ > 0, ∀ (Rb R : ℝ) (U : Set ℝ) (a : TR.LeadCoeff d ℝ)
      (b : TR.ZeroCoeff d ℝ), IsPuncturedCoeff C U ρ R a b → closedBall c δ ⊆ U →
      (∀ s, Rb < |s| → w s = 0) → ∀ gJ : Lp (TR.Jet d) p (puncturedMeasure C), ‖gJ‖ ≤ E →
      ∀ g : ℝ × ℝ → ℝ, (∀ x, 0 ≤ g x) → (∀ᵐ x ∂puncturedMeasure C, g x ≤ ‖gJ x‖) →
      IsBandNear C a₀ b₀ a b c δ r Rb ε B g →
      ∀ ξ : PuncturedSections d hC p, (∀ x, 2 * ‖rep ξ x‖ ≤ r) → ‖ξ‖ ≤ E →
      (∀ᵐ x ∂puncturedMeasure C, |x.2| ≤ Rb + 1 →
        (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x =
          (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure C)) x) →
      ∀ col' : Lp (Fin d → ℂ) p (puncturedMeasure C),
        (col' =ᵐ[puncturedMeasure C] fun x => bandCut Rb x.2 • col x) →
      (∀ z ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₀,
        ∀ z' ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₀,
        ‖M (heightMap a b w (c + z.2, ξ + z.1) - heightMap a b w (c, ξ + z.1)) -
          M (heightMap a b w (c + z'.2, ξ + z'.1) - heightMap a b w (c, ξ + z'.1)) -
          (z.2 - z'.2) • col'‖ ≤ θ * ‖z - z'‖) ∧
      ∀ z : PuncturedSections d hC p × ℝ, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
        ‖M (heightMap a b w (c + z.2, ξ + z.1) - heightMap a b w (c, ξ + z.1))‖ ≤
          K * |z.2| * (1 + ‖z.1‖) := by
  obtain ⟨S, hS, hSle⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  refine ⟨K₀ + 6 * E + 4, by positivity, fun θ hθ => ?_⟩
  obtain ⟨ρ₁, hρ₁, hF₀θ⟩ : ∃ ρ₁ > 0,
      ∀ z ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₁,
      ∀ z' ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₁,
      ‖F₀ z - F₀ z' - (z.2 - z'.2) • col‖ ≤ θ / 2 * ‖z - z'‖ := by
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 (hF₀.isLittleO.def (half_pos hθ))
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hs ht)
    exact ⟨ε, hε, fun z hz z' hz' => by simpa using hst (mk_mem_prod (hεs hz).1 (hεs hz').2)⟩
  set ε := min 1 (θ / (8 * (3 * E + 2)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεθ : 2 * ε * (3 * E + 2) ≤ θ / 4 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) (θ / (8 * (3 * E + 2))))
    linarith
  set L := 2 * B * S * (E + 1) + 2 * B + 2
  set ρ₀ := min (min ρ₁ (δ / (S + 1))) (min (min 1 δ) (θ / (4 * L)))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ε, hε, ρ₀, hρ₀,
    fun Rb R U a b hab hδU hw₀ gJ hgJ g hg hgle hnear ξ hξ hξE hband col' hcol' => ?_⟩
  have hrep : ∀ (ξ' η : PuncturedSections d hC p), (∀ x, 2 * ‖rep ξ' x‖ ≤ r) →
      (∀ x, ‖rep η x‖ ≤ δ) → ∀ x, ‖rep (ξ' + η) x‖ ≤ r := fun ξ' η h h' x => by
    rw [map_add, Pi.add_apply]
    linarith [norm_add_le (rep ξ' x) (rep η x), h x, h' x]
  -- the two terms at one pair of increments
  have key : ∀ z z' : PuncturedSections d hC p × ℝ, |z.2| ≤ δ → |z'.2| ≤ δ →
      (∀ x, ‖rep z.1 x‖ ≤ δ) → (∀ x, ‖rep z'.1 x‖ ≤ δ) →
      ∀ κ κ' : Lp (Fin d → ℂ) p (puncturedMeasure C),
      (κ' =ᵐ[puncturedMeasure C] fun x => bandCut Rb x.2 • κ x) →
      ‖M (heightMap a b w (c + z.2, ξ + z.1) - heightMap a b w (c, ξ + z.1)) -
          M (heightMap a b w (c + z'.2, ξ + z'.1) - heightMap a b w (c, ξ + z'.1)) -
          (z.2 - z'.2) • κ'‖ ≤
        ‖F₀ z - F₀ z' - (z.2 - z'.2) • κ‖ +
          (4 * ε * |z.2 - z'.2| + 2 * B * |z'.2| * (S * ‖z.1 - z'.1‖)) * (E + ‖z.1‖) +
          2 * ε * |z.2 - z'.2| * E + (2 * B + 2 * ε) * |z'.2| * ‖z.1 - z'.1‖ := by
    intro z z' ht ht' hz hz' κ κ' hκ'
    have hc₁ : 0 ≤ 4 * ε * |z.2 - z'.2| + 2 * B * |z'.2| * (S * ‖z.1 - z'.1‖) := by positivity
    have hae := hnear.ae_norm_term_sub_le hw₀ hε.le hB hg (hSle _) ht ht'
      (hrep _ _ hξ hz) (hrep _ _ hξ hz') hband
      (heightMap_sub_ae hp hp' hab hr hδ₀.le hδU hw hBw hM ht (hrep _ _ hξ hz))
      (heightMap_sub_ae hp hp' hab hr hδ₀.le hδU hw hBw hM ht' (hrep _ _ hξ hz'))
      (hF₀v z ht hz).2 (hF₀v z' ht' hz').2 hκ'
    refine (norm_le_of_ae_bound hc₁ (D := F₀ z - F₀ z' - (z.2 - z'.2) • κ)
      (u₁ := (((ξ + z.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C))))
      (u₂ := gJ) (c₂ := 2 * ε * |z.2 - z'.2|)
      (u₃ := (((z.1 - z'.1 : PuncturedSections d hC p) : Lp (TR.Jet d) p (puncturedMeasure C))))
      (c₃ := (2 * B + 2 * ε) * |z'.2|) (by positivity) (by positivity) (by
        filter_upwards [hae, hgle] with x hx hgx
        exact hx.trans (by
          have := mul_le_mul_of_nonneg_left hgx (show 0 ≤ 2 * ε * |z.2 - z'.2| by positivity)
          linarith))).trans ?_
    refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) (le_of_eq ?_)
    · exact mul_le_mul_of_nonneg_left ((norm_add_le ξ z.1).trans (by linarith)) hc₁
    · exact mul_le_mul_of_nonneg_left hgJ (by positivity)
    · rw [Submodule.coe_norm]
  refine ⟨fun z hz z' hz' => ?_, fun z ht hz => ?_⟩
  · rw [mem_closedBall_zero_iff] at hz hz'
    have hrepz : ∀ z : PuncturedSections d hC p × ℝ, ‖z‖ ≤ ρ₀ → ∀ x, ‖rep z.1 x‖ ≤ δ :=
      fun z hz x => by
        refine (hSle _ x).trans ((mul_le_mul_of_nonneg_left ((norm_fst_le z).trans (hz.trans
          ((min_le_left _ _).trans (min_le_right _ _)))) hS).trans ?_)
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith [hδ₀.le]
    have htz : ∀ z : PuncturedSections d hC p × ℝ, ‖z‖ ≤ ρ₀ → |z.2| ≤ ρ₀ ∧ |z.2| ≤ δ :=
      fun z hz => ⟨(norm_snd_le z).trans hz, (norm_snd_le z).trans (hz.trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))⟩
    refine (key z z' (htz z hz).2 (htz z' hz').2 (hrepz z hz) (hrepz z' hz') col col' hcol').trans ?_
    have hD := hF₀θ z (mem_closedBall_zero_iff.2 (hz.trans ((min_le_left _ _).trans
      (min_le_left _ _)))) z' (mem_closedBall_zero_iff.2 (hz'.trans ((min_le_left _ _).trans
      (min_le_left _ _))))
    have hρ1 : ρ₀ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hρL : ρ₀ * (4 * L) ≤ θ :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
    exact sum_le_theta hB hS hE hρ₀.le (norm_nonneg _) hε.le (min_le_left _ _) hεθ hρL hD
      (norm_snd_le (z - z')) (norm_fst_le (z - z')) (norm_nonneg _) (norm_nonneg _)
      ((norm_fst_le z).trans (hz.trans hρ1)) (abs_nonneg _) (htz z' hz').1 rfl
  · have h := key z (z.1, 0) ht (by simpa using hδ₀.le) hz hz 0 0 (by
      filter_upwards [Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with x hx
      rw [hx]
      simp)
    have h0 : F₀ (z.1, 0) = 0 := norm_le_zero_iff.1
      ((hF₀v (z.1, 0) (by simpa using hδ₀.le) hz).1.trans_eq (by simp))
    simp only [add_zero, sub_self, map_zero, sub_zero, smul_zero, norm_zero, abs_zero, mul_zero,
      h0] at h
    exact h.trans (sum_le_const hE (abs_nonneg _) (norm_nonneg _) (min_le_left _ _)
      (hF₀v z ht hz).1)

end FloerAnalysis.Punctured
