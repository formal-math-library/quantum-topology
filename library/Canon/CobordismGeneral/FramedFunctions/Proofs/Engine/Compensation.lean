import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Patch
import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Compensation

/-!
# Compensation along lines with several transverse variables

A small change supported in a window, with small integrals along the lines of itself and of its
transverse derivatives, is up to a multiple of the derivative of a step the derivative along lines
of a function which is small with its derivative in all the variables of the fibre.

## Main definitions

* `CobordismGeneral.Engine.linePrimitive`: the integrals along lines.

## Main results

* `CobordismGeneral.Engine.exists_compensation`: the function.
-/

open Set Filter Function Canon.Bordism MeasureTheory
open CobordismLow
open CobordismLow.DimensionTwo (IsValidAt isOpen_setOf_isValidAt hasFDerivAt_unitIntegral
  isSmoothAlongFibres_unitIntegral)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The integral of a family along its lines from the time `a`. -/
def linePrimitive (a : ℝ) (F : (ℝ × E) × P → ℝ) (q : (ℝ × E) × P) : ℝ :=
  ∫ u in a..q.1.1, F (linePoint u (lineParam q))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- With one transverse variable these are the integrals of `CobordismLow.DimensionTwo`. -/
theorem linePrimitive_eq_dimensionTwo (a : ℝ) (F : (ℝ × ℝ) × P → ℝ) :
    linePrimitive a F = CobordismLow.DimensionTwo.linePrimitive a F :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A change of variable in the integrals along lines. -/
theorem integral_unit_linePoint (a : ℝ) (F : (ℝ × E) × P → ℝ) (q : (ℝ × E) × P) :
    ∫ u in (0 : ℝ)..1, (q.1.1 - a) * F (linePoint (a + (q.1.1 - a) * u) (lineParam q)) =
      linePrimitive a F q := by
  rw [linePrimitive, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun t ↦ F (linePoint t (lineParam q)))]
  simp

omit [NormedSpace ℝ P] in
/-- The integrals along lines of a family smooth along fibres are smooth along fibres, with the
integrals of the transverse derivatives as transverse derivatives. -/
theorem isSmoothAlongFibres_linePrimitive {F : (ℝ × E) × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (a : ℝ) :
    IsSmoothAlongFibres (linePrimitive a F) univ ∧
      ∀ (q : (ℝ × E) × P) (v : E), fibreDeriv (linePrimitive a F) q (0, v) =
        ∫ u in a..q.1.1, fibreDeriv F (linePoint u (lineParam q)) (0, v) := by
  let G : (ℝ × E) × (P × ℝ) → ℝ := fun q ↦
    (q.1.1 - a) * F ((a + (q.1.1 - a) * q.2.2, q.1.2), q.2.1)
  have hmove : IsSmoothAlongFibres
      (fun q : (ℝ × E) × (P × ℝ) ↦ (a + (q.1.1 - a) * q.2.2, q.1.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun w : (ℝ × E) × ℝ ↦ (a + (w.1.1 - a) * w.2, w.1.2)) (by fun_prop) continuous_snd univ
  have hG : IsSmoothAlongFibres G univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun q : (ℝ × E) × (P × ℝ) ↦
        (q.1.1 - a, F ((a + (q.1.1 - a) * q.2.2, q.1.2), q.2.1)))
      (g := fun w : ℝ × ℝ ↦ w.1 * w.2) (contDiff_fst.mul contDiff_snd)
      ((IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × E ↦ e.1 - a) (by fun_prop)).prodMk
        (IsSmoothAlongFibres.comp (h := fun w : (ℝ × E) × (P × ℝ) ↦ F (w.1, w.2.1))
          (hF.pullback continuous_fst) hmove isOpen_univ (by simp) fun _ _ ↦ by simp)) isOpen_univ
  have he : linePrimitive a F = fun q ↦ ∫ u in (0 : ℝ)..1, G (q.1, q.2, u) :=
    funext fun q ↦ (integral_unit_linePoint a F q).symm
  refine ⟨he ▸ isSmoothAlongFibres_unitIntegral hG, fun q v ↦ ?_⟩
  have hd := hasFDerivAt_unitIntegral isOpen_univ
    (fun r hr ↦ (hG.hasFDerivAt hr).differentiableAt) hG.continuousOn
    (hG.fibreDeriv isOpen_univ).continuousOn q.1 q.2 fun _ _ ↦ mem_univ _
  have hc : Continuous fun u ↦ fibreDeriv G (q.1, q.2, u) :=
    (continuousOn_univ.1 (hG.fibreDeriv isOpen_univ).continuousOn).comp (by fun_prop)
  rw [fibreDeriv, he, hd.fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans
    (integral_unit_linePoint a (fun r ↦ fibreDeriv F r (0, v)) q)
  exact (hasDerivAt_transverse hG q.1.1 q.1.2 v (q.2, u)).unique
    ((hasDerivAt_transverse hF (a + (q.1.1 - a) * u) q.1.2 v q.2).const_mul (q.1.1 - a))

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- The derivative along the lines of the integral along them is the family. -/
theorem hasDerivAt_linePrimitive {F : (ℝ × E) × P → ℝ} (hF : Continuous F) (a : ℝ) (s : ℝ)
    (z : E × P) :
    HasDerivAt (fun u ↦ linePrimitive a F (linePoint u z)) (F (linePoint s z)) s :=
  ((hF.comp (continuous_linePoint.comp (Continuous.prodMk_left z))).integral_hasStrictDerivAt
    a s).hasDerivAt

omit [NormedSpace ℝ P] in
/-- Small multiples of a function of the time keep the valid points of a compact set valid. -/
theorem exists_margin {f g : (ℝ × E) × P → ℝ} (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Set ((ℝ × E) × P)}
    (hV : IsCompact V) (hVv : ∀ q ∈ V, IsValidPoint f g q) :
    ∃ η > 0, ∀ a : ℝ, |a| ≤ η → ∀ q ∈ V, IsValidPoint (fun q ↦ f q - a * φ q.1.1) g q := by
  let Φ : ℝ × (ℝ × E × P) → ℝ := fun w ↦ f ((w.1, w.2.2.1), w.2.2.2) - w.2.1 * φ w.1
  let Γ : ℝ × (ℝ × E × P) → ℝ := fun w ↦ g ((w.1, w.2.2.1), w.2.2.2)
  have hΦ : IsSmoothAlongFibres Φ univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun w : ℝ × (ℝ × E × P) ↦ (f ((w.1, w.2.2.1), w.2.2.2), w.2.1 * φ w.1))
      (g := fun v : ℝ × ℝ ↦ v.1 - v.2) (contDiff_fst.sub contDiff_snd)
      (((isSmoothAlongFibres_lines hf).pullback (g := fun w : ℝ × E × P ↦ w.2)
        continuous_snd).prodMk
        (IsSmoothAlongFibres.of_contDiff_param (g := fun v : ℝ × ℝ ↦ v.2 * φ v.1)
          (contDiff_snd.mul (hφ.comp contDiff_fst)) (φ := fun w : ℝ × E × P ↦ w.1)
          continuous_fst univ)) isOpen_univ
  have hopen := isOpen_setOf_isValidAt (hΦ.contDiffAlongFibres 2)
    (show Continuous Γ from hg.comp (by fun_prop))
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q ∈ V, IsValidPoint (fun q ↦ f q - a * φ q.1.1) g q := by
    refine hV.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hc : Continuous fun w : ℝ × ((ℝ × E) × P) ↦ (w.2.1.1, w.1, w.2.1.2, w.2.2) := by
      fun_prop
    refine (hc.continuousAt (x := (0, q))).eventually_mem (hopen.mem_nhds ?_)
    simpa [Φ, Γ, IsValidPoint, linePoint, lineParam] using hVv q hq
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨η / 2, half_pos hη, fun a ha ↦ hball (by rw [Real.dist_eq, sub_zero]; linarith)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ P] in
/-- A change supported on some lines in the times of a set `T`, less the step times its integral
over a window containing `T` and the step, has integral zero from the start of the window outside
those lines and times. -/
theorem linePrimitive_sub_eq_zero {d : (ℝ × E) × P → ℝ} (hdc : Continuous d) {T : Set ℝ}
    {lineZ : Set (E × P)}
    (hdT : ∀ s (z : E × P), s < sInf T ∨ sSup T < s ∨ z ∉ lineZ → d (linePoint s z) = 0)
    {Φ : ℝ → ℝ} {a b c₁ c₂ : ℝ} (hc₁ : sInf T ≤ c₁) (hc₂ : c₂ ≤ sSup T) (ha : a < sInf T)
    (hb : sSup T < b) (hΦ₀ : ∀ s ≤ c₁, Φ s = 0) (hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1)
    {q : (ℝ × E) × P} (hq : q.1.1 ∈ Icc (sInf T) (sSup T) → lineParam q ∉ lineZ) :
    linePrimitive a d q - linePrimitive a d (linePoint b (lineParam q)) * Φ q.1.1 = 0 := by
  by_cases hz : lineParam q ∈ lineZ
  swap
  · have h0 : ∀ v, linePrimitive a d (linePoint v (lineParam q)) = 0 := fun v ↦ by
      refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans intervalIntegral.integral_zero
      exact hdT u _ (.inr (.inr hz))
    change linePrimitive a d (linePoint q.1.1 (lineParam q)) - _ * _ = 0
    rw [h0, h0, zero_mul, sub_zero]
  have hs : q.1.1 < sInf T ∨ sSup T < q.1.1 := by
    by_contra! hs
    exact hq hs hz
  have hint₀ : ∀ v w, (v < sInf T ∧ w < sInf T) ∨ (sSup T < v ∧ sSup T < w) →
      ∫ u in v..w, d (linePoint u (lineParam q)) = 0 := fun v w hvw ↦ by
    refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc, mem_Icc] at hu
    rcases hvw with hvw | hvw
    · exact hdT u _ (.inl (hu.2.trans_lt (max_lt hvw.1 hvw.2)))
    · exact hdT u _ (.inr (.inl ((lt_min hvw.1 hvw.2).trans_le hu.1)))
  rcases hs with hs | hs
  · rw [hΦ₀ _ (hs.le.trans hc₁), mul_zero, sub_zero]
    exact hint₀ _ _ (.inl ⟨ha, hs⟩)
  · rw [hΦ₁ _ (hc₂.trans hs.le), mul_one]
    change (∫ u in a..q.1.1, d (linePoint u (lineParam q))) -
      (∫ u in a..b, d (linePoint u (lineParam q))) = 0
    have hcl : Continuous fun u ↦ d (linePoint u (lineParam q)) :=
      hdc.comp (continuous_linePoint.comp (Continuous.prodMk_left _))
    rw [intervalIntegral.integral_interval_sub_left (hcl.intervalIntegrable _ _)
      (hcl.intervalIntegrable _ _)]
    exact hint₀ _ _ (.inr ⟨hb, hs⟩)

omit [NormedSpace ℝ P] in
/-- The integral along the lines less a step times the integral over a window: it is smooth along
fibres, with these derivatives along the lines and across them. -/
theorem linePrimitive_sub_step_facts {d : (ℝ × E) × P → ℝ} (hd : IsSmoothAlongFibres d univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (a b : ℝ) :
    let h : (ℝ × E) × P → ℝ := fun q ↦
      linePrimitive a d q - linePrimitive a d (linePoint b (lineParam q)) * Φ q.1.1
    IsSmoothAlongFibres h univ ∧
      (∀ q, fibreDeriv h q (1, 0) =
        d q - linePrimitive a d (linePoint b (lineParam q)) * deriv Φ q.1.1) ∧
      ∀ q v, fibreDeriv h q (0, v) =
        (∫ u in a..q.1.1, fibreDeriv d (linePoint u (lineParam q)) (0, v)) -
        (∫ u in a..b, fibreDeriv d (linePoint u (lineParam q)) (0, v)) * Φ q.1.1 := by
  intro h
  have hdc : Continuous d := continuousOn_univ.1 hd.continuousOn
  obtain ⟨hH, hHx⟩ := isSmoothAlongFibres_linePrimitive hd a
  let I : (ℝ × E) × P → ℝ := fun q ↦ linePrimitive a d (linePoint b (lineParam q))
  have hI : IsSmoothAlongFibres I univ :=
    IsSmoothAlongFibres.comp (f := fun q : (ℝ × E) × P ↦ (b, q.1.2)) hH
      (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × E ↦ (b, e.2)) (by fun_prop))
      isOpen_univ isOpen_univ fun _ _ ↦ mem_univ _
  have hh : IsSmoothAlongFibres h univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun q : (ℝ × E) × P ↦ (linePrimitive a d q, I q, Φ q.1.1))
      (g := fun v : ℝ × ℝ × ℝ ↦ v.1 - v.2.1 * v.2.2) (by fun_prop)
      (hH.prodMk (hI.prodMk
        (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × E ↦ Φ e.1) (hΦ.comp contDiff_fst))))
      isOpen_univ
  refine ⟨hh, fun q ↦ ?_, fun q v ↦ ?_⟩
  · have h₁ : HasDerivAt (fun u ↦ h (linePoint u (lineParam q))) (fibreDeriv h q (1, 0)) q.1.1 :=
      ((hh.hasFDerivAt (q := q) trivial).comp_hasDerivAt q.1.1
        ((hasDerivAt_id q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)) :)
    refine h₁.unique (((hasDerivAt_linePrimitive hdc a q.1.1 (lineParam q)).sub
      ((hΦ.differentiable (by simp) q.1.1).hasDerivAt.const_mul (I q))).congr_of_eventuallyEq ?_)
    exact .of_forall fun u ↦ rfl
  · have hIx : fibreDeriv I q (0, v) =
        fibreDeriv (linePrimitive a d) (linePoint b (lineParam q)) (0, v) :=
      (hasDerivAt_transverse hI q.1.1 q.1.2 v q.2).unique
        (hasDerivAt_transverse hH b q.1.2 v q.2)
    rw [(hasDerivAt_transverse hh q.1.1 q.1.2 v q.2).unique
      ((hasDerivAt_transverse hH q.1.1 q.1.2 v q.2).sub
        ((hasDerivAt_transverse hI q.1.1 q.1.2 v q.2).mul_const (Φ q.1.1))), hIx, hHx, hHx]
    rfl

omit [NormedSpace ℝ P] in
/-- In the window the integral less the step times the whole integral is small with its derivative
when the family and its integrals are. -/
theorem abs_linePrimitive_sub_step_le {d : (ℝ × E) × P → ℝ} (hd : IsSmoothAlongFibres d univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a b C ε : ℝ} (hab : a ≤ b) (hΦb : ∀ s, |Φ s| ≤ 1)
    (hΦC : ∀ s, |deriv Φ s| ≤ C) (hε : 0 ≤ ε) (hbd : ∀ q, |d q| ≤ ε)
    (hint : ∀ z : E × P, ∀ v ∈ Icc a b, |∫ s in a..v, d (linePoint s z)| ≤ ε ∧
      ∀ u, |∫ s in a..v, fibreDeriv d (linePoint s z) (0, u)| ≤ ε * ‖u‖)
    {q : (ℝ × E) × P} (hs : q.1.1 ∈ Icc a b) :
    let h : (ℝ × E) × P → ℝ := fun q ↦
      linePrimitive a d q - linePrimitive a d (linePoint b (lineParam q)) * Φ q.1.1
    |h q| ≤ 2 * ε ∧ ‖fibreDeriv h q‖ ≤ (C + 3) * ε := by
  intro h
  obtain ⟨-, hds, hdx⟩ := linePrimitive_sub_step_facts hd hΦ a b
  let I : (ℝ × E) × P → ℝ := fun q ↦ linePrimitive a d (linePoint b (lineParam q))
  have hC : 0 ≤ C := (abs_nonneg _).trans (hΦC 0)
  constructor
  · have h₂ := abs_mul (I q) (Φ q.1.1) ▸
      mul_le_mul (hint _ b ⟨hab, le_rfl⟩).1 (hΦb _) (abs_nonneg _) hε
    calc |h q| ≤ |linePrimitive a d q| + |I q * Φ q.1.1| := abs_sub _ _
      _ ≤ 2 * ε := by linarith [(hint (lineParam q) _ hs).1,
          show |linePrimitive a d q| = |∫ u in a..q.1.1, d (linePoint u (lineParam q))|
            from rfl]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    rintro ⟨t, u⟩
    have h₁ : |fibreDeriv h q (1, 0)| ≤ (C + 1) * ε := by
      rw [hds]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hI : |linePrimitive a d (linePoint b (lineParam q))| ≤ ε :=
        (hint (lineParam q) b ⟨hab, le_rfl⟩).1
      have := mul_le_mul hI (hΦC q.1.1) (abs_nonneg _) hε
      linarith [hbd q]
    have h₂ : |fibreDeriv h q (0, u)| ≤ 2 * ε * ‖u‖ := by
      rw [hdx]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul ((hint (lineParam q) b ⟨hab, le_rfl⟩).2 u) (hΦb q.1.1) (abs_nonneg _)
        (by positivity)
      linarith [(hint (lineParam q) _ hs).2 u]
    rw [show ((t, u) : ℝ × E) = t • (1, 0) + (0, u) by simp, map_add, map_smul, smul_eq_mul,
      show t • ((1 : ℝ), (0 : E)) + (0, u) = (t, u) by simp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul (norm_fst_le (t, u)) h₁ (abs_nonneg _) (norm_nonneg _)
    have := h₂.trans (mul_le_mul_of_nonneg_left (norm_snd_le (t, u)) (by positivity))
    simp only [Real.norm_eq_abs] at *
    linarith

omit [NormedSpace ℝ P] in
/-- **Compensation.** A small change `d` of a family, supported in a compact part of a window,
with small integrals, becomes the derivative along lines of a small function supported in a
compact part of the window when the integral over the window times the derivative of a step `Φ` in
the margin is taken off. -/
theorem exists_compensation {d : (ℝ × E) × P → ℝ} (hd : IsSmoothAlongFibres d univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {R c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (-R) R)
    (hc₂ : c₂ ∈ Ioo (-R) R) (hΦ₀ : ∀ s ≤ c₁, Φ s = 0) (hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1) {C : ℝ}
    (hΦb : ∀ s, |Φ s| ≤ 1) (hΦC : ∀ s, |deriv Φ s| ≤ C) {O : Set (E × P)}
    {Z : Set ((ℝ × E) × P)} (hZ : IsCompact Z)
    (hZO : ∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ O) (hdZ : ∀ q ∉ Z, d q = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hbd : ∀ q, |d q| ≤ ε)
    (hint : ∀ z : E × P, ∀ v ∈ Icc (-R) R, |∫ s in (-R)..v, d (linePoint s z)| ≤ ε ∧
      ∀ u, |∫ s in (-R)..v, fibreDeriv d (linePoint s z) (0, u)| ≤ ε * ‖u‖) :
    ∃ (h : (ℝ × E) × P → ℝ) (Z' : Set ((ℝ × E) × P)), IsSmoothAlongFibres h univ ∧
      IsCompact Z' ∧ Z ⊆ Z' ∧ (∀ q ∈ Z', q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ O) ∧
      (∀ q ∉ Z', h q = 0) ∧ (∀ q, |h q| ≤ 2 * ε ∧ ‖fibreDeriv h q‖ ≤ (C + 3) * ε) ∧
      ∀ q, fibreDeriv h q (1, 0) =
        d q - linePrimitive (-R) d (linePoint R (lineParam q)) * deriv Φ q.1.1 := by
  have hR : -R ≤ R := (hc₁.1.trans hc₁.2).le
  have hdc : Continuous d := continuousOn_univ.1 hd.continuousOn
  obtain ⟨hh, hds, -⟩ := linePrimitive_sub_step_facts hd hΦ (-R) R
  let I : (ℝ × E) × P → ℝ := fun q ↦ linePrimitive (-R) d (linePoint R (lineParam q))
  let h : (ℝ × E) × P → ℝ := fun q ↦ linePrimitive (-R) d q - I q * Φ q.1.1
  -- the support
  let T : Set ℝ := (fun q : (ℝ × E) × P ↦ q.1.1) '' Z ∪ {c₁, c₂}
  have hT : IsCompact T := (hZ.image (by fun_prop)).union (toFinite _).isCompact
  have hTne : T.Nonempty := ⟨c₁, .inr (.inl rfl)⟩
  have hTR : T ⊆ Ioo (-R) R := union_subset (image_subset_iff.2 fun q hq ↦ (hZO q hq).1)
    (insert_subset hc₁ (singleton_subset_iff.2 hc₂))
  obtain ⟨hAT, hAle⟩ := hT.isLeast_sInf hTne
  obtain ⟨hBT, hBle⟩ := hT.isGreatest_sSup hTne
  let Z' : Set ((ℝ × E) × P) :=
    (fun w : ℝ × (E × P) ↦ linePoint w.1 w.2) '' (Icc (sInf T) (sSup T) ×ˢ (lineParam '' Z))
  have hdT : ∀ s (z : E × P), s < sInf T ∨ sSup T < s ∨ z ∉ lineParam '' Z →
      d (linePoint s z) = 0 := fun s z hs ↦ hdZ _ fun hq ↦ by
    have hsT : s ∈ T := .inl ⟨_, hq, rfl⟩
    rcases hs with hs | hs | hs
    · exact hs.not_ge (hAle hsT)
    · exact hs.not_ge (hBle hsT)
    · exact hs ⟨_, hq, rfl⟩
  have hzero : ∀ q ∉ Z', h q = 0 := fun q hq ↦ linePrimitive_sub_eq_zero hdc (T := T)
    (lineZ := lineParam '' Z) hdT (hAle (.inr (.inl rfl))) (hBle (.inr (.inr rfl)))
    (hTR hAT).1 (hTR hBT).2 hΦ₀ hΦ₁ fun hs hz ↦ hq ⟨(q.1.1, lineParam q), ⟨hs, hz⟩, rfl⟩
  refine ⟨h, Z', hh, (isCompact_Icc.prod (hZ.image continuous_lineParam)).image
    continuous_linePoint, fun q hq ↦ ⟨(q.1.1, lineParam q),
      ⟨⟨hAle (.inl ⟨q, hq, rfl⟩), hBle (.inl ⟨q, hq, rfl⟩)⟩, q, hq, rfl⟩, rfl⟩,
    ?_, hzero, fun q ↦ ?_, hds⟩
  · rintro _ ⟨⟨s, z⟩, ⟨hs, q, hq, rfl⟩, rfl⟩
    exact ⟨⟨(hTR hAT).1.trans_le hs.1, hs.2.trans_lt (hTR hBT).2⟩, (hZO q hq).2⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hΦC 0)
  by_cases hs : q.1.1 ∈ Icc (-R) R
  · exact abs_linePrimitive_sub_step_le hd hΦ hR hΦb hΦC hε hbd hint hs
  · have hev : h =ᶠ[𝓝 q] fun _ ↦ 0 := by
      refine eventually_of_mem ((isClosed_Icc.preimage (by fun_prop :
        Continuous fun r : (ℝ × E) × P ↦ r.1.1)).isOpen_compl.mem_nhds hs) fun r hr ↦ hzero r ?_
      rintro ⟨⟨s, z⟩, ⟨hs', -⟩, rfl⟩
      exact hr ⟨(hTR hAT).1.le.trans hs'.1, hs'.2.trans (hTR hBT).2.le⟩
    have h0 : fibreDeriv h q = 0 := by
      have he : (fun e ↦ h (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) :=
        ((Continuous.prodMk_left q.2).tendsto' q.1 q rfl).eventually hev
      rw [fibreDeriv, Filter.EventuallyEq.fderiv_eq he]
      simp
    rw [show h q = 0 from hev.eq_of_nhds, h0, abs_zero, norm_zero]
    exact ⟨by linarith, by positivity⟩

end CobordismGeneral.Engine
