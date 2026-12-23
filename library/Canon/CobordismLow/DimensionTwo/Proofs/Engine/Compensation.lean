import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Step
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Integral
import Canon.Lemmas.CobordismLow.Generic.JetTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compensation of the integrals along lines

A change of a family on lines is the derivative along them of a small function supported in the
same window when its integrals are compensated: a small multiple of the derivative of a step in
the margin of the window is taken off, with the integral over the whole window as the multiple.
The multiple is so small that valid points of the family at the start stay valid.

## Main definitions

* `CobordismLow.DimensionTwo.linePrimitive`: the integral from a fixed time along the lines.

## Main results

* `CobordismLow.DimensionTwo.exists_margin`: multiples keeping valid points valid.
* `CobordismLow.DimensionTwo.exists_compensation`: the compensated change as a derivative.
-/

open Set Filter Function Canon.Bordism MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The integral of a family along its lines from the time `a`. -/
def linePrimitive (a : ℝ) (F : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  ∫ u in a..q.1.1, F (linePoint u (lineParam q))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A change of variable in the integrals along lines. -/
theorem integral_unit_linePoint (a : ℝ) (F : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) :
    ∫ u in (0 : ℝ)..1, (q.1.1 - a) * F (linePoint (a + (q.1.1 - a) * u) (lineParam q)) =
      linePrimitive a F q := by
  rw [linePrimitive, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun t ↦ F (linePoint t (lineParam q)))]
  simp

omit [NormedSpace ℝ P] in
/-- The integrals along lines of a family smooth along fibres are smooth along fibres, with the
integrals of the derivative in the second variable as derivatives in it. -/
theorem isSmoothAlongFibres_linePrimitive {F : (ℝ × ℝ) × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (a : ℝ) :
    IsSmoothAlongFibres (linePrimitive a F) univ ∧
      ∀ q : (ℝ × ℝ) × P, fibreDeriv (linePrimitive a F) q (0, 1) =
        ∫ u in a..q.1.1, fibreDeriv F (linePoint u (lineParam q)) (0, 1) := by
  let G : (ℝ × ℝ) × (P × ℝ) → ℝ := fun q ↦
    (q.1.1 - a) * F ((a + (q.1.1 - a) * q.2.2, q.1.2), q.2.1)
  have hmove : IsSmoothAlongFibres
      (fun q : (ℝ × ℝ) × (P × ℝ) ↦ (a + (q.1.1 - a) * q.2.2, q.1.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun w : (ℝ × ℝ) × ℝ ↦ (a + (w.1.1 - a) * w.2, w.1.2)) (by fun_prop) continuous_snd univ
  have hG : IsSmoothAlongFibres G univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun q : (ℝ × ℝ) × (P × ℝ) ↦
        (q.1.1 - a, F ((a + (q.1.1 - a) * q.2.2, q.1.2), q.2.1)))
      (g := fun w : ℝ × ℝ ↦ w.1 * w.2) (contDiff_fst.mul contDiff_snd)
      ((IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ e.1 - a) (by fun_prop)).prodMk
        (IsSmoothAlongFibres.comp (h := fun w : (ℝ × ℝ) × (P × ℝ) ↦ F (w.1, w.2.1))
          (hF.pullback continuous_fst) hmove isOpen_univ (by simp) fun _ _ ↦ by simp)) isOpen_univ
  have he : linePrimitive a F = fun q ↦ ∫ u in (0 : ℝ)..1, G (q.1, q.2, u) :=
    funext fun q ↦ (integral_unit_linePoint a F q).symm
  refine ⟨he ▸ isSmoothAlongFibres_unitIntegral hG, fun q ↦ ?_⟩
  have hd := hasFDerivAt_unitIntegral isOpen_univ
    (fun r hr ↦ (hG.hasFDerivAt hr).differentiableAt) hG.continuousOn
    (hG.fibreDeriv isOpen_univ).continuousOn q.1 q.2 fun _ _ ↦ mem_univ _
  have hc : Continuous fun u ↦ fibreDeriv G (q.1, q.2, u) :=
    (continuousOn_univ.1 (hG.fibreDeriv isOpen_univ).continuousOn).comp (by fun_prop)
  rw [fibreDeriv, he, hd.fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans
    (integral_unit_linePoint a (fun r ↦ fibreDeriv F r (0, 1)) q)
  exact (hasDerivAt_snd hG q.1.1 q.1.2 (q.2, u)).unique
    ((hasDerivAt_snd hF (a + (q.1.1 - a) * u) q.1.2 q.2).const_mul (q.1.1 - a))

omit [NormedSpace ℝ P] in
/-- The derivative along the lines of the integral along them is the family. -/
theorem hasDerivAt_linePrimitive {F : (ℝ × ℝ) × P → ℝ} (hF : Continuous F) (a : ℝ) (s : ℝ)
    (z : ℝ × P) :
    HasDerivAt (fun u ↦ linePrimitive a F (linePoint u z)) (F (linePoint s z)) s :=
  ((hF.comp (continuous_linePoint.comp (Continuous.prodMk_left z))).integral_hasStrictDerivAt
    a s).hasDerivAt

omit [NormedSpace ℝ P] in
/-- Small multiples of a function of the time keep the valid points of a compact set valid. -/
theorem exists_margin {f g : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ)
    (hg : Continuous g) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Set ((ℝ × ℝ) × P)}
    (hV : IsCompact V) (hVv : ∀ q ∈ V, IsValidPoint f g q) :
    ∃ η > 0, ∀ a : ℝ, |a| ≤ η → ∀ q ∈ V, IsValidPoint (fun q ↦ f q - a * φ q.1.1) g q := by
  let Φ : ℝ × (ℝ × ℝ × P) → ℝ := fun w ↦ f ((w.1, w.2.2.1), w.2.2.2) - w.2.1 * φ w.1
  let Γ : ℝ × (ℝ × ℝ × P) → ℝ := fun w ↦ g ((w.1, w.2.2.1), w.2.2.2)
  have hΦ : IsSmoothAlongFibres Φ univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun w : ℝ × (ℝ × ℝ × P) ↦ (f ((w.1, w.2.2.1), w.2.2.2), w.2.1 * φ w.1))
      (g := fun v : ℝ × ℝ ↦ v.1 - v.2) (contDiff_fst.sub contDiff_snd)
      ((hf.lines.pullback (g := fun w : ℝ × ℝ × P ↦ w.2)
        continuous_snd).prodMk
        (IsSmoothAlongFibres.of_contDiff_param (g := fun v : ℝ × ℝ ↦ v.2 * φ v.1)
          (contDiff_snd.mul (hφ.comp contDiff_fst)) (φ := fun w : ℝ × ℝ × P ↦ w.1)
          continuous_fst univ)) isOpen_univ
  have hopen := isOpen_setOf_isValidAt (hΦ.contDiffAlongFibres 2)
    (show Continuous Γ from hg.comp (by fun_prop))
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q ∈ V, IsValidPoint (fun q ↦ f q - a * φ q.1.1) g q := by
    refine hV.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hc : Continuous fun w : ℝ × ((ℝ × ℝ) × P) ↦ (w.2.1.1, w.1, w.2.1.2, w.2.2) := by
      fun_prop
    refine (hc.continuousAt (x := (0, q))).eventually_mem (hopen.mem_nhds ?_)
    simpa [Φ, Γ, IsValidPoint] using hVv q hq
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨η / 2, half_pos hη, fun a ha ↦ hball (by rw [Real.dist_eq, sub_zero]; linarith)⟩

omit [NormedSpace ℝ P] in
/-- A change supported on some lines in the times of a set `T`, less the step times its integral
over a window containing `T` and the step, has integral zero from the start of the window outside
those lines and times. -/
theorem linePrimitive_sub_eq_zero {d : (ℝ × ℝ) × P → ℝ} (hdc : Continuous d) {T : Set ℝ}
    {lineZ : Set (ℝ × P)}
    (hdT : ∀ s (z : ℝ × P), s < sInf T ∨ sSup T < s ∨ z ∉ lineZ → d (linePoint s z) = 0)
    {Φ : ℝ → ℝ} {a b c₁ c₂ : ℝ} (hc₁ : sInf T ≤ c₁) (hc₂ : c₂ ≤ sSup T) (ha : a < sInf T)
    (hb : sSup T < b) (hΦ₀ : ∀ s ≤ c₁, Φ s = 0) (hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1)
    {q : (ℝ × ℝ) × P} (hq : q.1.1 ∈ Icc (sInf T) (sSup T) → lineParam q ∉ lineZ) :
    linePrimitive a d q - linePrimitive a d (linePoint b (lineParam q)) * Φ q.1.1 = 0 := by
  by_cases hz : lineParam q ∈ lineZ
  swap
  · have h0 : ∀ v, linePrimitive a d (linePoint v (lineParam q)) = 0 := fun v ↦ by
      refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans intervalIntegral.integral_zero
      exact hdT u _ (.inr (.inr hz))
    show linePrimitive a d (linePoint q.1.1 (lineParam q)) - _ * _ = 0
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
    show (∫ u in a..q.1.1, d (linePoint u (lineParam q))) -
      (∫ u in a..b, d (linePoint u (lineParam q))) = 0
    have hcl : Continuous fun u ↦ d (linePoint u (lineParam q)) :=
      hdc.comp (continuous_linePoint.comp (Continuous.prodMk_left _))
    rw [intervalIntegral.integral_interval_sub_left (hcl.intervalIntegrable _ _)
      (hcl.intervalIntegrable _ _)]
    exact hint₀ _ _ (.inr ⟨hb, hs⟩)

omit [NormedSpace ℝ P] in
/-- The integral along the lines less a step times the integral over a window: it is smooth along
fibres, with these derivatives along the lines and in the second variable. -/
theorem linePrimitive_sub_step_facts {d : (ℝ × ℝ) × P → ℝ} (hd : IsSmoothAlongFibres d univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (a b : ℝ) :
    let h : (ℝ × ℝ) × P → ℝ := fun q ↦
      linePrimitive a d q - linePrimitive a d (linePoint b (lineParam q)) * Φ q.1.1
    IsSmoothAlongFibres h univ ∧
      (∀ q, fibreDeriv h q (1, 0) =
        d q - linePrimitive a d (linePoint b (lineParam q)) * deriv Φ q.1.1) ∧
      ∀ q, fibreDeriv h q (0, 1) =
        (∫ u in a..q.1.1, fibreDeriv d (linePoint u (lineParam q)) (0, 1)) -
        (∫ u in a..b, fibreDeriv d (linePoint u (lineParam q)) (0, 1)) * Φ q.1.1 := by
  intro h
  have hdc : Continuous d := continuousOn_univ.1 hd.continuousOn
  obtain ⟨hH, hHx⟩ := isSmoothAlongFibres_linePrimitive hd a
  let I : (ℝ × ℝ) × P → ℝ := fun q ↦ linePrimitive a d (linePoint b (lineParam q))
  have hI : IsSmoothAlongFibres I univ :=
    IsSmoothAlongFibres.comp (f := fun q : (ℝ × ℝ) × P ↦ (b, q.1.2)) hH
      (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ (b, e.2)) (by fun_prop))
      isOpen_univ isOpen_univ fun _ _ ↦ mem_univ _
  have hh : IsSmoothAlongFibres h univ :=
    IsSmoothAlongFibres.comp_contDiff
      (f := fun q : (ℝ × ℝ) × P ↦ (linePrimitive a d q, I q, Φ q.1.1))
      (g := fun v : ℝ × ℝ × ℝ ↦ v.1 - v.2.1 * v.2.2) (by fun_prop)
      (hH.prodMk (hI.prodMk
        (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ Φ e.1) (hΦ.comp contDiff_fst))))
      isOpen_univ
  refine ⟨hh, fun q ↦ ?_, fun q ↦ ?_⟩
  · have h₁ : HasDerivAt (fun u ↦ h (linePoint u (lineParam q))) (fibreDeriv h q (1, 0)) q.1.1 :=
      ((hh.hasFDerivAt (q := q) trivial).comp_hasDerivAt q.1.1
        ((hasDerivAt_id q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)) :)
    refine h₁.unique (((hasDerivAt_linePrimitive hdc a q.1.1 (lineParam q)).sub
      ((hΦ.differentiable (by simp) q.1.1).hasDerivAt.const_mul (I q))).congr_of_eventuallyEq ?_)
    exact .of_forall fun u ↦ rfl
  · have hIx : fibreDeriv I q (0, 1) =
        fibreDeriv (linePrimitive a d) (linePoint b (lineParam q)) (0, 1) :=
      (hasDerivAt_snd hI q.1.1 q.1.2 q.2).unique (hasDerivAt_snd hH b q.1.2 q.2)
    rw [(hasDerivAt_snd hh q.1.1 q.1.2 q.2).unique ((hasDerivAt_snd hH q.1.1 q.1.2 q.2).sub
      ((hasDerivAt_snd hI q.1.1 q.1.2 q.2).mul_const (Φ q.1.1))), hIx, hHx, hHx]
    rfl

omit [NormedSpace ℝ P] in
/-- **Compensation.** A small change `d` of a family, supported in a compact part of a window,
with small integrals, becomes the derivative along lines of a small function supported in a
compact part of the window when the integral over the window times the derivative of a step `Φ` in
the margin is taken off. -/
theorem exists_compensation {d : (ℝ × ℝ) × P → ℝ} (hd : IsSmoothAlongFibres d univ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {R c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (-R) R)
    (hc₂ : c₂ ∈ Ioo (-R) R) (hΦ₀ : ∀ s ≤ c₁, Φ s = 0) (hΦ₁ : ∀ s, c₂ ≤ s → Φ s = 1) {C : ℝ}
    (hΦb : ∀ s, |Φ s| ≤ 1) (hΦC : ∀ s, |deriv Φ s| ≤ C) {O : Set (ℝ × P)}
    {Z : Set ((ℝ × ℝ) × P)} (hZ : IsCompact Z)
    (hZO : ∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ O) (hdZ : ∀ q ∉ Z, d q = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hbd : ∀ q, |d q| ≤ ε)
    (hint : ∀ z : ℝ × P, ∀ v ∈ Icc (-R) R, |∫ s in (-R)..v, d (linePoint s z)| ≤ ε ∧
      |∫ s in (-R)..v, fibreDeriv d (linePoint s z) (0, 1)| ≤ ε) :
    ∃ (h : (ℝ × ℝ) × P → ℝ) (Z' : Set ((ℝ × ℝ) × P)), IsSmoothAlongFibres h univ ∧
      IsCompact Z' ∧ Z ⊆ Z' ∧ (∀ q ∈ Z', q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ O) ∧
      (∀ q ∉ Z', h q = 0) ∧ (∀ q, |h q| ≤ 2 * ε ∧ ‖fibreDeriv h q‖ ≤ (C + 3) * ε) ∧
      ∀ q, fibreDeriv h q (1, 0) =
        d q - linePrimitive (-R) d (linePoint R (lineParam q)) * deriv Φ q.1.1 := by
  have hR : -R ≤ R := (hc₁.1.trans hc₁.2).le
  have hdc : Continuous d := continuousOn_univ.1 hd.continuousOn
  obtain ⟨hh, hds, hdx⟩ := linePrimitive_sub_step_facts hd hΦ (-R) R
  let I : (ℝ × ℝ) × P → ℝ := fun q ↦ linePrimitive (-R) d (linePoint R (lineParam q))
  let h : (ℝ × ℝ) × P → ℝ := fun q ↦ linePrimitive (-R) d q - I q * Φ q.1.1
  -- the support
  let T : Set ℝ := (fun q : (ℝ × ℝ) × P ↦ q.1.1) '' Z ∪ {c₁, c₂}
  have hT : IsCompact T := (hZ.image (by fun_prop)).union (toFinite _).isCompact
  have hTne : T.Nonempty := ⟨c₁, .inr (.inl rfl)⟩
  have hTR : T ⊆ Ioo (-R) R := union_subset (image_subset_iff.2 fun q hq ↦ (hZO q hq).1)
    (insert_subset hc₁ (singleton_subset_iff.2 hc₂))
  obtain ⟨hAT, hAle⟩ := hT.isLeast_sInf hTne
  obtain ⟨hBT, hBle⟩ := hT.isGreatest_sSup hTne
  let Z' : Set ((ℝ × ℝ) × P) :=
    (fun w : ℝ × (ℝ × P) ↦ linePoint w.1 w.2) '' (Icc (sInf T) (sSup T) ×ˢ (lineParam '' Z))
  have hdT : ∀ s (z : ℝ × P), s < sInf T ∨ sSup T < s ∨ z ∉ lineParam '' Z →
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
  · constructor
    · have h₂ := abs_mul (I q) (Φ q.1.1) ▸
        mul_le_mul (hint _ R ⟨hR, le_rfl⟩).1 (hΦb _) (abs_nonneg _) hε
      calc |h q| ≤ |linePrimitive (-R) d q| + |I q * Φ q.1.1| := abs_sub _ _
        _ ≤ 2 * ε := by linarith [(hint (lineParam q) _ hs).1,
            show |linePrimitive (-R) d q| = |∫ u in (-R)..q.1.1, d (linePoint u (lineParam q))|
              from rfl]
    · refine (norm_le_planeVector _).trans ?_
      simp only [planeVector, Real.norm_eq_abs]
      rw [hds, hdx]
      have h₁ : |I q * deriv Φ q.1.1| ≤ ε * C :=
        (abs_mul _ _).le.trans (mul_le_mul (hint _ R ⟨hR, le_rfl⟩).1 (hΦC _) (abs_nonneg _) hε)
      have h₂ := (hint (lineParam q) _ hs).2
      have h₃ : |(∫ u in (-R)..R, fibreDeriv d (linePoint u (lineParam q)) (0, 1)) * Φ q.1.1| ≤
          ε * 1 :=
        (abs_mul _ _).le.trans (mul_le_mul (hint _ R ⟨hR, le_rfl⟩).2 (hΦb _) (abs_nonneg _) hε)
      linarith [abs_sub (d q) (I q * deriv Φ q.1.1), hbd q,
        abs_sub (∫ u in (-R)..q.1.1, fibreDeriv d (linePoint u (lineParam q)) (0, 1))
          ((∫ u in (-R)..R, fibreDeriv d (linePoint u (lineParam q)) (0, 1)) * Φ q.1.1)]
  · have hev : h =ᶠ[𝓝 q] fun _ ↦ 0 := by
      refine eventually_of_mem ((isClosed_Icc.preimage (by fun_prop :
        Continuous fun r : (ℝ × ℝ) × P ↦ r.1.1)).isOpen_compl.mem_nhds hs) fun r hr ↦ hzero r ?_
      rintro ⟨⟨s, z⟩, ⟨hs', -⟩, rfl⟩
      exact hr ⟨(hTR hAT).1.le.trans hs'.1, hs'.2.trans (hTR hBT).2.le⟩
    have h0 : fibreDeriv h q = 0 := by
      have he : (fun e ↦ h (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) :=
        ((Continuous.prodMk_left q.2).tendsto' q.1 q rfl).eventually hev
      rw [fibreDeriv, Filter.EventuallyEq.fderiv_eq he]
      simp
    rw [show h q = 0 from hev.eq_of_nhds, h0, abs_zero, norm_zero]
    exact ⟨by linarith, by positivity⟩

end CobordismLow.DimensionTwo
