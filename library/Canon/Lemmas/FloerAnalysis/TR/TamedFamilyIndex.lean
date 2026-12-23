/-
The index of a linearised operator whose tamed structure is joined to multiplication by `i`.
-/
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EndsHomotopy
import Canon.Lemmas.FloerAnalysis.CR.TamedBound
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm

/-!
# The index of a tamed linearised operator

Let `J(τ, s, t)` be a tamed family starting at `i` with limits `K±(τ, s)` at the ends, and let `A`
tend to `i diag φ₊`, `i diag φ₋` with angles outside `π ℤ`. If every `K±(τ, ·)`, turned by the
rotations of speeds `φ₊`, `φ₋`, is tamed by one form for which the real vectors and their rotations
at time one are isotropic, then `∂_s + J(1) ∂_t + A` is Fredholm of index `∑ ⌊φ₊ / π⌋ - ∑ ⌊φ₋ / π⌋`.

## Main definitions and results

* `FloerAnalysis.TR.endRotation φ s`: the rotation with speeds `φ`.
* `FloerAnalysis.TR.IsTurnedTame φ K τ`: the taming at an end.
* `FloerAnalysis.TR.exists_norm_le_linOperator_of_turned`: uniformly turned tame operators are
  bounded below, also when they vary along the strip.
* `FloerAnalysis.TR.isFredholm_index_linOperator_of_tamedFamily`: the theorem.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis.TR

open Gauge

variable {d : ℕ}

/-- The rotation `v ↦ (exp (i φ k s) v k)_k`. -/
def endRotation (φ : Fin d → ℝ) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    Complex.exp ((φ k : ℂ) * Complex.I * s) • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℝ] ℂ)

/-- The value of the rotation. -/
@[simp]
theorem endRotation_apply (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    endRotation φ s v = fun k => Complex.exp ((φ k : ℂ) * Complex.I * s) * v k :=
  rfl

/-- The rotation at time zero is the identity. -/
theorem endRotation_zero (φ : Fin d → ℝ) : endRotation φ 0 = 1 := by
  ext v k
  simp

/-- The rotations backwards invert the rotations. -/
theorem endRotation_neg_apply (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    endRotation φ (-s) (endRotation φ s v) = v := by
  funext k
  simp [← mul_assoc, ← Complex.exp_add]

/-- The rotations commute with `i`. -/
theorem endRotation_smul_I (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    endRotation φ s (Complex.I • v) = Complex.I • endRotation φ s v := by
  funext k
  simp [mul_left_comm]

/-- The rotations depend smoothly on the time. -/
theorem contDiff_endRotation (φ : Fin d → ℝ) {n : ℕ∞} : ContDiff ℝ n (endRotation φ) :=
  contDiff_clm_apply_iff.2 fun _ => contDiff_pi.2 fun _ =>
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul contDiff_const)

/-- The derivative of the rotations is the rotations after `i diag φ`. -/
theorem hasDerivAt_endRotation (φ : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (endRotation φ)
      ((endRotation φ s).comp (CR.diagTerm (fun k _ => φ k) (0, 0))) s := by
  have hd := ((contDiff_endRotation φ (n := 1)).differentiable one_ne_zero s).hasDerivAt
  refine hd.congr_deriv (ContinuousLinearMap.ext fun v => ?_)
  have h1 := (hd.clm_apply (hasDerivAt_const s v)).unique (hasDerivAt_pi.2 fun k =>
    ((((hasDerivAt_id s).ofReal_comp.const_mul ((φ k : ℂ) * Complex.I)).cexp).mul_const (v k)))
  simp only [map_zero, add_zero] at h1
  rw [h1]
  funext k
  simp
  ring

/-- At the end of the family `K` at the parameter `τ`: a skew form for which the real vectors and
their rotations at time one are isotropic tames the turned structures. -/
def IsTurnedTame (φ : Fin d → ℝ) (K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) : Prop :=
  ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v w, β v w = -β w v) ∧
    (∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
      β v w = 0 ∧ β (endRotation φ 1 v) (endRotation φ 1 w) = 0) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 →
      0 < β v (endRotation φ s (K (τ, s) (endRotation φ (-s) v)))

/-- A continuous family of positive quadratic forms on `[0, 1]` is uniformly positive. -/
theorem exists_pos_le_of_tame {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    {L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : Continuous L)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 → 0 < β v (L s v)) :
    ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ β v (L s v) := by
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin d → ℂ) 1,
      c ≤ β q.2 (L q.1 q.2) := by
    rcases (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Fin d → ℂ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hcont : Continuous fun q : ℝ × (Fin d → ℂ) => β q.2 (L q.1 q.2) :=
        (β.continuous.comp continuous_snd).clm_apply
          ((hL.comp continuous_fst).clm_apply continuous_snd)
      obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_isMinOn hne
        hcont.continuousOn
      exact ⟨_, h q.1 hq.1 q.2 (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩), fun q' hq' => hmin hq'⟩
  refine ⟨c, hc, fun s hs v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu := hc' (s, ‖v‖⁻¹ • v) ⟨hs, by simp [norm_smul, hn.ne']⟩
  rw [map_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at hu
  calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * β v (L s v)) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hu (by positivity)
    _ = β v (L s v) := by field_simp

/-- Rotated by angles outside `π ℤ`, the real vectors meet the real vectors in zero. -/
theorem realSubspace_inf_map_endRotation {φ : Fin d → ℝ} (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi) :
    CR.realSubspace d ⊓ (CR.realSubspace d).map (endRotation φ 1).toLinearMap = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨hv0, w, hw, rfl⟩ := hv
  have h0 : w = 0 := funext fun k => by
    have h1 : (Complex.exp ((φ k : ℂ) * Complex.I * (1 : ℝ)) * w k).im = 0 := hv0 k
    have h2 : (w k).im = 0 := hw k
    rw [Complex.ofReal_one, mul_one, Complex.mul_im, h2, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
      exact absurd hn.symm (hφ k n)
    · exact Complex.ext h h2
  simp only [h0, map_zero]

/-- The inverse of the gauge of a tamed family undoes it. -/
theorem familyGauge_inverse_apply {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : IsTamedFamily J) {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ)
    (w : Fin d → ℂ) :
    familyGauge J (τ, s, t) (Ring.inverse (familyGauge J (τ, s, t)) w) = w ∧
      Ring.inverse (familyGauge J (τ, s, t)) (familyGauge J (τ, s, t) w) = w := by
  have hu := hJ.isUnit_familyGauge hτ hs t
  exact ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w,
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) w⟩

/-- The derivative of a frame turned by the rotations. -/
theorem fderiv_turned_apply (φ : Fin d → ℝ) {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {x : ℝ × ℝ} (hP : DifferentiableAt ℝ P x) (v : ℝ × ℝ) (w : Fin d → ℂ) :
    fderiv ℝ (fun y : ℝ × ℝ => (endRotation φ y.1).comp (P y)) x v w =
      v.1 • endRotation φ x.1 (CR.diagTerm (fun k _ => φ k) (0, 0) (P x w)) +
        endRotation φ x.1 (fderiv ℝ P x v w) := by
  have h := ((hasDerivAt_endRotation φ x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).clm_comp hP.hasFDerivAt
  rw [show fderiv ℝ (fun y : ℝ × ℝ => (endRotation φ y.1).comp (P y)) x = _ from h.fderiv]
  simp [add_comm]

/-- A frame turned by rotations of norm at most `r` is bounded with its derivative. -/
theorem norm_turned_le (φ : Fin d → ℝ) {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {x : ℝ × ℝ} (hP : DifferentiableAt ℝ P x) {r a a' : ℝ} (hr : ‖endRotation φ x.1‖ ≤ r)
    (ha : ‖P x‖ ≤ a) (ha' : ‖fderiv ℝ P x‖ ≤ a') :
    ‖(endRotation φ x.1).comp (P x)‖ ≤ r * a ∧
      ‖fderiv ℝ (fun y : ℝ × ℝ => (endRotation φ y.1).comp (P y)) x‖ ≤
        r * (‖CR.diagTerm (fun k _ => φ k) (0, 0)‖ * a + a') := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have ha'0 : 0 ≤ a' := (ContinuousLinearMap.opNorm_nonneg _).trans ha'
  refine ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hr ha (norm_nonneg _) hr0),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  rw [fderiv_turned_apply φ hP, mul_add, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine (mul_le_mul (norm_fst_le v) (((endRotation φ x.1).le_of_opNorm_le hr _).trans
      (mul_le_mul_of_nonneg_left (((CR.diagTerm (fun k _ => φ k) (0, 0)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((P x).le_of_opNorm_le ha w) (norm_nonneg _))) hr0))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  · refine (((endRotation φ x.1).le_of_opNorm_le hr _).trans
      (mul_le_mul_of_nonneg_left (((fderiv ℝ P x v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ P x).le_of_opNorm_le ha' v) (norm_nonneg _)))
        hr0)).trans_eq (by ring)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If one form tames the structures of a slice of a tamed family, turned by the rotations of
speeds `φ`, uniformly on the strip, and the gauge and the gauged term of `i diag φ` are bounded,
the Cauchy-Riemann operator of the gauged term is bounded below. -/
theorem exists_norm_le_crOperator_of_turned (hp : 2 < p) (hp' : p ≠ ⊤) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi)
    {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a : ℝ}
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J q‖ ≤ a ∧
      ‖familyGauge J q‖ ≤ a ∧ ‖Ring.inverse (familyGauge J q)‖ ≤ a ∧
      ‖fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ a ∧
      ‖gaugeTerm J (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) q‖ ≤ a)
    (hTc : ContinuousOn (gaugeTerm J fun _ => CR.diagTerm (fun k _ => φ k) (0, 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hskew : ∀ v w, β v w = -β w v)
    (hiso : ∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
      β v w = 0 ∧ β (endRotation φ 1 v) (endRotation φ 1 w) = 0)
    {c : ℝ} (hc : 0 < c) (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      c * ‖v‖ ^ 2 ≤ β v (endRotation φ x.1 (J (τ, x.1, x.2) (endRotation φ (-x.1) v)))) :
    ∃ C, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
      ‖ξ‖ ≤ C * ‖CR.crOperator (fun x => gaugeTerm J (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0))
        (τ, x.1, x.2)) ξ‖ := by
  set π₁ : ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (τ, (projIcc 0 1 zero_le_one x.1 : ℝ), x.2) with hπ₁
  have hπc : Continuous π₁ := continuous_const.prodMk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have hπm : ∀ x, π₁ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun x =>
    ⟨hτ, (projIcc 0 1 zero_le_one x.1).2, trivial⟩
  have hπ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), π₁ x = (τ, x.1, x.2) := fun x hx => by
    simp only [π₁, projIcc_of_mem zero_le_one hx.1]
  have hmaps : MapsTo (fun x : ℝ × ℝ => (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => ⟨hτ, hx.1, trivial⟩
  have hGs := contDiffOn_familyGauge (n := ⊤) hJ hJs
  obtain ⟨P, hP, hPg⟩ := exists_extension_strip (hGs.comp
    (f := fun x : ℝ × ℝ => (τ, x.1, x.2)) (contDiff_const.prodMk contDiff_id).contDiffOn hmaps)
  have hd : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ P x =
      (fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)
        (τ, x.1, x.2)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := fun x hx =>
    (hPg x hx).2.trans (fderivWithin_slice hGs hτ hx)
  have hrc : Continuous (endRotation φ) := (contDiff_endRotation φ (n := 0)).continuous
  obtain ⟨r, hr⟩ : ∃ r, ∀ s ∈ Icc (0 : ℝ) 1, ‖endRotation φ s‖ ≤ r ∧ ‖endRotation φ (-s)‖ ≤ r := by
    obtain ⟨r₁, hr₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hrc.continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨r₂, hr₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hrc.comp continuous_neg).continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨max r₁ r₂, fun s hs => ⟨(hr₁ s hs).trans (le_max_left _ _),
      (hr₂ s hs).trans (le_max_right _ _)⟩⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0 (left_mem_Icc.2 zero_le_one)).1
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha _ (hπm 0)).1
  set L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => (endRotation φ (π₁ x).2.1).comp
    ((J (π₁ x)).comp (endRotation φ (-(π₁ x).2.1))) with hLdef
  have hs₁ : Continuous fun x => (π₁ x).2.1 := (continuous_fst.comp continuous_snd).comp hπc
  have hLc : Continuous L := (hrc.comp hs₁).clm_comp
    ((hJs.continuousOn.comp_continuous hπc hπm).clm_comp (hrc.comp hs₁.neg))
  obtain ⟨C, -, hC⟩ := CR.exists_norm_le_crOperator_of_tamed (d := d) (p := p)
    (E := Fin d → ℂ) (E₀ := CR.realSubspace d)
    (E₁ := (CR.realSubspace d).map (endRotation φ 1).toLinearMap) (J := L)
    (G := fun x => (endRotation φ x.1).comp (P x))
    (S := fun x => gaugeTerm J (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) (π₁ x))
    (M := r * (a * r)) (c := c)
    (a := max (r * a) (r * (‖CR.diagTerm (fun k _ => φ k) (0, 0)‖ * a + a))) (m := a * r) (b := a)
    hp hp' hskew (fun v hv w hw => (hiso v w hv hw).1)
    (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      exact (hiso v w hv hw).2)
    (realSubspace_inf_map_endRotation hφ) hLc
    (fun x hx => by
      simp only [L, hπ x hx]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hr _ hx.1).1 ?_ (norm_nonneg _) hr0)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (ha _ (hmaps hx)).1
        (hr _ hx.1).2 (norm_nonneg _) ha0))
    hc (fun x hx v => by simpa only [L, hπ x hx, ContinuousLinearMap.comp_apply] using htame x hx v)
    (((contDiff_endRotation φ).comp contDiff_fst).clm_comp (hP.of_le (by simp)))
    (fun x hx => by
      have h := norm_turned_le φ (hP.differentiable (by simp) x) (hr _ hx.1).1
        ((congrArg norm (hPg x hx).1).trans_le (ha _ (hmaps hx)).2.1) (a' := a) (by
          rw [hd x hx]
          exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
            (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _))).trans
              (ha _ (hmaps hx)).2.2.2.1)
      exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_right _ _)⟩)
    (fun x hx v => by
      have h1 : v = Ring.inverse (familyGauge J (τ, x.1, x.2))
          (endRotation φ (-x.1) ((endRotation φ x.1).comp (P x) v)) := by
        rw [(hPg x hx).1, ContinuousLinearMap.comp_apply, endRotation_neg_apply]
        exact (familyGauge_inverse_apply hJ hτ hx.1 x.2 v).2.symm
      conv_lhs => rw [h1]
      rw [mul_assoc]
      exact ((Ring.inverse (familyGauge J (τ, x.1, x.2))).le_of_opNorm_le
        (ha _ (hmaps hx)).2.2.1 _).trans (mul_le_mul_of_nonneg_left
          ((endRotation φ (-x.1)).le_of_opNorm_le (hr _ hx.1).2 _) ha0))
    (mul_nonneg ha0 hr0)
    (fun x hx v => by
      simp only [L, hπ x hx, (hPg x hx).1, ContinuousLinearMap.comp_apply, Function.comp_apply,
        endRotation_neg_apply, hJ.familyGauge_I hτ hx.1 x.2 v])
    (fun t v hv => by
      simp only [(hPg ((0 : ℝ), t) ⟨left_mem_Icc.2 zero_le_one, trivial⟩).1,
        ContinuousLinearMap.comp_apply, Function.comp_apply,
        (hJ.familyGauge_real hτ t hv).1, endRotation_zero]
      exact hv)
    (fun t v hv => by
      simp only [(hPg ((1 : ℝ), t) ⟨right_mem_Icc.2 zero_le_one, trivial⟩).1,
        ContinuousLinearMap.comp_apply, Function.comp_apply, (hJ.familyGauge_real hτ t hv).2]
      exact ⟨v, hv, rfl⟩)
    (hTc.comp_continuous hπc hπm) (fun x _ => (ha _ (hπm x)).2.2.2.2)
    (fun x hx v => by
      simp only [L, hπ x hx, fderiv_turned_apply φ (hP.differentiable (by simp) x), hd x hx,
        gaugeTerm, (hPg x hx).1, Function.comp_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.inr_apply, (familyGauge_inverse_apply hJ hτ hx.1 x.2 _).1, map_add,
        one_smul, zero_smul, zero_add, endRotation_neg_apply]
      abel)
  refine ⟨C, fun ξ => (hC ξ).trans (le_of_eq (congrArg (C * ‖·‖) (Lp.ext ?_)))⟩
  filter_upwards [CR.isCauchyRiemannOperator_crOperator (hTc.comp
      (continuous_const.prodMk continuous_id).continuousOn hmaps)
      ⟨a, fun x hx => (ha _ (hmaps hx)).2.2.2.2⟩ ξ,
    CR.isCauchyRiemannOperator_crOperator (hTc.comp_continuous hπc hπm).continuousOn
      ⟨a, fun x _ => (ha _ (hπm x)).2.2.2.2⟩ ξ, CR.ae_mem_strip] with x h₁ h₂ hx
  refine h₂.trans (Eq.trans ?_ h₁.symm)
  simp only [Function.comp_apply, hπ x hx, id_eq]

/-- **Turned tame operators are bounded below.** If one form tames the structures of a member of a
tamed family, turned by the rotations of speeds `φ`, uniformly on the strip, its operator with the
term `i diag φ` is bounded below. -/
theorem exists_norm_le_linOperator_of_turned (hp : 2 < p) (hp' : p ≠ ⊤) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi)
    {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Jp Jm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hskew : ∀ v w, β v w = -β w v)
    (hiso : ∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
      β v w = 0 ∧ β (endRotation φ 1 v) (endRotation φ 1 w) = 0)
    {c : ℝ} (hc : 0 < c) (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      c * ‖v‖ ^ 2 ≤ β v (endRotation φ x.1 (J (τ, x.1, x.2) (endRotation φ (-x.1) v)))) :
    ∃ C, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
      ‖ξ‖ ≤ C * ‖linOperator (fun x => J (τ, x.1, x.2))
        (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) ξ‖ := by
  have hB : HasEndLimits (fun _ : ℝ × ℝ × ℝ => CR.diagTerm (fun k _ => φ k) ((0 : ℝ), (0 : ℝ)))
      (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) fun _ =>
        CR.diagTerm (fun k _ => φ k) (0, 0) :=
    hasEndLimits_static continuousOn_const
  obtain ⟨⟨hg, hdg⟩, hg', -⟩ := hasEndLimits_gauge hJ hJs hJp hJps hJm hJms hlim hdlim
  have hT := hasEndLimits_gaugeTerm hJ hJs hJp hJps hJm hJms hlim hdlim hB
  obtain ⟨e, e', hconj⟩ :=
    exists_conjugation (p := p) hJ hJs hJp hJps hJm hJms hlim hdlim hB hτ
  obtain ⟨a₁, ha₁⟩ := hlim.exists_bound
  obtain ⟨a₂, ha₂⟩ := hg.exists_bound
  obtain ⟨a₃, ha₃⟩ := hg'.exists_bound
  obtain ⟨a₄, ha₄⟩ := hdg.exists_bound
  obtain ⟨a₅, ha₅⟩ := hT.exists_bound
  obtain ⟨C, hC⟩ := exists_norm_le_crOperator_of_turned (p := p) hp hp' hφ hJ hJs hτ
    (a := max a₁ (max a₂ (max a₃ (max a₄ a₅)))) (fun q hq =>
      ⟨(ha₁ q hq).trans (le_max_left _ _),
        (ha₂ q hq).trans (le_max_of_le_right (le_max_left _ _)),
        (ha₃ q hq).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
        (ha₄ q hq).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
        (ha₅ q hq).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))⟩)
    hT.continuousOn hskew hiso hc htame
  refine ⟨‖e.toContinuousLinearMap‖ * (|C| * ‖e'.symm.toContinuousLinearMap‖), fun ξ => ?_⟩
  have h := hconj (e.symm ξ)
  rw [e.apply_symm_apply] at h
  refine (by simpa using e.toContinuousLinearMap.le_opNorm (e.symm ξ) :
    ‖ξ‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm ξ‖).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (ContinuousLinearMap.opNorm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) (e'.symm.toContinuousLinearMap.le_opNorm _)
  simp [h]

/-- **The operators of the ends are bounded below.** -/
theorem exists_norm_le_linOperator_end (hp : 2 < p) (hp' : p ≠ ⊤) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi) {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : IsTamedFamily fun q => K (q.1, q.2.1))
    (hKs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (htame : IsTurnedTame φ K τ) :
    ∃ C, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
      ‖ξ‖ ≤ C * ‖linOperator (fun x => K (τ, x.1)) (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0))
        ξ‖ := by
  obtain ⟨β, hskew, hiso, htame⟩ := htame
  have hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hKs.continuousOn.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun a ha => ⟨ha.1, ha.2, trivial⟩
  have hKd : DifferentiableOn ℝ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hKs.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun a ha => ⟨ha.1, ha.2, trivial⟩).differentiableOn (f := K) (by simp)
  set S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hSdef
  have hdK : HasEndLimits (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1)) S)
      (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1)) S (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1)) S (a.1, a.2, 0)) := by
    have hc := hKs.continuousOn_fderivWithin uniqueDiffOn_domain (by simp)
    have h := hasEndLimits_static (hc.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun a ha => ⟨ha.1, ha.2, trivial⟩)
    refine ⟨hc, fun a ha b hb => (h.top a ha b hb).congr' ?_,
      fun a ha b hb => (h.bot a ha b hb).congr' ?_⟩ <;>
    · filter_upwards [eventually_mem_endFilter a b _] with q hq
      exact (fderivWithin_static hKd hq).symm
  set L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => (endRotation φ s).comp
    ((K (τ, (projIcc 0 1 zero_le_one s : ℝ))).comp (endRotation φ (-s))) with hL
  have hrc : Continuous (endRotation φ) := (contDiff_endRotation φ (n := 0)).continuous
  have hLc : Continuous L := hrc.clm_comp ((hKc.comp_continuous
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc))
    fun s => ⟨hτ, (projIcc 0 1 zero_le_one s).2⟩).clm_comp (hrc.comp continuous_neg))
  obtain ⟨c, hc, hcL⟩ := exists_pos_le_of_tame (β := β) hLc fun s hs v hv => by
    simpa [L, projIcc_of_mem zero_le_one hs] using htame s hs v hv
  exact exists_norm_le_linOperator_of_turned hp hp' hφ hK hKs hK hKs hK hKs
    (hasEndLimits_static hKc) hdK hτ hskew hiso hc fun x hx v => by
      simpa [L, projIcc_of_mem zero_le_one hx.1] using hcL x.1 hx.1 v

/-- **The index of a tamed linearised operator.** -/
theorem isFredholm_index_linOperator_of_tamedFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Jp Jm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ}
    (hφp : ∀ k, ∀ n : ℤ, φp k ≠ n * Real.pi) (hφm : ∀ k, ∀ n : ℤ, φm k ≠ n * Real.pi)
    (hA : HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2)
      (fun _ => CR.diagTerm (fun k _ => φp k) (0, 0))
      (fun _ => CR.diagTerm (fun k _ => φm k) (0, 0)))
    (htp : ∀ τ ∈ Icc (0 : ℝ) 1, IsTurnedTame φp Jp τ)
    (htm : ∀ τ ∈ Icc (0 : ℝ) 1, IsTurnedTame φm Jm τ) :
    (linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
        (fun x => J (1, x.1, x.2)) A).IsFredholm ∧
      (linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
          (fun x => J (1, x.1, x.2)) A).toLinearMap.index =
        ∑ k, ⌊φp k / Real.pi⌋ - ∑ k, ⌊φm k / Real.pi⌋ := by
  obtain ⟨a, ha⟩ := hA.exists_bound
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hAc : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hA.continuousOn.comp (f := fun x : ℝ × ℝ => ((0 : ℝ), x.1, x.2))
      (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨h01, hx.1, trivial⟩
  have hconst : ∀ φ : Fin d → ℝ, (∀ k, ∀ n : ℤ, φ k ≠ n * Real.pi) → ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ C, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖CR.crOperator (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) ξ‖ :=
    fun φ hφ τ _ => CR.exists_norm_le_crOperator_const hp hp' φ hφ
  obtain ⟨h0, hi0⟩ := CR.isFredholm_index_eq_of_ends_homotopy (S := A)
    (P := fun _ _ => CR.diagTerm (fun k _ => φp k) (0, 0))
    (M := fun _ _ => CR.diagTerm (fun k _ => φm k) (0, 0)) hp hp' hAc
    ⟨a, fun x hx => ha ((0 : ℝ), x.1, x.2) ⟨h01, hx.1, trivial⟩⟩ continuousOn_const
    continuousOn_const (fun ε hε => (hA.uniform h01 hε).1) (fun ε hε => (hA.uniform h01 hε).2)
    hφm hφp (fun _ _ => rfl) (fun _ _ => rfl) (hconst φp hφp) (hconst φm hφm)
  obtain ⟨hF, hi⟩ := isFredholm_index_linOperator_eq hp hp' hJ hJs hJp hJps hJm hJms hlim hdlim hA
    (fun τ hτ => exists_norm_le_linOperator_end hp hp' hφp hJp hJps hτ (htp τ hτ))
    (fun τ hτ => exists_norm_le_linOperator_end hp hp' hφm hJm hJms hτ (htm τ hτ))
    (show (CR.crOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
      (p := p) fun x => A x).IsFredholm from h0)
  exact ⟨hF, hi.trans hi0⟩

end FloerAnalysis.TR
