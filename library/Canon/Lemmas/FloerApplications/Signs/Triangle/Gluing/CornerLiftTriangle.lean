/-
Borders of the triangle as borders of the triangle patched at the middle corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatched
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatching
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport

/-!
# Borders of the triangle under patching at the middle corner

The evaluations of a border of the triangle do not see the times deep at the middle corner, and
its right-hand sides are small there.  So for long necks the border is a block of itself in the
patching at that corner.

## Main results

* `FarFloer.Signs.exists_norm_cornerRestrictionValue_shift_le`: a right-hand side deep at the
  corner.
* `FarFloer.Signs.isLifting_cornerPatching_triangle`: the borders of the triangle stay.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleTargets triangleForms cornerPoint)
open scoped ENNReal ComplexConjugate Real

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The factor for the field `i` multiplies norms by the modulus. -/
theorem norm_cornerFactor_mulI (κ : ℂ) (v : Fin d → ℂ) :
    ‖cornerFactor (Gauge.mulI d) κ v‖ = ‖κ‖ * ‖v‖ := by
  have h : cornerFactor (Gauge.mulI d) κ v = conj κ • v := by
    rw [cornerFactor_apply, Gauge.mulI_apply]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;> simp
    ring
  rw [h, norm_smul, Complex.norm_conj]

/-- **A right-hand side of the triangle read deep at the middle corner is small**, with one
threshold for all lead fields with one bound. -/
theorem exists_norm_cornerRestrictionValue_shift_le (hp : p ≠ ⊤) (a : ℝ)
    (e : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hA : IsBoundedLead A a)
      (χ : ℝ → ℝ) (τ : ℝ) (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ),
      (∀ t, χ t ≠ 0 → t - τ ≤ -T / 2) → ‖shiftValue h (cornerRestrictionValue hA e)‖ ≤ δ := by
  set g := cornerRestrictionValue (isBoundedLead_mulI d).1 e
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp g (A := fun T : ℝ => {t : ℝ | t ≤ -T / 2})
    (fun _ => measurableSet_Iic) fun t => (eventually_gt_atTop (-2 * t)).mono fun T hT h => by
      linarith [show t ≤ -T / 2 from h]
  have hc : 0 < 1 + |a| := by positivity
  obtain ⟨L, hL⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const (div_pos hδ hc))
  refine ⟨L, fun T hT A hA χ τ h hχ => ?_⟩
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1 + |a|) (g := shiftValue h (u T)) ?_).trans ?_
  swap
  · refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _
      ((norm_shiftTargets_le h).trans_eq (by norm_num)) (u T)).trans_eq (one_mul _)) hc.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (hL T hT) hc.le).trans_eq ?_
    field_simp
  filter_upwards [coeFn_shiftValue_empty h (cornerRestrictionValue hA e),
    coeFn_shiftValue_empty h (u T),
    ae_moveTime (coeFn_cornerRestrictionValue hA e) ∅ τ,
    ae_moveTime (coeFn_cornerRestrictionValue (isBoundedLead_mulI d).1 e) ∅ τ,
    ae_moveTime (hue T) ∅ τ] with x e₁ e₂ e₃ e₄ e₅
  rw [e₁, e₂]
  by_cases h0 : χ x.2 = 0
  · simp [h0]
  rw [e₅ (show (moveTime τ x).2 ≤ -T / 2 by simpa [moveTime] using hχ _ h0), e₃, e₄, norm_smul,
    norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hz : moveTime τ x ∈ earlyZone
  swap
  · simp [hz]
  rw [indicator_of_mem hz, indicator_of_mem hz, norm_cornerFactor_mulI, ← mul_assoc]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_cornerFactor_le _ _) _).trans ?_
  rw [mul_comm (1 + |a|)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
  linarith [hA.norm_le _ (cornerPoint_interior hz.1).1, le_abs_self a]

/-- A section moved to before the time `b` and extended is not seen away from the corner. -/
theorem rep_cornerExtension_shiftSections_eq_zero {χ : ℝ → ℝ} {τ : ℝ}
    (h : IsShiftCut (∅ : Finset ℝ) ∅ χ τ) {b : ℝ} (hb5 : b ≤ -5) (hb : ∀ t, b < t → χ t = 0)
    (ξ : PuncturedSections d isSpaced_empty p) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hs : Real.exp (2 * π * (b + 2)) < cornerSize 0 (Complex.equivRealProdCLM.symm x)) :
    rep (cornerExtension d p (shiftSections (hC' := isSpaced_empty) h ξ)) x = 0 := by
  refine rep_cornerExtension_eq_zero (a := b + 1) (by linarith) ?_ hx
    (by rwa [show b + 1 + 1 = b + 2 by ring])
  simp only [coe_shiftSections]
  filter_upwards [coeFn_shiftJets h (ξ : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ)))]
    with u hu hub
  rw [hu, (shiftField_eq_zero (notMem_tsupport_of_late hb (by linarith))).1, zero_apply]

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The borders of the triangle stay** under the patching at the middle corner of lead fields
with one bound. -/
theorem isLifting_cornerPatching_triangle
    {A : ℝ → ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ τ ∈ Icc (0 : ℝ) 1, IsBoundedLead (A T τ) a ∧
      ∀ x ∈ interior strip, ∀ w, A T τ x (A T τ x w) = -w) :
    Patching.IsLifting (fun T τ => (cornerPatching (A T τ) T).swap) (triangleSpaces d)
      (triangleSpaces d) (fun _ _ => id) fun _ => id := by
  intro m n ψ Q hψ hQ
  choose ℓ hℓ using fun i => exists_clm_of_triangleForm (hQ i)
  choose x l hx hQl using hQ
  have hℓQ : ∀ i, ∀ u : triangleSectionSubmodule d, Q u i = ℓ i ((triangleSpaces d).emb u) :=
    fun i u => ((hℓ i _).trans
      (congrArg (fun v => Q v i) (rep_triangleSectionEmb two_lt_four four_ne_top u))).symm
  refine ⟨ℓ, hℓQ, fun δ hδ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_cornerValue_le d 4 a
  have hδ' : 0 < δ / (1 + C) := by positivity
  choose L hL using fun j => exists_norm_cornerRestrictionValue_shift_le four_ne_top a
    ((triangleSpaces d).tgt ⟨ψ j, hψ j⟩) hδ'
  have hpos : ∀ i, 0 < cornerSize 0 (Complex.equivRealProdCLM.symm (x i)) := fun i => by
    have hm : x i ∈ puncturedStrip ({0} : Finset ℝ) := by rw [puncturedStrip_zero]; exact hx i
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (hm.2 0 (Finset.mem_singleton_self 0)).symm
  have hlim : Tendsto (fun T : ℝ => Real.exp (2 * π * (-T / 2 + 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.2 fun r =>
      (eventually_ge_atTop (4 - r / π)).mono fun T hT => by
        have := mul_le_mul_of_nonneg_right hT Real.pi_pos.le
        rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at this
        linarith)
  filter_upwards [hA, eventually_ge_atTop 10, eventually_all.2 fun j => eventually_ge_atTop (L j),
    eventually_all.2 fun i => hlim.eventually_lt_const (hpos i)] with T hAT hT hTL hTx
  refine ⟨ℓ, fun _ j => (triangleSpaces d).tgt ⟨ψ j, hψ j⟩, continuousOn_const,
    fun τ hτ => ⟨?_, fun j _ => rfl⟩⟩
  obtain ⟨hAb, hsq⟩ := hAT τ hτ
  obtain ⟨-, hbins, hbpart, hboff, -, -, -⟩ := corner_cuts hT
  have hb5 : -T / 2 ≤ -5 := by linarith
  -- the evaluations do not see what is cut off
  have hzero : ∀ {χ : ℝ → ℝ} {s : ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ s),
      (∀ t, χ t ≠ 0 → t ≤ -T / 2) → ∀ i (ξ : PuncturedSections d isSpaced_empty 4),
        ℓ i (cornerExtension d 4 (shiftSections (hC' := isSpaced_empty) h ξ)) = 0 := by
    intro χ s h hχ i ξ
    rw [hℓ, congrFun (hQl i), rep_cornerExtension_shiftSections_eq_zero h hb5
      (fun t ht => by_contra fun h0 => absurd (hχ t h0) (not_le.2 ht)) ξ (hx i).1 (hTx i), map_zero]
  -- the vectors are small deep at the corner
  have hsmall : ∀ {χ : ℝ → ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ 0),
      (∀ t, χ t ≠ 0 → t ≤ -T / 2) → ∀ j,
        ‖cornerPieceValue hAb h ((triangleSpaces d).tgt ⟨ψ j, hψ j⟩)‖ ≤ δ := by
    intro χ h hχ j
    refine ((ContinuousLinearMap.le_of_opNorm_le _ (hC _ hAb).1 _).trans
      (mul_le_mul_of_nonneg_left (hL j T (hTL j) _ hAb χ 0 h (by simpa using hχ)) hC0)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [cornerPatching_eq hAb hsq hT]
  refine ⟨hψ, hψ, fun i => ⟨x i, l i, hx i, hQl i⟩, hℓQ, ⟨fun j => ?_, fun j => ?_, fun j => ?_,
    fun i w => ?_, fun i ξ => ?_, fun i w => ?_⟩⟩
  · simp only [Patching.swap, cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, id,
      sub_sub_cancel]
    exact hsmall _ hboff j
  · simp only [Patching.swap, cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, id,
      sub_sub_cancel_left, norm_neg]
    exact hsmall _ hbpart j
  · refine (hL j T (hTL j) _ hAb _ _ (isShiftCut_strip
      (isCutoff_cornerPart_back T (sideShift (-1) T)) (-sideShift (-1) T)) fun t ht => ?_).trans
      (div_le_self hδ.le (by linarith))
    simpa using hbpart _ ht
  · simp only [Patching.swap, cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    exact sub_eq_self.2 (hzero _ hboff i _)
  · simp only [Patching.swap, cornerPatchingOn, ContinuousLinearMap.comp_apply]
    exact hzero _ hbins i ξ
  · simp only [Patching.swap, cornerPatchingOn, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    exact (sub_eq_self.2 (hzero _ hbpart i _)).symm

end FarFloer.Signs
