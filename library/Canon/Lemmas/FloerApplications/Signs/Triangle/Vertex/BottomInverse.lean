/-
The bounded inverse at a triangle glued at the first vertex with a disc.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedKernel
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.InverseChange
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros

/-!
# The inverse at the first vertex

A disc and a triangle glued with a long neck, read in the frame of the triangle.  Where a form is
positive on the kernel vector of the disc at a point, the linearisation near the spliced section,
completed by the form near the moved point, has an inverse bounded independently of the neck.

## Main results

* `FarFloer.Signs.exists_equiv_glued_near`: the inverse completed by the normalisations.
* `FarFloer.Signs.exists_glued_bottom_inverse`: the inverse on the glued strip.
* `FarFloer.Signs.exists_bottom_inverse`: the inverse in the frame of the triangle.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open HeegaardFloer (strip)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Translation

variable {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'} {τ : ℝ}

variable (hC hC') in
/-- A translation of the punctures gives isomorphisms of the sections and of the values, bounded
with their inverses by the number of the punctures alone. -/
theorem exists_equiv_translate (h : C' = C.image (· + τ)) :
    ∃ (S : PuncturedSections d hC p ≃L[ℝ] PuncturedSections d hC' p)
      (Z : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C')),
      (∀ ξ, S ξ = shiftSections (isShiftCut_translate h) ξ) ∧
      (∀ f, Z f = shiftValue (isShiftCut_translate h) f) ∧
      ‖(S : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p)‖ ≤
        (3 + 0 + 18 * (C.card : ℝ)) * (1 + 9 * C.card) ∧
      ‖(Z.symm : Lp (Fin d → ℂ) p (puncturedMeasure C') →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C))‖ ≤
        (3 + 0 + 18 * (C.card : ℝ)) * (1 + 9 * C.card) := by
  have hcard : C'.card = C.card := h ▸ Finset.card_image_of_injective _ (add_left_injective _)
  have h' := image_translate_symm h
  have e : C' = C.image (· + - -τ) := by rw [neg_neg]; exact h
  let S₁ : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p :=
    shiftSections (isShiftCut_translate h)
  let S₂ : PuncturedSections d hC' p →L[ℝ] PuncturedSections d hC p :=
    shiftSections (isShiftCut_translate h')
  let Z₁ : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C') :=
    shiftValue (isShiftCut_translate h)
  let Z₂ : Lp (Fin d → ℂ) p (puncturedMeasure C') →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
    shiftValue (isShiftCut_translate h')
  refine ⟨ContinuousLinearEquiv.equivOfInverse S₁ S₂
      (fun ξ => shiftSections_translate_translate h h' ξ) (fun ξ => ?_),
    ContinuousLinearEquiv.equivOfInverse Z₁ Z₂ (fun f => ?_) (fun f => ?_),
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · simpa only [neg_neg] using
      shiftSections_translate_translate (hC := hC') (hC' := hC) h' e ξ
  · refine Lp.ext ?_
    filter_upwards [coeFn_shiftValue_translate h' (Z₁ f),
      ae_moveTime (coeFn_shiftValue_translate h f) C (-τ)] with x h₁ h₂
    exact h₁.trans (h₂.trans (congrArg f (moveTime_moveTime_neg τ x)))
  · refine Lp.ext ?_
    filter_upwards [coeFn_shiftValue_translate h (Z₂ f),
      ae_moveTime (coeFn_shiftValue_translate h' f) C' τ] with x h₁ h₂
    exact h₁.trans (h₂.trans (congrArg f (moveTime_neg_moveTime τ x)))
  · exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      (norm_shiftSections_translate_le h)
  · have hb := norm_shiftValue_translate_le (d := d) (p := p) hC' hC h'
    rw [hcard] at hb
    exact hb

/-- Translated coefficients have the translated linearisation. -/
theorem exists_deriv_translate_eq (h : C' = C.image (· + τ))
    {J : Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)} (hJ : IsStoredJets J)
    {J' : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJ' : IsStoredJets J') {c : Coefficients (puncturedMeasure C) p (Fin d → ℂ)}
    {c' : Coefficients (puncturedMeasure C') p (Fin d → ℂ)} (hr : c'.radius = c.radius)
    (heq : ∀ q, c'.a q = c.a (moveTime τ q) ∧ c'.Da q = c.Da (moveTime τ q) ∧
      c'.Db q = c.Db (moveTime τ q))
    {ξ : PuncturedSections d hC p}
    (hin' : c'.InBall J' (shiftSections (isShiftCut_translate h) ξ)) :
    ∃ hin : c.InBall J ξ, ∀ w,
      c'.deriv J' hin' (shiftSections (isShiftCut_translate h) w) =
        shiftValue (isShiftCut_translate h) (c.deriv J hin w) := by
  have hjets : ∀ w : PuncturedSections d hC p, ∀ᵐ q ∂puncturedMeasure C',
      J'.val (shiftSections (isShiftCut_translate h) w) q = J.val w (moveTime τ q) ∧
        J'.ds (shiftSections (isShiftCut_translate h) w) q = J.ds w (moveTime τ q) ∧
        J'.dt (shiftSections (isShiftCut_translate h) w) q = J.dt w (moveTime τ q) := fun w => by
    have hj := coeFn_shiftJets_translate h (w : Lp (TR.Jet d) p (puncturedMeasure C))
    rw [← coe_shiftSections (hC' := hC') (isShiftCut_translate h) w] at hj
    filter_upwards [hJ' (shiftSections (hC' := hC') (isShiftCut_translate h) w),
      hj, ae_moveTime (hJ w) C' τ] with q ha hq hb
    rw [hq] at ha
    exact ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm, ha.2.2.trans hb.2.2.symm⟩
  have hin : c.InBall J ξ := by
    filter_upwards [ae_moveTime hin' C (-τ), ae_moveTime (hjets ξ) C (-τ)] with q hq hj
    rwa [hj.1, moveTime_moveTime_neg, hr] at hq
  refine ⟨hin, fun w => Lp.ext ?_⟩
  filter_upwards [c'.coeFn_deriv J' hin' (shiftSections (isShiftCut_translate h) w),
    coeFn_shiftValue_translate h (c.deriv J hin w),
    ae_moveTime (c.coeFn_deriv J hin w) C' τ, hjets ξ, hjets w]
    with q h₁ h₂ h₃ hx hw
  rw [h₁, h₂, h₃]
  simp only [GLUB.Coefficients.derivFun, hx.1, hx.2.2, hw.1, hw.2.1, hw.2.2, (heq q).1,
    (heq q).2.1, (heq q).2.2]

/-- Translated coefficients have the translated equation. -/
theorem op_translate_eq (h : C' = C.image (· + τ))
    {J : Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)} (hJ : IsStoredJets J)
    {J' : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJ' : IsStoredJets J') {c : Coefficients (puncturedMeasure C) p (Fin d → ℂ)}
    {c' : Coefficients (puncturedMeasure C') p (Fin d → ℂ)}
    (heq : ∀ q, c'.a q = c.a (moveTime τ q) ∧ c'.b q = c.b (moveTime τ q))
    {ξ : PuncturedSections d hC p} (hin : c.InBall J ξ)
    (hin' : c'.InBall J' (shiftSections (isShiftCut_translate h) ξ)) :
    c'.op J' (shiftSections (isShiftCut_translate h) ξ) =
      shiftValue (isShiftCut_translate h) (c.op J ξ) := by
  have hj := coeFn_shiftJets_translate h (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
  rw [← coe_shiftSections (hC' := hC') (isShiftCut_translate h) ξ] at hj
  refine Lp.ext ?_
  filter_upwards [c'.coeFn_op J' hin', coeFn_shiftValue_translate h (c.op J ξ),
    ae_moveTime (c.coeFn_op J hin) C' τ,
    hJ' (shiftSections (hC' := hC') (isShiftCut_translate h) ξ),
    hj, ae_moveTime (hJ ξ) C' τ] with q h₁ h₂ h₃ ha hq hb
  rw [hq] at ha
  rw [h₁, h₂, h₃]
  simp only [GLUB.Coefficients.opFun, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, (heq q).1,
    (heq q).2]

/-- Translated coefficients have a translated bounded inverse, for a form at a translated
point. -/
theorem exists_equiv_deriv_translate (h : C' = C.image (· + τ))
    {J : Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)} (hJ : IsStoredJets J)
    {J' : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJ' : IsStoredJets J') {c : Coefficients (puncturedMeasure C) p (Fin d → ℂ)}
    {c' : Coefficients (puncturedMeasure C') p (Fin d → ℂ)} (hr : c'.radius = c.radius)
    (heq : ∀ q, c'.a q = c.a (moveTime τ q) ∧ c'.Da q = c.Da (moveTime τ q) ∧
      c'.Db q = c.Db (moveTime τ q))
    {ξ : PuncturedSections d hC p}
    (hin' : c'.InBall J' (shiftSections (isShiftCut_translate h) ξ))
    {n : ℕ} (hn : C.card = n) {M : ℝ} {q₀ q₁ : ℝ × ℝ} (hq : moveTime τ q₁ = q₀)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hinv : ∀ hin : c.InBall J ξ,
      ∃ E : PuncturedSections d hC p ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) × ℝ,
        (∀ w, E w = (c.deriv J hin w, ℓ (rep w q₀))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure C) × ℝ →L[ℝ]
          PuncturedSections d hC p)‖ ≤ M) :
    ∃ E : PuncturedSections d hC' p ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C') × ℝ,
      (∀ w, E w = (c'.deriv J' hin' w, ℓ (rep w q₁))) ∧
      ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure C') × ℝ →L[ℝ]
        PuncturedSections d hC' p)‖ ≤
        (3 + 0 + 18 * (n : ℝ)) * (1 + 9 * n) * (|M| * ((3 + 0 + 18 * (n : ℝ)) * (1 + 9 * n))) := by
  subst hn
  have hK : (1 : ℝ) ≤ (3 + 0 + 18 * (C.card : ℝ)) * (1 + 9 * C.card) := by
    have := Nat.cast_nonneg (α := ℝ) C.card
    nlinarith [mul_nonneg this this]
  obtain ⟨hin, hd⟩ := exists_deriv_translate_eq h hJ hJ' hr heq hin'
  obtain ⟨E, hE, hEn⟩ := hinv hin
  obtain ⟨S, Z, hS, hZ, hSn, hZn⟩ := exists_equiv_translate (d := d) (p := p) hC hC' h
  obtain ⟨E', hE', hE'n⟩ := exists_equiv_conj S Z E hSn hK hZn (hEn.trans (le_abs_self M))
  refine ⟨E', fun w => ?_, hE'n⟩
  obtain ⟨v, rfl⟩ := S.surjective w
  have hrep : rep (S v) q₁ = rep v q₀ := by rw [hS v, rep_shiftSections_translate h, hq]
  rw [hE' v, hE v, hrep, hZ, ← hd v, ← hS v]

end Translation

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))
  (hC₁ : C false = ∅) (hC₂ : C true = {0})

include hC₁ hC₂ in
/-- Near the time of the disc an inserted section of the disc is that section. -/
theorem rep_ins_first_disc_eq {T : ℝ} (hT : 4 ≤ T) (hN : IsLongNeck C T)
    (x : PuncturedSections d (hC false) p) {q : ℝ × ℝ} (hq : q ∈ strip) (hqT : 4 * |q.2| ≤ T) :
    rep (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins false) x) q = rep x q := by
  have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
  have hmem : q ∈ puncturedStrip (gluePunctures C T) := by
    rw [← moveTime_mem_puncturedStrip_iff himg, hC₂, puncturedStrip_zero]
    refine ⟨⟨by simpa [moveTime] using hq.1, mem_univ _⟩, fun h => ?_⟩
    have := congrArg Prod.snd (mem_singleton_iff.1 h)
    simp [moveTime, glueShift] at this
    linarith [le_abs_self q.2]
  have hm : moveTime (glueShift T false) q = q := by simp [moveTime, glueShift]
  have hi : insCut T false q.2 = 1 := by
    simpa using (cuts_eq_of_abs_le hT hqT (t := q.2) (j := false)
      (by simp [glueShift]) false).1
  have e := eqOn_puncturedStrip_of_ae
    (rep_shiftSections_ae (hC' := hN.isSpaced hC) (hN.isShiftCut_ins false) x)
    (continuousOn_rep _) (((isCutoff_insCut T false).contDiff.continuous.comp
      continuous_snd).continuousOn.fun_smul ((continuousOn_rep x).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
          fun a ha => by
            rw [show puncturedStrip (C false) = strip by simp [puncturedStrip, hC₁]]
            exact ⟨ha.1.1, mem_univ _⟩)) hmem
  simpa [hi, hm, moveTime, glueShift] using e

/-- **The inverse near the spliced section**, completed by the normalisations. -/
theorem exists_equiv_glued_near [∀ k, CompleteSpace (G k)] (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) :
    ∃ M ≥ (0 : ℝ), ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets J →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c.InBall J (gluedSection P hN + η),
      ∃ E : PuncturedSections d (hN.isSpaced hC) p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k),
        (∀ w, E w = (c.deriv J h w, ContinuousLinearMap.pi (gluedFunctional P hN) w)) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
          PuncturedSections d (hN.isSpaced hC) p)‖ ≤ M := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₁, hδ₁, hinv⟩ := exists_inverse_glued P hp' hR hP hreg B S
  obtain ⟨D, hD, hder⟩ := exists_norm_deriv_glued_sub_le P B hS₀
  refine ⟨2 * |M|, by positivity, min δ₁ (1 / (2 * (|M| * D + 1))), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv] with T hT hinv hN J hJ c hc η hη h
  have hr : ∀ j, (P j).coeff.radius = (P false).coeff.radius := fun j => by
    cases j
    exacts [rfl, hP.radius_eq]
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [ae_norm_val_gluedSection_le P hN hr hJ] with y hy
    rw [mem_closedBall_zero_iff, (hc.radius_eq false).trans (hr false)]
    linarith [(P false).coeff.radius_pos]
  let J' : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hJ le_rfl c _ (min_le_left _ _) hc hin
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  let Q : PuncturedSections d (hN.isSpaced hC) p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) :=
    (c.deriv J' h - c.deriv J' hin).prod 0
  have hQ : ‖Q‖ ≤ D * ‖η‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
    simp only [Q, ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_mk, norm_zero,
      sub_apply, max_eq_left (norm_nonneg _)]
    rw [norm_sub_rev]
    exact hder T hT hN J' hJ le_rfl c hc.bound_le η hin h w
  have hsmall : ‖Q‖ * ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) ×
      (∀ k, G k) →L[ℝ] PuncturedSections d (hN.isSpaced hC) p)‖ ≤ 1 / 2 := by
    refine (mul_le_mul (hQ.trans (mul_le_mul_of_nonneg_left (hη.trans (min_le_right _ _)) hD))
      (hEn.trans (le_abs_self M)) (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨E₁, hE₁, hE₁n⟩ := exists_equiv_of_norm_mul_le E Q hsmall
  refine ⟨E₁, fun w => ?_,
    hE₁n.trans (mul_le_mul_of_nonneg_left (hEn.trans (le_abs_self M)) zero_le_two)⟩
  rw [hE₁, hE]
  simp only [Q, ContinuousLinearMap.prod_apply, zero_apply, Prod.mk_add_mk, add_zero, sub_apply,
    add_sub_cancel]
  rfl

include hC₁ in
/-- A form positive on a section of the disc at a point is, near it, at least half as large. -/
theorem exists_form_pos_near {x : PuncturedSections d (hC false) p} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀)) :
    ∃ δ > 0, ∀ q ∈ strip, ‖q - p₀‖ ≤ δ →
      ℓ (rep x p₀) / 2 ≤ ℓ (rep x q) ∧ |q.2| ≤ |p₀.2| + 1 := by
  have hdisc : puncturedStrip (C false) = strip := by simp [puncturedStrip, hC₁]
  have hc : ContinuousWithinAt (fun q => ℓ (rep x q)) strip p₀ :=
    (ℓ.continuous.comp_continuousOn (hdisc ▸ continuousOn_rep x)) p₀ hp₀
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hc _ (half_pos hpos)
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun q hq hd => ⟨?_, ?_⟩⟩
  · have := h hq (by rw [dist_eq_norm]; linarith [min_le_left (δ / 2) 1])
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  · have h₁ : |q.2 - p₀.2| ≤ 1 :=
      ((norm_snd_le (q - p₀)).trans hd).trans (min_le_right _ _)
    linarith [abs_sub_abs_le_abs_sub q.2 p₀.2]

/-- Where only the disc has a normalisation and a pairing decides it, the glued normalisations
lie on the line of those of the inserted vector with pairing one, whose norm is at most its
own. -/
theorem gluedFunctional_ins_line [Subsingleton (G true)] {T : ℝ} (hN : IsLongNeck C T)
    {π : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d (hC false) p}
    (hπ : π x = 1) (hTw : 4 * (P false).window ≤ T) :
    ‖ContinuousLinearMap.pi (gluedFunctional P hN)
        (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins false) x)‖ ≤
      ‖(P false).functional x‖ ∧
    ∀ u, ∃ t : ℝ, ContinuousLinearMap.pi (gluedFunctional P hN) u =
      t • ContinuousLinearMap.pi (gluedFunctional P hN)
        (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_ins false) x) := by
  let i₀ : PuncturedSections d (hN.isSpaced hC) p :=
    shiftSections (hN.isShiftCut_ins false) x
  obtain ⟨hins, -⟩ := gluedFunctional_ins P hN (k := false) hTw
  have hf : ‖ContinuousLinearMap.pi (gluedFunctional P hN) i₀‖ ≤ ‖(P false).functional x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    cases k
    · exact (congrArg norm (hins x)).le
    · rw [Subsingleton.elim (ContinuousLinearMap.pi (gluedFunctional P hN) i₀ true) 0, norm_zero]
      exact norm_nonneg _
  have hline : ∀ u, ∃ t : ℝ, ContinuousLinearMap.pi (gluedFunctional P hN) u =
      t • ContinuousLinearMap.pi (gluedFunctional P hN) i₀ := fun u => by
    refine ⟨π (shiftSections (hC' := hC false) (hN.isShiftCut_res false) u), funext fun k => ?_⟩
    cases k
    · simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, i₀]
      rw [hins x, ← map_smul, gluedFunctional, ContinuousLinearMap.comp_apply, ← sub_eq_zero,
        ← map_sub, hfun, map_sub, map_smul, hπ, smul_eq_mul, mul_one, sub_self]
    · exact Subsingleton.elim _ _
  exact ⟨hf, hline⟩

include hC₁ hC₂ in
/-- **The inverse on the glued strip.**  For long necks the linearisation near the spliced
section, completed near a point by a form positive there on the kernel vector of the disc, has
an inverse with one bound. -/
theorem exists_glued_bottom_inverse [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ)
    {π : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d (hC false) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀)) :
    ∃ M : ℝ, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p), IsStoredJets J →
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c.InBall J (gluedSection P hN + η), ∀ q ∈ strip, ‖q - p₀‖ ≤ δ →
      ∃ E : PuncturedSections d (hN.isSpaced hC) p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × ℝ,
        (∀ w, E w = (c.deriv J h w, ℓ (rep w q))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) × ℝ →L[ℝ]
          PuncturedSections d (hN.isSpaced hC) p)‖ ≤ M := by
  obtain ⟨M, hM₀, δ₁, hδ₁, hinv⟩ := exists_equiv_glued_near P hp' hR hP hreg B
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le_frame (hC := hC) (j := true) hC₁ hp hp'
  obtain ⟨δ₃, hδ₃, hnear⟩ := exists_form_pos_near hC₁ hp₀ hpos
  obtain ⟨δ₂, hδ₂, hker⟩ := exists_norm_kernel_sub_ins_le P hp' hR hP hreg B false hx
    (ε := ℓ (rep x p₀) / 2 / (2 * (‖ℓ‖ * K + 1))) (by positivity)
  refine ⟨M + M * ‖(P false).functional x‖ * (1 + ‖ℓ‖ * K * M) / (ℓ (rep x p₀) / 2 / 2),
    min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, ?_⟩
  filter_upwards [hinv, hker, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (4 * (|p₀.2| + 1)), eventually_ge_atTop (4 * (P false).window)]
    with T hinv hker h4 hTp hTw hN J hJ c hc η hη h q hq hqd
  obtain ⟨hval, hqT⟩ := hnear q hq (hqd.trans (min_le_right _ _))
  have hle₁ : min (min δ₁ δ₂) δ₃ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min δ₁ δ₂) δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : ∀ {δ}, min (min δ₁ δ₂) δ₃ ≤ δ → IsGluedCoefficients P c R₀ B δ := fun {δ} hle =>
    { radius_eq := hc.radius_eq
      bound_le := hc.bound_le
      near := fun k => (hc.near k).mono fun y hy hk z hz => by
        obtain ⟨a₁, a₂, a₃, a₄⟩ := hy hk z hz
        refine ⟨a₁.trans hle, a₂.trans hle, a₃.trans hle,
          a₄.trans (mul_le_mul_of_nonneg_right hle (add_nonneg (norm_nonneg z) ?_))⟩
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J hJ c (hc' hle₁) η (hη.trans hle₁) h
  let i₀ : PuncturedSections d (hN.isSpaced hC) p :=
    shiftSections (hN.isShiftCut_ins false) x
  obtain ⟨hLw, hFw⟩ := Prod.mk.inj ((hE _).symm.trans
    (E.apply_symm_apply (0, ContinuousLinearMap.pi (gluedFunctional P hN) i₀)))
  let ev : PuncturedSections d (hN.isSpaced hC) p →L[ℝ] ℝ :=
    (ℓ.toLinearMap.comp ((LinearMap.proj q).comp
      (rep (d := d) (p := p) (hC := hN.isSpaced hC)))).mkContinuous (‖ℓ‖ * K) fun w => by
        refine (ℓ.le_opNorm _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hKb T hN w q) (norm_nonneg _)
  obtain ⟨hf, hline⟩ := gluedFunctional_ins_line P hN hfun hπ hTw
  have hsm : ‖ℓ‖ * K * (ℓ (rep x p₀) / 2 / (2 * (‖ℓ‖ * K + 1))) ≤ ℓ (rep x q) / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hval (mul_nonneg (norm_nonneg ℓ) hK)]
  obtain ⟨E', hE', hE'n⟩ := exists_equiv_of_line_near E hE hEn (n := ‖(P false).functional x‖)
    (f₁ := ContinuousLinearMap.pi (gluedFunctional P hN) i₀) hf hline ev
    (LinearMap.mkContinuous_norm_le _ (by positivity) _)
    ((half_pos hpos).trans_le hval) (i := i₀)
    (congrArg ℓ (rep_ins_first_disc_eq hC₁ hC₂ h4 hN x hq (by linarith)))
    (hker hN J hJ c (hc' hle₂) η (hη.trans hle₂) h _ hLw (congrFun hFw)) hsm
  refine ⟨E', hE', hE'n.trans ?_⟩
  gcongr

include hC₁ hC₂ in
/-- **The inverse in the frame of the triangle**, for any translated coefficients there. -/
theorem exists_bottom_inverse [∀ k, CompleteSpace (G k)] [Subsingleton (G true)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : IsClosed (chartSpace (CR.realSubspace d) p :
      Set (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ)
    {π : PuncturedSections d (hC false) p →L[ℝ] ℝ}
    (hfun : ∀ ξ, (P false).functional ξ = 0 ↔ π ξ = 0) {x : PuncturedSections d (hC false) p}
    (hx : (P false).coeff.deriv (P false).jets (P false).inBall x = 0) (hπ : π x = 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hpos : 0 < ℓ (rep x p₀)) :
    ∃ M : ℝ, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ),
      IsGluedCoefficients P c R₀ B δ →
      ∀ c' : Coefficients (puncturedMeasure (C true)) p (Fin d → ℂ), c'.radius = c.radius →
      (∀ q, c'.a q = c.a (q + (0, 2 * T)) ∧ c'.Da q = c.Da (q + (0, 2 * T)) ∧
        c'.Db q = c.Db (q + (0, 2 * T))) →
      ∀ J' : Jets (puncturedMeasure (C true)) p (Fin d → ℂ) (PuncturedSections d (hC true) p),
      IsStoredJets J' → ∀ η : PuncturedSections d (hN.isSpaced hC) p, ‖η‖ ≤ δ →
      ∀ h : c'.InBall J' (frameSections (j := true) hC hC₁ hN (gluedSection P hN + η)),
      ∀ q ∈ strip, ‖q - p₀‖ ≤ δ →
      ∃ E : PuncturedSections d (hC true) p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure (C true)) × ℝ,
        (∀ w, E w = (c'.deriv J' h w, ℓ (rep w (q - (0, 2 * T))))) ∧
        ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure (C true)) × ℝ →L[ℝ]
          PuncturedSections d (hC true) p)‖ ≤ M := by
  obtain ⟨M, δ, hδ, hev⟩ :=
    exists_glued_bottom_inverse P hC₁ hC₂ hp hp' hR hP hreg B hfun hx hπ hp₀ hpos
  refine ⟨(3 + 0 + 18 * ((C true).card : ℝ)) * (1 + 9 * (C true).card) *
    (|M| * ((3 + 0 + 18 * ((C true).card : ℝ)) * (1 + 9 * (C true).card))), δ, hδ, ?_⟩
  filter_upwards [hev] with T hT hN c hc c' hr heq J' hJ' η hη h q hq hqd
  have himg := gluePunctures_eq_image (T := T) (j := true) (C := C) hC₁
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  exact exists_equiv_deriv_translate (image_translate_symm himg) hst hJ' hr
    (fun y => by rw [moveTime_frame]; exact heq y) h
    (himg ▸ Finset.card_image_of_injective _ (add_left_injective _))
    (by rw [moveTime_frame]; exact sub_add_cancel q _)
    (fun hin => hT hN Jt hst c hc η hη hin q hq hqd)

end FarFloer.Signs
