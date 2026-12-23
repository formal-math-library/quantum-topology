/-
Borders of the strip under the patching at the middle corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatched
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatching
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerVector
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport

/-!
# Borders of the strip at the middle corner

A vector of the strip read at the middle corner in the coordinates of the lead field there is, up
to a small error, the vector inserted by the patching, and an evaluation becomes that at the
image of its point.  So a border of the strip is almost a block of the patched triangle.

## Main results

* `FarFloer.Signs.exists_norm_cornerVector_sub_le`: the vectors are almost the inserted ones.
* `FarFloer.Signs.isLifting_cornerPatching_strip`: the borders of the strip stay.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets stripForms)
open SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleTargets triangleWeight cornerPoint
  cornerCoordinate cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped ENNReal ComplexConjugate Real ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The factor at the corner is the rotation by the inverse conjugate derivative, weighted. -/
theorem smul_scaleBy_eq_cornerFactor (r : ℝ) (D : ℂ) (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (v : Fin d → ℂ) :
    r • scaleBy (conj D)⁻¹ a v = cornerFactor a ((r : ℂ) * D⁻¹) v := by
  rw [← map_inv₀ (starRingEnd ℂ), cornerFactor_apply]
  simp [scaleBy, Complex.mul_re, Complex.mul_im, smul_add, smul_smul, sub_eq_add_neg,
    -map_inv₀, -Complex.inv_re, -Complex.inv_im]

/-- A rotation of a vector is bounded by that of the field `i`. -/
theorem norm_scaleBy_apply_le (z : ℂ) {a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C : ℝ} (ha : ‖a‖ ≤ C)
    (v : Fin d → ℂ) :
    ‖scaleBy z a v‖ ≤ (1 + C) * ‖scaleBy z (FloerAnalysis.Gauge.mulI d) v‖ := by
  rw [scaleBy_mulI_apply, norm_smul]
  simp only [scaleBy, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |z.re| * ‖v‖ + |z.im| * ‖a v‖ ≤ ‖z‖ * ‖v‖ + ‖z‖ * (C * ‖v‖) := by
        gcongr
        exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z,
          ContinuousLinearMap.le_of_opNorm_le a ha v]
    _ = (1 + C) * (‖z‖ * ‖v‖) := by ring

/-- A corner factor of a vector is bounded by that of the field `i`. -/
theorem norm_cornerFactor_apply_le (κ : ℂ) {a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C : ℝ}
    (ha : ‖a‖ ≤ C) (v : Fin d → ℂ) :
    ‖cornerFactor a κ v‖ ≤ (1 + C) * ‖cornerFactor (FloerAnalysis.Gauge.mulI d) κ v‖ := by
  have h := norm_scaleBy_apply_le (conj κ) ha v
  have e : ∀ b, scaleBy (conj κ) b v = cornerFactor b κ v := fun b => by
    simpa [map_inv₀] using smul_scaleBy_eq_cornerFactor 1 κ⁻¹ b v
  rwa [e, e] at h

-- the classes of right-hand sides are slow to unfold
/-- **A vector read at the middle corner is almost the inserted one**, with one threshold for
all lead fields with one bound. -/
theorem exists_norm_cornerVector_sub_le {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripTargets d) (a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ∀ (A A₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hA : IsBoundedLead A a),
      (∀ q ∈ interior strip, ‖A₂ q‖ ≤ a) →
      (∀ x ∈ interior strip, (cornerCoordinate x).2 ≤ -T / 2 →
        A x = A₂ (stripPointAtCorner T x)) →
      ∀ hm : cornerVector A₂ T v ∈ triangleTargetSubmodule d,
        ‖(triangleSpaces d).tgt ⟨_, hm⟩ - cornerExtensionValue hA
            (shiftValue (isShiftCut_strip (isCutoff_corner T).1 (sideShift (-1) T))
              ((stripSpaces d).tgt ⟨v, hv⟩))‖ ≤ δ := by
  have hone : GLUA.IsCutoff fun _ : ℝ => (1 : ℝ) :=
    ⟨contDiff_const, fun _ => by simp, ⟨0, fun _ => by simp⟩⟩
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one hv
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨6, 7, by norm_num, by norm_num⟩
  set w : ℝ × ℝ → Fin d → ℂ := strip.indicator fun x _ => ((β x : ℝ) : ℂ)
  have hw : w ∈ stripTargets d := indicator_mem_stripTargets
    (β.hasCompactSupport.comp_left (g := fun (r : ℝ) (_ : Fin d) => (r : ℂ)) (by ext; simp))
    (contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hwm : cornerVector (fun _ => FloerAnalysis.Gauge.mulI d) 0 w ∈
      triangleTargetSubmodule d :=
    cornerVector_mem contDiffOn_const (EndLimit.const _ _) hw 0
  set G : TriangleE d := (triangleSpaces d).tgt ⟨_, hwm⟩
  set e := (stripSpaces d).tgt ⟨v, hv⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_cornerValue_le d 4 1
  set M := 1 + |a|
  have hM : 0 < M := by positivity
  obtain ⟨r, hr0, hr⟩ := exists_norm_stripTail_le four_ne_top e
    (show 0 < δ / (4 * M * (C + 1)) by positivity)
  have hlim : Tendsto (fun T : ℝ => M * |K| * Real.exp (-k * (2 * T - 4)) * ‖G‖) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-4)
      (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))).const_mul_atTop_of_neg
        (neg_neg_iff_pos.2 hk))
    simpa [sub_eq_add_neg] using (h.const_mul (M * |K|)).mul_const ‖G‖
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    (hlim.eventually_le_const (show 0 < δ / 2 by positivity))
  refine ⟨max (max 10 L₁) (4 * r), fun T hTL A A₂ hA hA₂ hag hm => ?_⟩
  have hT : 10 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hTL
  obtain ⟨u, hu, hue⟩ := hr (T / 4) (by linarith [(le_max_right (max 10 L₁) (4 * r)).trans hTL])
  set τ := sideShift (-1) T with hτ
  have hτ2 : τ = -(2 * T) := by simp [hτ, sideShift]
  have hone' := isShiftCut_strip hone τ
  set U : TriangleE d :=
    cornerExtensionValue (isBoundedLead_mulI d).1 (shiftValue hone' u)
  have hU : ‖U‖ ≤ C * ‖u‖ :=
    ((ContinuousLinearMap.le_of_opNorm_le _ (hC _ (isBoundedLead_mulI d).1).1 _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_of_opNorm_le _
        ((norm_shiftTargets_le hone').trans_eq (by norm_num)) u).trans_eq (one_mul _)) hC0))
  refine (norm_le_of_ae_le_three (g₁ := G) (g₂ := U) (g₃ := 0)
    (a := M * |K| * Real.exp (-k * (2 * T - 4))) (b := 2 * M) (c := 0)
    (by positivity) (by positivity) le_rfl ?_).trans ?_
  swap
  · have h1 := hL₁ T (((le_max_right _ _).trans (le_max_left _ _)).trans hTL)
    have h2 : 2 * M * ‖U‖ ≤ δ / 2 := by
      refine (mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_left hu hC0))
        (by positivity)).trans ?_
      field_simp
      nlinarith
    simp only [zero_mul, add_zero]
    linarith
  filter_upwards [Lp.coeFn_sub ((triangleSpaces d).tgt ⟨_, hm⟩) (cornerExtensionValue hA
      (shiftValue (isShiftCut_strip (isCutoff_corner T).1 τ) e)),
    triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hm⟩,
    triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨_, hwm⟩,
    coeFn_cornerExtensionValue hA (shiftValue (isShiftCut_strip (isCutoff_corner T).1 τ) e),
    coeFn_cornerExtensionValue (isBoundedLead_mulI d).1 (shiftValue hone' u),
    ae_cornerCoordinate (coeFn_shiftValue_empty (isShiftCut_strip (isCutoff_corner T).1 τ) e),
    ae_cornerCoordinate (coeFn_shiftValue_empty hone' u),
    ae_cornerCoordinate (ae_moveTime hue ∅ τ),
    ae_cornerCoordinate (ae_moveTime (coeFn_spacedStrip_tgt two_lt_four four_ne_top ⟨v, hv⟩) ∅ τ),
    Punctured.ae_mem_interior ({0} : Finset ℝ)]
    with x e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hx
  have hxt : x ∈ triangleStrip := interior_strip_subset_triangleStrip hx
  have hweight : 0 < triangleWeight x := triangleWeight_pos hxt.2
  set c := cornerCoordinate x with hcdef
  have hc : c ∈ interior strip := (cornerCoordinate_interior hx).1
  have hy : moveTime τ c = stripPointAtCorner T x := by
    simp [moveTime, hτ2, stripPointAtCorner, hcdef]
  set y := stripPointAtCorner T x with hydef
  have hyi : y ∈ interior strip := by
    rw [mem_interior_iff_fst] at hc ⊢
    exact hc
  have hy2 : y.2 = c.2 + 2 * T := rfl
  have hscale : scaleRatio x * triangleWeight x = scale ({0} : Finset ℝ) x :=
    div_mul_cancel₀ _ hweight.ne'
  rw [hy] at e₅ e₆ e₇ e₈
  rw [e₀, Pi.sub_apply]
  change ‖(triangleTargetEmb four_ne_top ⟨_, hm⟩ : TriangleE d) x - _‖ ≤ _
  rw [e₁, e₃,
    show G x = scaleRatio x • cornerVector (fun _ => FloerAnalysis.Gauge.mulI d) 0 w x from e₂,
    show U x = _ from e₄]
  simp only [cornerVector, indicator_of_mem hxt]
  by_cases hz : x ∈ earlyCornerZone
  · rw [indicator_of_mem hz, indicator_of_mem hz, e₅, e₆, one_smul, map_smul,
      Real.smoothTransition.one_of_one_le (by linarith [show c.2 < -4 from hz.2]), one_mul,
      smul_smul, hscale, smul_scaleBy_eq_cornerFactor, e₈]
    by_cases hwin : |y.2| ≤ T / 4
    · have hc2 : c.2 ≤ -7 * T / 4 := by linarith [(abs_le.1 hwin).2]
      rw [(side_of_gt (σ := -1) (U := T) (T := T) (by linarith)
          (t := c.2) (by simp; linarith)).2.1, one_smul, hag x hx (by linarith)]
      rw [show cornerScale x = (scale ({0} : Finset ℝ) x : ℂ) * (cornerDerivative c)⁻¹ from rfl,
        sub_self, norm_zero]
      positivity
    · rw [e₇ (not_le.1 hwin), e₈]
      refine le_trans ?_ (le_add_of_nonneg_right (by simp))
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [show cornerScale x = (scale ({0} : Finset ℝ) x : ℂ) * (cornerDerivative c)⁻¹ from rfl]
      have n₁ := norm_cornerFactor_apply_le ((scale ({0} : Finset ℝ) x : ℂ) *
        (cornerDerivative c)⁻¹) ((hA₂ y hyi).trans (le_abs_self a)) (v y)
      have n₂ := norm_cornerFactor_apply_le ((scale ({0} : Finset ℝ) x : ℂ) *
        (cornerDerivative c)⁻¹) ((hA.norm_le x hx).trans (le_abs_self a)) (v y)
      refine (norm_sub_le _ _).trans ((add_le_add n₁ ((norm_smul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_corner T).1.abs_le_one _)) |>.trans
          n₂)).trans_eq ?_)
      ring
  · rw [indicator_of_notMem hz, sub_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (by simp))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    by_cases hs : -1 ≤ c.2
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
      simp
    have hc4 : -4 ≤ c.2 := not_lt.1 fun h => hz ⟨hx, h⟩
    have hy0 : stripPointAtCorner 0 x = c := by simp [stripPointAtCorner, hcdef]
    have hw1 : w c = fun _ => 1 := by
      have : β c = 1 := β.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (interior_subset hc).1.1, abs_of_nonpos (by linarith)]
        exact ⟨by linarith [(interior_subset hc).1.2], by linarith⟩)
      simp [w, indicator_of_mem (interior_subset hc), this]
    have hvy : ‖v y‖ ≤ |K| * Real.exp (-k * (2 * T - 4)) * ‖w c‖ := by
      rcases isEmpty_or_nonempty (Fin d) with hd | hd
      · simp [Subsingleton.elim (v y) 0, Subsingleton.elim (w c) 0]
      rw [hw1, pi_norm_const, norm_one, mul_one]
      refine (hK y (interior_subset hyi)).1.trans (mul_le_mul (le_abs_self _)
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _))
      rw [hy2, abs_of_nonneg (by linarith)]
      nlinarith
    rw [hy0, norm_smul, norm_smul, norm_smul, norm_smul]
    have n₁ := norm_scaleBy_apply_le (conj (cornerDerivative c))⁻¹
      ((hA₂ y hyi).trans (le_abs_self a)) (v y)
    rw [scaleBy_mulI_apply, norm_smul] at n₁
    rw [scaleBy_mulI_apply, norm_smul]
    calc _ ≤ ‖scaleRatio x‖ * (‖Real.smoothTransition (-1 - c.2) * triangleWeight x‖ *
          (M * (‖(conj (cornerDerivative c))⁻¹‖ *
            (|K| * Real.exp (-k * (2 * T - 4)) * ‖w c‖)))) := by
          gcongr
          exact n₁.trans (by gcongr)
      _ = _ := by ring

/-- **A right-hand side of the strip is almost carried by the patching**, if the vector of the
triangle almost is the inserted one. -/
theorem norm_corner_strip_vector_le {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a C T : ℝ}
    (hA : IsBoundedLead A a) (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) (hT : 10 ≤ T)
    (hC0 : 0 ≤ C) (hC : ‖(cornerExtensionValue hA : StripE d →L[ℝ] TriangleE d)‖ ≤ C ∧
      ‖(cornerRestrictionValue hA : TriangleE d →L[ℝ] StripE d)‖ ≤ C)
    {e u : StripE d} {f : TriangleE d} {η b : ℝ}
    (hue : ∀ᵐ y ∂puncturedMeasure (∅ : Finset ℝ), T / 4 < |y.2| → u y = e y) (hu : ‖u‖ ≤ b)
    (hf : ‖f - cornerExtensionValue hA
      (shiftValue (isShiftCut_strip (isCutoff_corner T).1 (sideShift (-1) T)) e)‖ ≤ η) :
    ‖shiftValue (isShiftCut_strip (isCutoff_cornerPart_back T (sideShift (-1) T))
        (-sideShift (-1) T)) (cornerRestrictionValue hA f) - e‖ ≤ C * η + 2 * b ∧
      ‖f - cornerPieceValue hA (isShiftCut_strip (isCutoff_corner T).2.1 0) f‖ ≤
        (1 + C * C) * η + C * (2 * b) := by
  obtain ⟨hzero, -, -, -, -, -, hins⟩ := corner_cuts hT
  set τ := sideShift (-1) T with hτ
  have hτ2 : τ = -(2 * T) := by simp [hτ, sideShift]
  set hin := isShiftCut_strip (isCutoff_corner T).1 τ
  set hout := isShiftCut_strip (isCutoff_cornerPart_back T τ) (-τ)
  set hpart := isShiftCut_strip (isCutoff_corner T).2.1 (0 : ℝ)
  have n₁ : ∀ {χ : ℝ → ℝ} {σ : ℝ} (h : IsShiftCut (∅ : Finset ℝ) ∅ χ σ) (g : StripE d),
      ‖shiftValue h g‖ ≤ ‖g‖ := fun h g =>
    (ContinuousLinearMap.le_of_opNorm_le _
      ((norm_shiftTargets_le h).trans_eq (by norm_num)) g).trans_eq (one_mul _)
  have hdeep : ∀ t, t < -(3 * T / 2) → sideCut (-1) T T true t = 1 ∧
      sidePart (-1) T T true t = 1 := fun t ht => by
    obtain ⟨-, h₂, -, h₄⟩ :=
      side_of_gt (σ := -1) (U := T) (T := T) (by linarith) (t := t) (by simp; linarith)
    exact ⟨h₂, h₄⟩
  have hone : GLUA.IsCutoff fun _ : ℝ => (1 : ℝ) :=
    ⟨contDiff_const, fun _ => by simp, ⟨0, fun _ => by simp⟩⟩
  set η' := f - cornerExtensionValue hA (shiftValue hin e)
  have hη' : ‖η'‖ ≤ η := hf
  constructor
  · have hback : isShiftCut_strip (isCutoff_cornerPart_back T τ) 0 =
        isShiftCut_strip (isCutoff_cornerPart_back T τ) 0 := rfl
    have hid : shiftValue hout (cornerRestrictionValue hA (cornerExtensionValue hA
        (shiftValue hin e))) =
          shiftValue (isShiftCut_strip (isCutoff_cornerPart_back T τ) 0) e := by
      rw [shift_cornerRestrictionValue_cornerExtensionValue hA hsq hout
        (fun t ht => (hzero _ (by linarith)).2.1), shiftValue_comp]
      · exact fun t => by rw [sub_neg_eq_add, mul_comm]; exact (hins _).symm
      · exact (add_neg_cancel τ).symm
    have h1 : ‖shiftValue (isShiftCut_strip (isCutoff_cornerPart_back T τ) 0) e - e‖ ≤
        2 * ‖u‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub
          (shiftValue (isShiftCut_strip (isCutoff_cornerPart_back T τ) 0) e)
          e, coeFn_shiftValue_empty (isShiftCut_strip (isCutoff_cornerPart_back T τ) 0) e, hue]
        with y e₁ e₂ e₃
      rw [e₁, Pi.sub_apply, e₂, show moveTime 0 y = y by simp [moveTime]]
      by_cases hy : |y.2| ≤ T / 4
      · rw [(hdeep _ (by linarith [(abs_le.1 hy).2])).2, one_smul, sub_self, norm_zero]
        positivity
      · rw [e₃ (not_le.1 hy), show ∀ r : ℝ, r • e y - e y = (r - 1) • e y from fun r => by
          rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
        rw [abs_one]
        linarith [(isCutoff_corner T).2.1.abs_le_one (y.2 + τ)]
    rw [show f = η' + cornerExtensionValue hA (shiftValue hin e) by simp [η'], map_add, map_add,
      hid, add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add ((n₁ _ _).trans
      ((ContinuousLinearMap.le_of_opNorm_le _ hC.2 _).trans (mul_le_mul_of_nonneg_left hη' hC0)))
      (h1.trans (by linarith)))
  · have hid : cornerPieceValue hA hpart (cornerExtensionValue hA (shiftValue hin e)) =
        cornerExtensionValue hA (shiftValue (isShiftCut_strip (isCutoff_corner T).2.1 τ) e) := by
      show cornerExtensionValue hA (shiftValue hpart (cornerRestrictionValue hA
        (cornerExtensionValue hA (shiftValue hin e)))) = _
      rw [shift_cornerRestrictionValue_cornerExtensionValue hA hsq hpart
        (fun t ht => (hzero t (by linarith)).2.1), shiftValue_comp]
      · exact fun t => by rw [sub_zero, mul_comm]; exact (hins _).symm
      · exact (add_zero τ).symm
    have h2 : ‖shiftValue hin e - shiftValue (isShiftCut_strip (isCutoff_corner T).2.1 τ) e‖ ≤
        2 * ‖u‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (n₁ (isShiftCut_strip hone τ) u) zero_le_two)
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (shiftValue hin e)
          (shiftValue (isShiftCut_strip (isCutoff_corner T).2.1 τ) e),
        coeFn_shiftValue_empty hin e,
        coeFn_shiftValue_empty (isShiftCut_strip (isCutoff_corner T).2.1 τ) e,
        coeFn_shiftValue_empty (isShiftCut_strip hone τ) u, ae_moveTime hue ∅ τ]
        with y e₁ e₂ e₃ e₄ e₅
      rw [e₁, Pi.sub_apply, e₂, e₃, e₄, one_smul, ← sub_smul]
      by_cases hy : |(moveTime τ y).2| ≤ T / 4
      · have h := (abs_le.1 hy).2
        simp only [moveTime, hτ2] at h
        obtain ⟨h₁, h₂⟩ := hdeep y.2 (by linarith)
        rw [h₁, h₂, sub_self, zero_smul, norm_zero]
        positivity
      · rw [e₅ (not_le.1 hy), norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
        linarith [(isCutoff_corner T).1.abs_le_one y.2, (isCutoff_corner T).2.1.abs_le_one y.2]
    rw [show f = η' + cornerExtensionValue hA (shiftValue hin e) by simp [η'], map_add, hid,
      show ∀ p q r s : TriangleE d, p + q - (r + s) = (p - r) + (q - s) from fun p q r s => by abel,
      ← map_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have : ‖cornerPieceValue hA hpart η'‖ ≤ C * (C * ‖η'‖) :=
        (ContinuousLinearMap.le_of_opNorm_le _ hC.1 _).trans (mul_le_mul_of_nonneg_left
          ((n₁ (isShiftCut_strip (isCutoff_corner T).2.1 0) _).trans
            (ContinuousLinearMap.le_of_opNorm_le _ hC.2 _)) hC0)
      refine (norm_sub_le _ _).trans ?_
      nlinarith [mul_nonneg hC0 hC0]
    · exact (ContinuousLinearMap.le_of_opNorm_le _ hC.1 _).trans
        (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hC0)

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The borders of the strip stay** under the patching at the middle corner of lead fields
with one bound that are the field of the strip there. -/
theorem isLifting_cornerPatching_strip
    {A : ℝ → ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A₂ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ τ ∈ Icc (0 : ℝ) 1, IsBoundedLead (A T τ) a ∧
      (∀ x ∈ interior strip, ∀ w, A T τ x (A T τ x w) = -w) ∧
      (∀ q ∈ interior strip, ‖A₂ τ q‖ ≤ a) ∧
      ∀ x ∈ interior strip, (cornerCoordinate x).2 ≤ -T / 2 →
        A T τ x = A₂ τ (stripPointAtCorner T x))
    (hc : IsSupContinuous A₂ (Icc 0 1))
    (hm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ v ∈ stripTargets d, ∀ T,
      cornerVector (A₂ τ) T v ∈ triangleTargets d) :
    Patching.IsLifting (fun T τ => cornerPatching (A T τ) T) (stripSpaces d) (triangleSpaces d)
      (fun T τ => cornerVector (A₂ τ) T) cornerPull := by
  classical
  intro m n ψ Q hψ hQ
  choose x l hx hQl using hQ
  set ℓ : Fin n → StripW d →L[ℝ] ℝ := fun i =>
    (evalForm two_lt_four four_ne_top ⟨x i, hx i⟩ (l i)).comp
      (stripEquiv (d := d) (p := 4)).toContinuousLinearMap
  have hrep : ∀ i η, ℓ i η = l i (rep η (x i)) := fun i η =>
    congrArg (l i) (rep_eq_rep_stripEquiv η (hx i)).symm
  refine ⟨ℓ, fun i u => by rw [congrFun (hQl i), hrep, rep_stripSpaces_emb], fun δ hδ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_cornerValue_le d 4 a
  set η := δ / (2 * (1 + C + C * C))
  have hη : 0 < η := by positivity
  set b := δ / (4 * (1 + C))
  have hb : 0 < b := by positivity
  choose L hL using fun j => exists_norm_cornerVector_sub_le (hψ j) a hη
  choose r hr0 hr using fun j => exists_norm_stripTail_le (d := d) (p := 4) four_ne_top
    ((stripSpaces d).tgt ⟨ψ j, hψ j⟩) hb
  filter_upwards [hA, eventually_ge_atTop 10, eventually_all.2 fun j => eventually_ge_atTop (L j),
    eventually_all.2 fun j => eventually_ge_atTop (4 * r j),
    eventually_all.2 fun i => eventually_gt_atTop (4 * |(x i).2|)] with T hAT hT hTL hTr hTx
  set z : Fin n → ℝ × ℝ := fun i => cornerPoint ((x i).1, (x i).2 - 2 * T)
  have hqs : ∀ i, ((x i).1, (x i).2 - 2 * T) ∈ strip := fun i => ⟨(hx i).1, mem_univ _⟩
  have hq2 : ∀ i, (x i).2 - 2 * T < -(3 * T / 2) := fun i => by
    linarith [le_abs_self (x i).2, hTx i]
  have hform := fun i => cornerPull_form (T := T) (hx i)
    (by linarith [hq2 i]) (l i)
  refine ⟨fun i => (l i).comp (triangleEval two_lt_four four_ne_top (z i)),
    fun τ j => if h : cornerVector (A₂ τ) T (ψ j) ∈ triangleTargetSubmodule d then
      (triangleSpaces d).tgt ⟨_, h⟩ else 0,
    continuousOn_pi.2 fun j => continuousOn_tgt_cornerVector hc (hψ j)
      (fun τ hτ => hm τ hτ _ (hψ j) T) fun τ hτ h => dif_pos h,
    fun τ hτ => ⟨?_, fun j h => dif_pos h⟩⟩
  obtain ⟨hAb, hsq, hA₂, hag⟩ := hAT τ hτ
  obtain ⟨hzero, -, -, -, hdeep, -, -⟩ := corner_cuts hT
  rw [cornerPatching_eq hAb hsq hT]
  have hvec := fun j => hL j T (hTL j) _ _ hAb hA₂ hag (hm τ hτ _ (hψ j) T)
  have hcut : ∀ i, sideCut (-1) T T true ((x i).2 - 2 * T) = 1 ∧
      sidePart (-1) T T true ((x i).2 - 2 * T) = 1 ∧ cornerOff T ((x i).2 - 2 * T) = 1 :=
    fun i => by
    obtain ⟨h₁, h₂⟩ := hdeep _ (show (x i).2 - 2 * T < -3 * T / 2 by linarith [hq2 i])
    exact ⟨(side_of_gt (σ := -1) (U := T) (T := T) (by linarith)
      (by simp; linarith [hq2 i])).2.1, h₂, h₁⟩
  refine ⟨hψ, fun j => hm τ hτ _ (hψ j) T, fun i => ?_, fun i u => ?_,
    ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i ξ => ?_, fun i w => ?_, fun i w => ?_⟩⟩
  · simpa only [congrFun (hQl i)] using (hform i).1
  · rw [congrFun (hQl i)]
    exact (hform i).2 u
  · exact (hvec j).trans (div_le_self hδ.le (by nlinarith))
  · obtain ⟨u, hu, hue⟩ := hr j (T / 4) (by linarith [hTr j])
    refine ((norm_corner_strip_vector_le hAb hsq hT hC0 (hC _ hAb) hue hu (hvec j)).1).trans ?_
    simp only [η, b]
    field_simp
    nlinarith
  · obtain ⟨u, hu, hue⟩ := hr j (T / 4) (by linarith [hTr j])
    refine ((norm_corner_strip_vector_le hAb hsq hT hC0 (hC _ hAb) hue hu (hvec j)).2).trans ?_
    simp only [η, b]
    field_simp
    nlinarith
  · simp only [ContinuousLinearMap.comp_apply, triangleEval_apply, cornerPatchingOn, z]
    rw [rep_cornerExtension (ae_shiftSections_eq_zero _ (fun t ht => (hzero t ht).1) ξ) (hqs i)
      (show (x i).2 - 2 * T < -4 by linarith [hq2 i]),
      rep_shiftSections _ ξ ⟨hqs i, by simp⟩, (hcut i).1, one_smul, hrep]
    simp [moveTime, sideShift]
  · simp only [ContinuousLinearMap.comp_apply, cornerPatchingOn, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, sub_eq_zero, triangleEval_apply, z]
    show _ = l i (rep (cornerExtension d 4 (shiftSections _ (cornerRestriction d 4 w))) _)
    rw [rep_cornerExtension (ae_shiftSections_eq_zero _ (fun t ht => (hzero t ht).2.2) _) (hqs i)
      (show (x i).2 - 2 * T < -4 by linarith [hq2 i]),
      rep_shiftSections _ _ ⟨hqs i, by simp⟩, (hcut i).2.2, one_smul,
      show moveTime 0 ((x i).1, (x i).2 - 2 * T) = ((x i).1, (x i).2 - 2 * T) by simp [moveTime],
      rep_cornerRestriction w (hqs i) (show (x i).2 - 2 * T < -4 by linarith [hq2 i])]
  · simp only [ContinuousLinearMap.comp_apply, triangleEval_apply, cornerPatchingOn, z]
    rw [hrep, rep_shiftSections _ _ ⟨hx i, by simp⟩]
    simp only [sideShift, moveTime, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, neg_neg, ← sub_eq_add_neg, (hcut i).2.1, one_smul]
    rw [rep_cornerRestriction w (hqs i) (show (x i).2 - 2 * T < -4 by linarith [hq2 i])]

end FarFloer.Signs

end
