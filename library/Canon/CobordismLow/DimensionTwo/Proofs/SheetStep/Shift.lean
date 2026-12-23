import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Criterion
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.FibreDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Shifting a family along a sheet

Let `δ` be a function of `(X, p)` and `χ` a cut-off in `y`, one where the sheet is and zero at
the edges of a rectangle.  Adding `δ χ` changes the value, the first derivatives and the second
derivative along `y` by as much as `δ` and its derivative in `X`.  For small `δ` the vertically
critical points in the rectangle stay on the sheet, and there the slope along the sheet gains the
derivative of `δ`.

## Main definitions

* `CobordismLow.DimensionTwo.sheetShift`: the function `δ χ`.

## Main results

* `CobordismLow.DimensionTwo.exists_sheetShift_bound`: the size of the change.
* `CobordismLow.DimensionTwo.exists_eq_foldPoint_of_sheetShift`: vertically critical points.
* `CobordismLow.DimensionTwo.isFramed_sheetShift_iff`,
  `CobordismLow.DimensionTwo.isFramed_sheetShift_of_isValidAt`: critical points after the shift.
-/

open Canon.Bordism Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [TopologicalSpace P] {G : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} {σ : ℝ}
  {δ : ℝ × P → ℝ} (χ : ContDiffBump (0 : ℝ))

/-- A function of the position and the parameter, cut off along the lines. -/
def sheetShift (δ : ℝ × P → ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  δ (q.1.1, q.2) * χ q.1.2

/-- The shift is smooth along the fibres. -/
theorem isSmoothAlongFibres_sheetShift (hδ : IsSmoothAlongFibres δ univ) :
    IsSmoothAlongFibres (sheetShift χ δ) univ :=
  IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop)
    (((hδ.comp_right isOpen_univ (ContinuousLinearMap.fst ℝ ℝ ℝ)).mono fun _ _ ↦ trivial).prodMk
      (IsSmoothAlongFibres.of_contDiff (g := fun e : ℝ × ℝ ↦ χ e.2)
        (χ.contDiff.comp contDiff_snd))) isOpen_univ

/-- The derivatives of the shift. -/
theorem fibreDeriv_sheetShift_apply (hδ : IsSmoothAlongFibres δ univ) (q : (ℝ × ℝ) × P) (a b : ℝ) :
    fibreDeriv (sheetShift χ δ) q (a, b) =
      a * (fibreDeriv δ (q.1.1, q.2) 1 * χ q.1.2) + b * (δ (q.1.1, q.2) * deriv χ q.1.2) := by
  have h₁ : HasFDerivAt (fun e : ℝ × ℝ ↦ δ (e.1, q.2))
      ((fibreDeriv δ (q.1.1, q.2)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) q.1 :=
    HasFDerivAt.comp (g := fun X ↦ δ (X, q.2)) q.1 (hδ.hasFDerivAt (q := (q.1.1, q.2)) trivial)
      hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun e : ℝ × ℝ ↦ χ e.2)
      ((fderiv ℝ χ q.1.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q.1 :=
    ((χ.contDiff (n := 1)).differentiable one_ne_zero q.1.2).hasFDerivAt.comp q.1 hasFDerivAt_snd
  show fderiv ℝ (fun e : ℝ × ℝ ↦ δ (e.1, q.2) * χ e.2) q.1 (a, b) = _
  have e₁ : fibreDeriv δ (q.1.1, q.2) a = a * fibreDeriv δ (q.1.1, q.2) 1 := by
    conv_lhs => rw [show a = a • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  have e₂ : fderiv ℝ χ q.1.2 b = b * deriv χ q.1.2 := by
    rw [← fderiv_apply_one_eq_deriv]
    conv_lhs => rw [show b = b • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  rw [(h₁.fun_mul h₂).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, e₁, e₂]
  ring

/-- The derivatives of the shift of size at most `ε`, with the second one along the lines, are at
most a constant times `ε`. -/
theorem exists_sheetShift_bound :
    ∃ C, 0 ≤ C ∧ ∀ {δ : ℝ × P → ℝ}, IsSmoothAlongFibres δ univ → ∀ {ε : ℝ},
      (∀ z, |δ z| ≤ ε ∧ |fibreDeriv δ z 1| ≤ ε) → ∀ q,
        |sheetShift χ δ q| ≤ ε ∧ ‖fibreDeriv (sheetShift χ δ) q‖ ≤ C * ε ∧
          |dirDeriv (dirDeriv (sheetShift χ δ) (0, 1)) (0, 1) q| ≤ C * ε := by
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hχ₁ : HasCompactSupport (deriv χ) := χ.hasCompactSupport.deriv
  obtain ⟨C₁, hC₁⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hχ₁
  obtain ⟨C₂, hC₂⟩ := (((contDiff_succ_iff_deriv.1 (hχ.of_le (m := 1 + 1) (by norm_num))).2.2
    ).continuous_deriv le_rfl).bounded_above_of_compact_support hχ₁.deriv
  simp only [Real.norm_eq_abs] at hC₁ hC₂
  have h₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have h₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  refine ⟨1 + C₁ + C₂, by positivity, fun {δ} hδ {ε} hε q ↦ ?_⟩
  obtain ⟨hd₀, hd₁⟩ := hε (q.1.1, q.2)
  have hε₀ : 0 ≤ ε := (abs_nonneg _).trans hd₀
  have hχa : |χ q.1.2| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg' q.1.2], χ.le_one⟩
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_, ?_⟩
  · rw [sheetShift, abs_mul]
    simpa using mul_le_mul hd₀ hχa (abs_nonneg _) hε₀
  · obtain ⟨a, b⟩ := v
    rw [Real.norm_eq_abs, fibreDeriv_sheetShift_apply χ hδ]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have ha : |a| ≤ ‖((a, b) : ℝ × ℝ)‖ := norm_fst_le ((a, b) : ℝ × ℝ)
    have hb : |b| ≤ ‖((a, b) : ℝ × ℝ)‖ := norm_snd_le ((a, b) : ℝ × ℝ)
    have k₁ := mul_le_mul hd₁ hχa (abs_nonneg _) hε₀
    have k₂ := mul_le_mul hd₀ (hC₁ q.1.2) (abs_nonneg _) hε₀
    refine (add_le_add (mul_le_mul ha k₁ (by positivity) (norm_nonneg _))
      (mul_le_mul hb k₂ (by positivity) (norm_nonneg _))).trans ?_
    nlinarith [mul_nonneg (mul_nonneg h₂ hε₀) (norm_nonneg ((a, b) : ℝ × ℝ))]
  · have he : dirDeriv (sheetShift χ δ) (0, 1) = fun q ↦ δ (q.1.1, q.2) * deriv χ q.1.2 :=
      funext fun q ↦ by simp [dirDeriv, fibreDeriv_sheetShift_apply χ hδ]
    have hd : HasDerivAt (fun y ↦ dirDeriv (sheetShift χ δ) (0, 1) ((q.1.1, y), q.2))
        (δ (q.1.1, q.2) * deriv (deriv χ) q.1.2) q.1.2 := by
      simp only [he]
      exact ((contDiff_succ_iff_deriv.1 (hχ.of_le (m := 1 + 1) (by norm_num))).2.2.differentiable
        one_ne_zero q.1.2).hasDerivAt.const_mul _
    rw [(IsFoldFamily.hasDerivAt_line_snd (isSmoothAlongFibres_dirDeriv isOpen_univ
      (isSmoothAlongFibres_sheetShift χ hδ) (0, 1)) (mem_univ ((q.1.1, q.1.2), q.2))).unique hd,
      abs_mul]
    exact (mul_le_mul hd₀ (hC₂ _) (abs_nonneg _) hε₀).trans (by nlinarith)

omit [TopologicalSpace P] in
/-- Inside the inner radius the cut-off is one nearby. -/
theorem eventually_bump_eq_one {y : ℝ} (hy : |y| < χ.rIn) : (χ : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ 1 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (show y ∈ Metric.ball (0 : ℝ) χ.rIn by simpa using hy)] with y' hy'
  exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy')

/-- Inside the inner radius the shift is the function of the position. -/
theorem fibreDeriv_sheetShift_of_lt (hδ : IsSmoothAlongFibres δ univ) {q : (ℝ × ℝ) × P}
    (hq : |q.1.2| < χ.rIn) (a b : ℝ) :
    fibreDeriv (sheetShift χ δ) q (a, b) = a * fibreDeriv δ (q.1.1, q.2) 1 := by
  have h := eventually_bump_eq_one χ hq
  rw [fibreDeriv_sheetShift_apply χ hδ, h.eq_of_nhds, h.deriv_eq, deriv_const]
  ring

/-- For small shifts the vertically critical points in a compact rectangle stay on the sheet. -/
theorem exists_eq_foldPoint_of_sheetShift (h : IsFoldFamily G U σ) {Z : Set (ℝ × P)}
    (hZ : IsCompact Z) (hZU : ∀ z ∈ Z, ∀ y ∈ Icc (-χ.rOut) χ.rOut, ((z.1, y), z.2) ∈ U)
    (hfold : ∀ z ∈ Z, |IsFoldFamily.foldPoint G U z| < χ.rIn) :
    ∃ η > 0, ∀ {δ : ℝ × P → ℝ}, IsSmoothAlongFibres δ univ → (∀ z, |δ z| ≤ η) →
      ∀ z ∈ Z, ∀ y ∈ Icc (-χ.rOut) χ.rOut,
        dirDeriv (G + sheetShift χ δ) (0, 1) ((z.1, y), z.2) = 0 →
          y = IsFoldFamily.foldPoint G U z := by
  have hy := isSmoothAlongFibres_dirDeriv h.isOpen h.smooth (0, 1)
  let j : (ℝ × P) × ℝ → (ℝ × ℝ) × P := fun w ↦ ((w.1.1, w.2), w.1.2)
  let M : Set ((ℝ × P) × ℝ) :=
    (Z ×ˢ Icc (-χ.rOut) χ.rOut) ∩ {w | χ.rIn ≤ |w.2|}
  have hM : IsCompact M :=
    (hZ.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  have hpos : ∀ w ∈ M, 0 < |dirDeriv G (0, 1) (j w)| := fun w hw ↦ abs_pos.2 fun h0 ↦ by
    have e := h.eq_foldPoint (hZU _ hw.1.1 _ hw.1.2) h0
    have := hfold _ hw.1.1
    rw [← e] at this
    exact absurd hw.2 this.not_ge
  have hc : ContinuousOn (fun w ↦ |dirDeriv G (0, 1) (j w)|) M :=
    (hy.continuousOn.comp (by fun_prop) fun w hw ↦ hZU _ hw.1.1 _ hw.1.2).abs
  obtain ⟨m, hm, hmle⟩ := hM.exists_forall_le' hc (a := 0) hpos
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  simp only [Real.norm_eq_abs] at hC
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨m / (C + 1), by positivity, fun {δ} hδ hb z hz y hy' h0 ↦ ?_⟩
  rw [dirDeriv, IsSmoothAlongFibres.fibreDeriv_add_apply (U := U) h.smooth
    ((isSmoothAlongFibres_sheetShift χ hδ).mono (subset_univ _)) (hZU z hz y hy')] at h0
  rcases lt_or_ge |y| χ.rIn with hlt | hge
  · rw [fibreDeriv_sheetShift_of_lt χ hδ hlt, zero_mul, add_zero] at h0
    exact h.eq_foldPoint (hZU z hz y hy') h0
  · exfalso
    rw [fibreDeriv_sheetShift_apply χ hδ, zero_mul, zero_add, one_mul, add_eq_zero_iff_eq_neg] at h0
    have hle := hmle (z, y) ⟨⟨hz, hy'⟩, hge⟩
    have he : |dirDeriv G (0, 1) (j (z, y))| = |δ z * deriv χ y| :=
      (congrArg abs h0).trans (abs_neg _)
    rw [he, abs_mul] at hle
    have h' := hle.trans (mul_le_mul (hb z) (hC y) (abs_nonneg _) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h'
    nlinarith

/-- **Critical points after a shift.** Where the sheet is inside the inner radius the slope along
it gains the derivative of the shift, and with the label changed by `c` on the first vector a
critical point is framed exactly when the new slope is valid with the new label and, where the
family is concave along `y`, the label on the second vector is not zero. -/
theorem isFramed_sheetShift_iff (h : IsFoldFamily G U σ) (hδ : IsSmoothAlongFibres δ univ)
    (lab : (ℝ × ℝ) × P → ℝ × ℝ) (c : ℝ × P → ℝ) {X : ℝ} {p : P}
    (hz : (X, p) ∈ IsFoldFamily.lines U) (hfold : |IsFoldFamily.foldPoint G U (X, p)| < χ.rIn)
    (slope : ℝ × ℝ →L[ℝ] ℝ) :
    (dirDeriv (G + sheetShift χ δ) (1, 0) ((X, IsFoldFamily.foldPoint G U (X, p)), p) =
      IsFoldFamily.foldSlope G U (X, p) + fibreDeriv δ (X, p) 1) ∧
    dirDeriv (G + sheetShift χ δ) (0, 1) ((X, IsFoldFamily.foldPoint G U (X, p)), p) = 0 ∧
    (IsFoldFamily.foldSlope G U (X, p) + fibreDeriv δ (X, p) 1 = 0 →
      ((Framed.ofJet (Framed.planeJet (G + sheetShift χ δ) slope
          (lab ((X, IsFoldFamily.foldPoint G U (X, p)), p) + (c (X, p), 0))
          ((X, IsFoldFamily.foldPoint G U (X, p)), p))).IsFramed ↔
        (dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, IsFoldFamily.foldPoint G U (X, p)), p) < 0 →
          (lab ((X, IsFoldFamily.foldPoint G U (X, p)), p)).2 ≠ 0) ∧
        IsValidAt (fun X' ↦ IsFoldFamily.foldSlope G U (X', p) + fibreDeriv δ (X', p) 1)
          (fun X' ↦ Framed.sheetLabel G (lab ((X', IsFoldFamily.foldPoint G U (X', p)), p))
            ((X', IsFoldFamily.foldPoint G U (X', p)), p) + c (X', p)) X)) := by
  set η := IsFoldFamily.foldPoint G U with hηdef
  have hK := isSmoothAlongFibres_sheetShift χ hδ
  obtain ⟨hlin, hη⟩ := h.isSmoothAlongFibres_foldPoint
  let L : Set (ℝ × P) := IsFoldFamily.lines U ∩ η ⁻¹' Ioo (-χ.rIn) χ.rIn
  have hL : IsOpen L := hη.continuousOn.isOpen_inter_preimage hlin isOpen_Ioo
  let U' : Set ((ℝ × ℝ) × P) := U ∩ {q | (q.1.1, q.2) ∈ L ∧ q.1.2 ∈ Ioo (-χ.rIn) χ.rIn}
  have hU' : IsOpen U' :=
    h.isOpen.inter ((hL.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))
  have hzero : ∀ q ∈ U', dirDeriv (G + sheetShift χ δ) (0, 1) q = dirDeriv G (0, 1) q ∧
      dirDeriv (G + sheetShift χ δ) (1, 0) q =
        dirDeriv G (1, 0) q + fibreDeriv δ (q.1.1, q.2) 1 :=
    fun q hq ↦ by
      have hlt : |q.1.2| < χ.rIn := abs_lt.2 hq.2.2
      simp only [dirDeriv,
        IsSmoothAlongFibres.fibreDeriv_add_apply (U := U) h.smooth (hK.mono (subset_univ _)) hq.1,
        fibreDeriv_sheetShift_of_lt χ hδ hlt, zero_mul, add_zero, one_mul, and_self]
  have hsecond : ∀ q ∈ U', ∀ v, dirDeriv (dirDeriv (G + sheetShift χ δ) (0, 1)) v q =
      dirDeriv (dirDeriv G (0, 1)) v q := fun q hq v ↦ by
    refine congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T v) (Filter.EventuallyEq.fderiv_eq ?_)
    exact eventually_of_mem ((hU'.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ (hzero _ he).1
  have hsheet : ∀ z ∈ L, ((z.1, η z), z.2) ∈ U' := fun z hz' ↦
    ⟨(h.foldPoint_spec hz'.1).1, hz', hz'.2⟩
  have h' : IsFoldFamily (G + sheetShift χ δ) U' σ :=
    { isOpen := hU'
      ordConnected := fun X' p' ↦ ⟨fun a ha b hb y hy ↦
        ⟨(h.ordConnected X' p').out ha.1 hb.1 hy, ha.2.1,
          lt_of_lt_of_le ha.2.2.1 hy.1, lt_of_le_of_lt hy.2 hb.2.2.2⟩⟩
      smooth := (h.smooth.mono inter_subset_left).add (hK.mono (subset_univ _))
      sign := h.sign
      curved := fun q hq ↦ by
        rw [hsecond q hq]
        exact h.curved q hq.1
      exists_zero := fun q hq ↦ ⟨η (q.1.1, q.2), hsheet _ hq.2.1, by
        rw [(hzero _ (hsheet _ hq.2.1)).1]
        exact (h.foldPoint_spec hq.2.1.1).2⟩ }
  have hXL : (X, p) ∈ L := ⟨hz, abs_lt.1 hfold⟩
  have heq : ∀ z ∈ L, IsFoldFamily.foldPoint (G + sheetShift χ δ) U' z = η z := fun z hz' ↦
    (h'.eq_foldPoint (hsheet z hz') (by
      rw [(hzero _ (hsheet z hz')).1]
      exact (h.foldPoint_spec hz'.1).2)).symm
  have hslope : ∀ z ∈ L, IsFoldFamily.foldSlope (G + sheetShift χ δ) U' z =
      IsFoldFamily.foldSlope G U z + fibreDeriv δ z 1 := fun z hz' ↦ by
    rw [IsFoldFamily.foldSlope, heq z hz', (hzero _ (hsheet z hz')).2]
    rfl
  refine ⟨(hzero _ (hsheet _ hXL)).2, (hzero _ (hsheet _ hXL)).1.trans (h.foldPoint_spec hz).2,
    fun hcrit ↦ ?_⟩
  have hvec : IsFoldFamily.foldVector (G + sheetShift χ δ) ((X, η (X, p)), p) =
      IsFoldFamily.foldVector G ((X, η (X, p)), p) := by
    simp only [IsFoldFamily.foldVector, hsecond _ (hsheet _ hXL)]
  have key := Framed.isFramed_planeJet_iff h' (X := X) (p := p) ⟨_, hsheet _ hXL, rfl⟩
    ((hslope _ hXL).trans hcrit) slope (lab ((X, η (X, p)), p) + (c (X, p), 0))
    (e := fun X' ↦ Framed.sheetLabel G (lab ((X', η (X', p)), p)) ((X', η (X', p)), p) + c (X', p))
    (by
      simp only [Framed.sheetLabel, heq _ hXL, hvec, Prod.fst_add, Prod.snd_add, add_zero]
      ring)
  rw [heq _ hXL, hsecond _ (hsheet _ hXL), Prod.snd_add, add_zero] at key
  rw [key]
  have hev : (fun X' ↦ IsFoldFamily.foldSlope (G + sheetShift χ δ) U' (X', p)) =ᶠ[𝓝 X]
      fun X' ↦ IsFoldFamily.foldSlope G U (X', p) + fibreDeriv δ (X', p) 1 :=
    ((hL.preimage (Continuous.prodMk_left p)).eventually_mem hXL).mono fun X' hX' ↦ hslope _ hX'
  exact and_congr_right fun _ ↦ ⟨fun hv ↦ hv.congr hev.symm rfl, fun hv ↦ hv.congr hev rfl⟩

/-- A point of the sheet inside the inner radius which becomes critical is framed with the changed
label if the new slope along the sheet is valid with the new label and, where the family is
concave along `y`, the label on the second vector is not zero. -/
theorem isFramed_sheetShift_of_isValidAt (h : IsFoldFamily G U σ) (hδ : IsSmoothAlongFibres δ univ)
    {lab : (ℝ × ℝ) × P → ℝ × ℝ} (hneg : σ = -1 → ∀ q ∈ U, (lab q).2 ≠ 0) (c : ℝ × P → ℝ)
    {X : ℝ} {p : P} (hz : (X, p) ∈ IsFoldFamily.lines U)
    (hfold : |IsFoldFamily.foldPoint G U (X, p)| < χ.rIn)
    (hcrit : fibreDeriv (G + sheetShift χ δ) ((X, IsFoldFamily.foldPoint G U (X, p)), p) = 0)
    (hv : IsValidAt (fun X' ↦ IsFoldFamily.foldSlope G U (X', p) + fibreDeriv δ (X', p) 1)
      (fun X' ↦ Framed.sheetLabel G (lab ((X', IsFoldFamily.foldPoint G U (X', p)), p))
        ((X', IsFoldFamily.foldPoint G U (X', p)), p) + c (X', p)) X)
    (slope : ℝ × ℝ →L[ℝ] ℝ) :
    (Framed.ofJet (Framed.planeJet (G + sheetShift χ δ) slope
      (lab ((X, IsFoldFamily.foldPoint G U (X, p)), p) +
        (c (X, p) * χ (IsFoldFamily.foldPoint G U (X, p)), 0))
      ((X, IsFoldFamily.foldPoint G U (X, p)), p))).IsFramed := by
  obtain ⟨hd, -, hiff⟩ := isFramed_sheetShift_iff χ h hδ lab c hz hfold slope
  have hcrit' : IsFoldFamily.foldSlope G U (X, p) + fibreDeriv δ (X, p) 1 = 0 := by
    rw [← hd, dirDeriv, hcrit]
    rfl
  rw [(eventually_bump_eq_one χ hfold).eq_of_nhds, mul_one]
  refine (hiff hcrit').2 ⟨fun hcurv ↦ hneg (h.sign.resolve_left fun hσ ↦ ?_) _
    (h.foldPoint_spec hz).1, hv⟩
  have := h.curved _ (h.foldPoint_spec hz).1
  rw [hσ, one_mul] at this
  exact this.not_gt hcurv

end CobordismLow.DimensionTwo
