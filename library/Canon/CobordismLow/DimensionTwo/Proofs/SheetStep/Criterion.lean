import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.Fold

/-!
# Framed critical points on a sheet of vertically critical points

Let a family of functions of `(X, y)` have nonzero second derivative along `y` and let the sheet
be the curve on which the derivative along `y` vanishes.  Its slope along the sheet is the
derivative in `X` of the restriction, and a label gives its value on the vector `(1, η')` of the
sheet.  A critical point on the sheet is then framed exactly when this slope with this label is
valid there and, where the second derivative along `y` is negative, the label on `(0, 1)` is not
zero.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.planeJet`: the jet of a family at a point, in its coordinates.
* `CobordismLow.DimensionTwo.Framed.sheetLabel`: the label on the vector of the sheet.

## Main results

* `CobordismLow.DimensionTwo.Framed.isFramed_planeJet_iff`: the criterion.
-/

open Canon.Bordism Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {P : Type}

/-- The jet of a family at a point, in the coordinates of the fibre, with a slope and a label. -/
def planeJet (G : (ℝ × ℝ) × P → ℝ) (slope : ℝ × ℝ →L[ℝ] ℝ) (lab : ℝ × ℝ) (q : (ℝ × ℝ) × P) :
    CriticalJet :=
  (fibreDeriv (fibreDeriv G) q, fibreDeriv (fibreDeriv (fibreDeriv G)) q, slope, lab)

/-- The value of a covector on the vector of the sheet. -/
def sheetLabel (G : (ℝ × ℝ) × P → ℝ) (lab : ℝ × ℝ) (q : (ℝ × ℝ) × P) : ℝ :=
  lab.1 + (IsFoldFamily.foldVector G q).2 * lab.2

/-- For data with a nonzero Hessian on the second vector, in terms of the ratios of the
determinant and of the normal label to it: framed is a sign of the label on that vector together
with a good jet. -/
theorem CriticalData.isFramed_iff_isGoodJet (J : CriticalData) (ha : J.hessVV ≠ 0) {c T e : ℝ}
    (hc : J.det = 0 → c = T) (hT : J.cubic J.normalVector = J.hessVV ^ 3 * T)
    (he : J.normalLabel = J.hessVV * e) :
    J.IsFramed ↔
      (J.hessVV < 0 → J.label.2 ≠ 0) ∧ IsGoodJet 0 (J.det / J.hessVV) c e := by
  have hLP : J.hessVV * e * J.cubic J.normalVector = J.hessVV ^ 4 * (e * T) := by
    rw [hT]
    ring
  have h4 : 0 < J.hessVV ^ 4 := by positivity
  simp only [CriticalData.IsFramed, CriticalData.IsMinimum, CriticalData.IsSaddle,
    CriticalData.IsMaximum, CriticalData.IsBirthZeroOne, CriticalData.IsBirthOneTwo, IsGoodJet,
    ne_eq, not_true, false_or, hLP, mul_pos_iff_of_pos_left h4, he, mul_eq_zero, ha]
  have hne : ∀ {x y : ℝ}, 0 < x * y → x ≠ 0 := fun h ↦ left_ne_zero_of_mul h.ne'
  rcases lt_trichotomy J.det 0 with hd | hd | hd <;> rcases lt_or_gt_of_ne ha with ha' | ha'
  · simp [hd, hd.ne, hd.not_gt, ha', ha'.le, ha'.not_gt, div_pos_of_neg_of_neg hd ha']
  · have h₁ := div_neg_of_neg_of_pos hd ha'
    simp only [hd, hd.ne, hd.not_gt, ha', ha'.not_gt, ha'.not_ge, h₁, h₁.not_gt, false_and,
      and_false, true_and, false_or, or_false, IsEmpty.forall_iff]
    exact ⟨.inl, fun h ↦ h.elim id hne⟩
  · simp [hd, ha', ha'.le, ha'.not_gt, hc hd]
  · simp [hd, ha', ha'.not_gt, ha'.not_ge, hc hd]
  · have h₁ := div_neg_of_pos_of_neg hd ha'
    simp only [hd, hd.ne', hd.not_gt, ha', ha'.le, ha'.not_gt, h₁, h₁.not_gt, false_and,
      and_false, true_and, false_or, or_false, forall_const]
    exact ⟨fun h ↦ ⟨h.1, .inl h.2⟩, fun h ↦ ⟨h.1, h.2.elim id hne⟩⟩
  · simp [hd, hd.ne', hd.not_gt, ha', ha'.not_gt, div_pos hd ha']

variable [TopologicalSpace P] {G : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} {σ : ℝ}

/-- The second derivative along the fibres in coordinates. -/
theorem fibreDeriv_fibreDeriv_apply {f : (ℝ × ℝ) × P → ℝ} {W : Set ((ℝ × ℝ) × P)} (hW : IsOpen W)
    (hf : IsSmoothAlongFibres f W) {q : (ℝ × ℝ) × P} (hq : q ∈ W) (v w : ℝ × ℝ) :
    fibreDeriv (fibreDeriv f) q v w = dirDeriv (dirDeriv f w) v q := by
  have h := ((hf.fibreDeriv hW).hasFDerivAt hq).clm_apply (hasFDerivAt_const w q.1)
  show _ = fderiv ℝ (fun z ↦ fibreDeriv f (z, q.2) w) q.1 v
  rw [h.fderiv]
  simp

/-- The third derivative along the fibres in coordinates. -/
theorem fibreDeriv_three_apply (hU : IsOpen U) (hG : IsSmoothAlongFibres G U) {q : (ℝ × ℝ) × P}
    (hq : q ∈ U) (u v w : ℝ × ℝ) :
    fibreDeriv (fibreDeriv (fibreDeriv G)) q u v w =
      dirDeriv (dirDeriv (dirDeriv G w) v) u q := by
  have h₂ : IsSmoothAlongFibres (fibreDeriv (fibreDeriv G)) U := (hG.fibreDeriv hU).fibreDeriv hU
  have h := ((h₂.hasFDerivAt hq).clm_apply (hasFDerivAt_const v q.1)).clm_apply
    (hasFDerivAt_const w q.1)
  have e : dirDeriv (dirDeriv (dirDeriv G w) v) u q =
      fderiv ℝ (fun z ↦ fibreDeriv (fibreDeriv G) (z, q.2) v w) q.1 u := by
    show fderiv ℝ (fun z ↦ dirDeriv (dirDeriv G w) v (z, q.2)) q.1 u = _
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) u
    exact eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun z hz ↦
      (fibreDeriv_fibreDeriv_apply hU hG hz v w).symm
  rw [e, h.fderiv]
  simp

/-- **The criterion.** A critical point on a sheet is framed exactly when the slope along the
sheet with the label on its vector is valid there and, where the family is concave along `y`, the
label on `(0, 1)` is not zero. -/
theorem isFramed_planeJet_iff (h : IsFoldFamily G U σ) {X : ℝ} {p : P}
    (hz : (X, p) ∈ IsFoldFamily.lines U) (hcrit : IsFoldFamily.foldSlope G U (X, p) = 0)
    (slope : ℝ × ℝ →L[ℝ] ℝ) (lab : ℝ × ℝ) {e : ℝ → ℝ}
    (he : e X = sheetLabel G lab ((X, IsFoldFamily.foldPoint G U (X, p)), p)) :
    (ofJet (planeJet G slope lab ((X, IsFoldFamily.foldPoint G U (X, p)), p))).IsFramed ↔
      (dirDeriv (dirDeriv G (0, 1)) (0, 1) ((X, IsFoldFamily.foldPoint G U (X, p)), p) < 0 →
        lab.2 ≠ 0) ∧
      IsValidAt (fun X' ↦ IsFoldFamily.foldSlope G U (X', p)) e X := by
  set q : (ℝ × ℝ) × P := ((X, IsFoldFamily.foldPoint G U (X, p)), p) with hqdef
  have hq : q ∈ U := (h.foldPoint_spec hz).1
  have hne := h.dirDeriv_ne_zero hq
  have hU := h.isOpen
  have hG := h.smooth
  set J := ofJet (planeJet G slope lab q) with hJ
  have hVV : J.hessVV = dirDeriv (dirDeriv G (0, 1)) (0, 1) q :=
    fibreDeriv_fibreDeriv_apply hU hG hq _ _
  have hXV : J.hessXV = dirDeriv (dirDeriv G (0, 1)) (1, 0) q :=
    fibreDeriv_fibreDeriv_apply hU hG hq _ _
  have hXX : J.hessXX = dirDeriv (dirDeriv G (1, 0)) (1, 0) q :=
    fibreDeriv_fibreDeriv_apply hU hG hq _ _
  have hlin : IsOpen (IsFoldFamily.lines U) := h.isSmoothAlongFibres_foldPoint.1
  have hd₁ : deriv (fun X' ↦ IsFoldFamily.foldSlope G U (X', p)) =ᶠ[𝓝 X]
      fun X' ↦ IsFoldFamily.foldCurvature G ((X', IsFoldFamily.foldPoint G U (X', p)), p) :=
    ((hlin.preimage (Continuous.prodMk_left p)).eventually_mem hz).mono fun X' hX' ↦
      (h.hasDerivAt_foldSlope hX').deriv
  have hdet : J.det / J.hessVV = IsFoldFamily.foldCurvature G q := by
    rw [CriticalData.det, hVV, hXX, hXV, IsFoldFamily.foldCurvature, mul_comm]
  have hwu : J.normalVector = J.hessVV • IsFoldFamily.foldVector G q := by
    rw [CriticalData.normalVector, IsFoldFamily.foldVector, hVV, hXV, Prod.smul_mk, smul_eq_mul,
      smul_eq_mul, mul_one, mul_neg, mul_div_cancel₀ _ hne]
  -- the third derivative on the vector of the sheet
  obtain ⟨w, hw⟩ : ∃ w, w = IsFoldFamily.foldVector G q := ⟨_, rfl⟩
  let T := planeJet G slope lab q
  have hT₃ : J.cubic J.normalVector = J.hessVV ^ 3 * T.2.1 w w w := by
    show T.2.1 _ _ _ = _
    simp only [hwu, ← hw, map_smul, smul_apply, smul_eq_mul]
    ring
  have hsymm : dirDeriv (dirDeriv (dirDeriv G (1, 0)) (0, 1)) w q =
      dirDeriv (dirDeriv (dirDeriv G (0, 1)) (1, 0)) w q := by
    show fderiv ℝ (fun z ↦ dirDeriv (dirDeriv G (1, 0)) (0, 1) (z, q.2)) q.1 w =
      fderiv ℝ (fun z ↦ dirDeriv (dirDeriv G (0, 1)) (1, 0) (z, q.2)) q.1 w
    refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) w
    exact eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun z hz' ↦
      dirDeriv_comm hU hG hz' _ _
  have hexp : T.2.1 w w w =
      dirDeriv (dirDeriv (dirDeriv G (1, 0)) (1, 0)) w q +
        2 * w.2 * dirDeriv (dirDeriv (dirDeriv G (0, 1)) (1, 0)) w q +
        w.2 ^ 2 * dirDeriv (dirDeriv (dirDeriv G (0, 1)) (0, 1)) w q := by
    have e₂ : w = (1, 0) + w.2 • (0, 1) := by
      rw [hw, IsFoldFamily.foldVector]
      simp
    show fibreDeriv (fibreDeriv (fibreDeriv G)) q w w w = _
    conv_lhs => arg 2; rw [e₂]
    rw [map_add, map_smul]
    conv_lhs => arg 1; arg 1; arg 2; rw [e₂]
    conv_lhs => arg 2; arg 2; arg 1; arg 2; rw [e₂]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      fibreDeriv_three_apply hU hG hq, hsymm]
    ring
  rw [CriticalData.isFramed_iff_isGoodJet J (hVV ▸ hne) (T := T.2.1 w w w) (e := e X)
    (c := deriv (deriv fun X' ↦ IsFoldFamily.foldSlope G U (X', p)) X) ?_ hT₃ ?_]
  · unfold IsValidAt
    rw [hd₁.eq_of_nhds, hdet, hVV]
    beta_reduce
    rw [hcrit]
    rfl
  · intro hd
    have h0 : IsFoldFamily.foldCurvature G q = 0 := by rw [← hdet, hd, zero_div]
    rw [hd₁.deriv_eq, (h.hasDerivAt_foldCurvature hz h0).deriv, hexp, hw]
  · rw [CriticalData.normalLabel, he, sheetLabel, IsFoldFamily.foldVector, hVV, hXV]
    show dirDeriv (dirDeriv G (0, 1)) (0, 1) q * lab.1 - _ * lab.2 = _
    field_simp
    ring

end CobordismLow.DimensionTwo.Framed
