import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionData
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisStandard
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineData

/-!
# Line data of models with constant data along the axis

A model with constant data along the axis has at zero the jet of a birth with the slope along the
axis.  With the framing of this birth the data in the frame at zero are line data of a star, and
their families are those of the model at the marks.  Changes between models give equal line data,
so models which agree on faces give natural line data.

## Main definitions

* `CobordismGeneral.Generation.IsAxisModel.lineJet`: the jet at zero.
* `CobordismGeneral.Generation.IsAxisLine.lineData`: the line data.

## Main results

* `CobordismGeneral.Generation.IsAxisLine.isLineData`: they are of a star.
* `CobordismGeneral.Generation.IsAxisLine.family_lineData`: the families at the marks.
* `CobordismGeneral.Generation.IsAxisLine.lineData_eq_of_change`: naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Sites (spanFold continuous_iteratedDeriv_slice)
open scoped Matrix ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

namespace IsAxisModel

variable {A : AxisModel P k m} (h : IsAxisModel p A)
include h

/-- The label at zero. -/
def lineLabel : C(P, Fin (j + 2) → Coord (j + 2)) :=
  ⟨fun s ↦ A.label (0, s),
    h.continuous_label.comp (continuous_const.prodMk continuous_id)⟩

/-- The jet at zero of the data in the frame at zero. -/
def lineJet : C(P, SymmetricJet (j + 1 + 1)) :=
  ⟨fun s ↦ ⟨birthJet ((2 : ℝ) • h.lineForms s) (h.lineRows s) (h.lineLabel s) 0
      (iteratedDeriv 3 (fun X ↦ A.profile (X, s)) 0),
      birthJet_symm fun u w ↦ by
        simp only [_root_.smul_apply, h.lineForms_apply, h.symm]⟩,
    (continuous_birthJet.comp ((h.lineForms.continuous.const_smul (2 : ℝ)).prodMk
      (h.lineRows.continuous.prodMk (h.lineLabel.continuous.prodMk (continuous_const.prodMk
        (continuous_iteratedDeriv_slice h.fold.smooth 3 continuous_const
          continuous_id)))))).subtype_mk _⟩

end IsAxisModel

namespace IsAxisLine

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (hl : IsAxisLine p A)
  (h : IsAxisBirth p Q A)
include hl h

/-- The Hessian without second derivative along the axis. -/
theorem hessian_axisDataAt_zero (X : ℝ) (s : P) :
    (A.axisDataAt p (X, s) 0).1 = (2 : ℝ) • h.lineForms s :=
  ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
    rw [h.hessian_axisDataAt, hl.form_eq, hl.frame_eq]
    simp [IsAxisModel.lineForms_apply]

/-- The lower rows are those in the frame at zero. -/
theorem lowerRows_axisDataAt (X c : ℝ) (s : P) :
    lowerRows (A.axisDataAt p (X, s) c) = h.lineRows s :=
  ContinuousLinearMap.ext fun u ↦ funext fun r ↦ by
    change fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p X, s) (frameMap (A.frame (X, s)) u)
      r.castSucc = _
    rw [hl.frame_eq, h.lineRows_apply]
    rcases eq_or_ne r (Fin.last j) with rfl | hr
    · rw [h.fibreDeriv_axisTimes_penult, h.coords_eq]
      simp [IsAxisModel.lineRate]
    · have hlt : (r : ℕ) < j := Fin.val_lt_last hr
      have hrate : fibreDeriv A.shift (X, s) 1 r = A.shift (1, s) r :=
        ((hasFDerivAt_pi'.1 (h.smooth_shift.hasFDerivAt (q := (X, s)) trivial)
          r).hasDerivAt.congr_of_eventuallyEq
            (Eventually.of_forall fun Y ↦ (hl.shift_eq Y s r hlt).symm)).unique
          (by simpa using (hasDerivAt_id X).mul_const (A.shift (1, s) r))
      rw [h.fibreDeriv_axisTimes_row _ hlt, add_comm]
      simp [Pi.single_eq_same, hrate, IsAxisModel.lineRate, hlt]

variable (hQ : ∀ J : CriticalData (j + 1 + 1),
  Q J → J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ))
include hQ

/-- The jets in the frame at zero meet the conditions along the axis. -/
theorem axisStep_jet (s : P) {X : ℝ} (hX : X ∈ A.axisSpan s) {c : ℝ}
    (hc : c ∈ uIcc 0 (A.profileSecond (X, s))) :
    (ofJet (birthJet ((2 : ℝ) • h.lineForms s) (h.lineRows s) (h.lineLabel s) c
        (iteratedDeriv 3 (fun X ↦ A.profile (X, s)) X))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (birthJet ((2 : ℝ) • h.lineForms s) (h.lineRows s) (h.lineLabel s) c
        (iteratedDeriv 3 (fun X ↦ A.profile (X, s)) X))).IsAxisSlope (p : ℕ) := by
  have hJ := (axisJet_axisStep_iff (j := (p : ℕ)) j.succ_pos
    (h.toIsAxisModel.axisDataAt_time h.coords_eq (X, s))).1 (hQ _ (h.data s X hX X hX c hc))
  rw [h.axisRestriction_axisFunc] at hJ
  change (ofJet (birthJet (A.axisDataAt p (X, s) 0).1 (lowerRows (A.axisDataAt p (X, s) 0)) _ _
      _)).IsAllowed _ ∧
    (ofJet (birthJet (A.axisDataAt p (X, s) 0).1 (lowerRows (A.axisDataAt p (X, s) 0)) _ _
      _)).IsAxisSlope _ at hJ
  rw [hl.hessian_axisDataAt_zero h, hl.lowerRows_axisDataAt h, hl.label_eq] at hJ
  exact hJ

/-- The jet at zero is a birth with the slope along the axis. -/
theorem isBirth_lineJet (s : P) :
    (ofJet (h.lineJet s).1).IsBirth (p : ℕ) ∧ (ofJet (h.lineJet s).1).IsAxisSlope (p : ℕ) := by
  refine ⟨?_, (hl.axisStep_jet h hQ s (hl.origin s) left_mem_uIcc).2⟩
  have hb := isBirth_axisJet
    ((h.contDiff_axisFunc s).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞))
    (h.isAxisFunction s) (h.frame_indep (0, s))
    (hQ _ (h.data s 0 (hl.origin s) 0 (hl.origin s) 0 left_mem_uIcc)).1
  rw [ofJet_axisJet (j := (p : ℕ)) j.succ_pos
    (h.toIsAxisModel.axisDataAt_time h.coords_eq (0, s)), h.axisRestriction_axisFunc] at hb
  have hb' : (ofJet (birthJet (A.axisDataAt p (0, s) 0).1
      (lowerRows (A.axisDataAt p (0, s) 0)) (A.label (0, s)) 0
      (iteratedDeriv 3 (fun X ↦ A.profile (X, s)) 0))).IsBirth (p : ℕ) :=
    hb.congr (by rfl) (by rfl) fun _ _ ↦ by rfl
  rw [hl.hessian_axisDataAt_zero h, hl.lowerRows_axisDataAt h] at hb'
  exact hb'

/-- The framing of the birth at zero. -/
def lineFraming : C(P, FramingSpace ((p : ℕ) + 1) (j + 2)) :=
  ⟨fun s ↦ ⟨_, (linearIndependent_birthFraming j.succ_pos (h.lineJet s)
      (hl.isBirth_lineJet h hQ s).1 (hl.isBirth_lineJet h hQ s).2).1⟩,
    Continuous.subtype_mk (ContinuousOn.comp_continuous
      (isReadable_birthFraming (n := j + 1) (p : ℕ)).continuousOn h.lineJet.continuous
      (hl.isBirth_lineJet h hQ)) _⟩

/-- **The line data of a model with constant data along the axis.** -/
def lineData : LineData P k m p where
  framing := hl.lineFraming h hQ
  rows := h.lineRows
  form := h.lineForms
  label := h.lineLabel
  grid := A.grid
  profile := A.profile
  left := A.left
  right := A.right
  colour := A.colour

/-- **They are line data of a star** when the slope at births is that of a birth. -/
theorem isLineData
    (hbirth : ∀ s, ∀ X ∈ spanFold (lastTwoGrid A.grid) A.profile s,
      deriv (fun x ↦ A.profile (x, s)) X = 0 → A.profileSecond (X, s) = 0 →
        (ofJet (A.axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ)) :
    IsLineData (hl.lineData h hQ) where
  line := hl.isBirthLine h fun s ↦ by
    have hs := (isAxisShape_birthFraming j.succ_pos (h.lineJet s) (hl.isBirth_lineJet h hQ s).1
      (hl.isBirth_lineJet h hQ s).2).smul_form (show (0 : ℝ) < 2⁻¹ by norm_num)
    have e₁ : (2⁻¹ : ℝ) • (h.lineJet s).1.1 = h.lineForms s := by
      change (2⁻¹ : ℝ) • ((2 : ℝ) • h.lineForms s +
        (0 : ℝ) • (birthAxis (h.lineRows s)).smulRight (birthAxis (h.lineRows s))) = _
      simp [smul_smul]
    have e₂ : lowerRows (h.lineJet s).1 = h.lineRows s :=
      ContinuousLinearMap.ext fun u ↦ funext fun r ↦ by
        simp [lowerRows_apply, IsAxisModel.lineJet, birthJet]
    rw [e₁, e₂] at hs
    exact hs
  data s X hX c hc := hl.axisStep_jet h hQ s hX hc
  birth s X hX hd h₂ := by
    have hX' : X ∈ A.axisSpan s := Ioo_subset_Icc_self (hX 0)
    have hJ := ((axisJet_birthStep_iff (j := (p : ℕ)) j.succ_pos
      (h.toIsAxisModel.axisDataAt_time h.coords_eq (X, s))).1
        ⟨(hQ _ (h.data s X hX' X hX' 0 left_mem_uIcc)).1, hbirth s X hX hd h₂⟩).2
    rw [h.axisRestriction_axisFunc] at hJ
    change (ofJet (birthJet (A.axisDataAt p (X, s) 0).1 (lowerRows (A.axisDataAt p (X, s) 0)) _ _
      _)).IsBirthSlope _ at hJ
    rw [hl.hessian_axisDataAt_zero h, hl.lowerRows_axisDataAt h, hl.label_eq] at hJ
    exact hJ

/-- **The families are those of the model at the marks.** -/
theorem family_lineData [CompactSpace P] [T2Space P]
    (hbirth : ∀ s, ∀ X ∈ spanFold (lastTwoGrid A.grid) A.profile s,
      deriv (fun x ↦ A.profile (x, s)) X = 0 → A.profileSecond (X, s) = 0 →
        (ofJet (A.axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    (hl.isLineData h hQ hbirth).family g =
      (h.marked h.injective_lineCoords).family g :=
  (hl.family_marked h g (h.marked h.injective_lineCoords).toIsAxisModel
    ((hl.isLineData h hQ hbirth).line.isProfileModel (map_continuous (standardFrame (j + 1) P))
      linearIndependent_standardFrame (some A.colour))
    ((h.lineLabel.continuous.comp continuous_snd).continuousOn)).symm

/-- **Changes give equal line data.** -/
theorem lineData_eq_of_change {A' : AxisModel P k m} (hl' : IsAxisLine p A')
    (h' : IsAxisBirth p Q A') {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsAxisChange p A A' Ψ) (hleft : A'.left = A.left) (hright : A'.right = A.right) :
    hl'.lineData h' hQ = hl.lineData h hQ := by
  have hM : ∀ v s, frameMap (A'.frame (0, s)) v = Ψ (frameMap (A.frame (0, s)) v, s) := fun v s ↦
    h'.injective_lineCoords s (by
      rw [h'.lineCoords_frame, hl.coords_eq_of_change h hl' h' hΨ (_, s), h.lineCoords_frame])
  have hp : ∀ u s, Ψ (u, s) p = u p := fun u s ↦ by
    have := hΨ.time_eq (u, s)
    rwa [h'.axisTime_eq, h.axisTime_eq] at this
  have hrows : h'.lineRows = h.lineRows :=
    ContinuousMap.ext fun s ↦ ContinuousLinearMap.ext fun v ↦ funext fun r ↦ by
      rw [h'.lineRows_apply, h.lineRows_apply, hM, hp]
      congr 1
      · rcases eq_or_ne r (Fin.last j) with rfl | hr
        · simp [hp]
        · simpa [h.coords_eq, h'.coords_eq] using hΨ.row_eq (_, s) r hr
      · simp [IsAxisModel.lineRate, hΨ.shift_eq]
  have hforms : h'.lineForms = h.lineForms := ContinuousMap.ext fun s ↦ by
    have hdiag : ∀ v, h'.lineForms s v v = h.lineForms s v v := fun v ↦ by
      have e := hΨ.form_eq (frameMap (A.frame (0, s)) v, s)
      rw [hl.form_eq, hl'.form_eq, ← hM] at e
      simpa [IsAxisModel.lineForms_apply] using e
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    have hs : ∀ (B : AxisModel P k m) (hB : IsAxisModel p B),
        hB.lineForms s v w = hB.lineForms s w v := fun B hB ↦ by
      simp only [IsAxisModel.lineForms_apply, hB.symm]
    have e := hdiag (v + w)
    simp only [map_add, _root_.add_apply] at e
    linarith [hdiag v, hdiag w, hs A h.toIsAxisModel, hs A' h'.toIsAxisModel]
  have hlabel : h'.lineLabel = h.lineLabel :=
    ContinuousMap.ext fun s ↦ congrFun hΨ.label_eq (0, s)
  have hjet : h'.lineJet = h.lineJet := ContinuousMap.ext fun s ↦ Subtype.ext (by
    simp only [IsAxisModel.lineJet, ContinuousMap.coe_mk, hrows, hforms, hlabel, hΨ.profile_eq])
  have hframing : hl'.lineFraming h' hQ = hl.lineFraming h hQ :=
    ContinuousMap.ext fun s ↦ Subtype.ext (by
      simp only [lineFraming, ContinuousMap.coe_mk, hjet])
  simp only [lineData, hrows, hforms, hlabel, hframing, hΨ.grid_eq, hΨ.profile_eq, hΨ.colour_eq,
    hleft, hright]

end IsAxisLine

end CobordismGeneral.Generation
