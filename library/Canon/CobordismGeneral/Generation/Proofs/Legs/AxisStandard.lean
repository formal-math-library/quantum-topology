import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisMarking
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetraction
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap

/-!
# Models with constant data along the axis as profile models

Where the form, frame and label of a model are constant along the axis, the shear vanishes and the
lower times move linearly from zero, the frame at zero gives linear coordinates.  In them the model
at the marks is the profile model of the rows with these slopes, of the form read in the frame and
of the profile.  Any shape of an axis of these data makes them a line, and a change between two
such models is the change of the coordinates of their frames.

## Main definitions

* `CobordismGeneral.Generation.IsAxisLine p A`: constant data along the axis.
* `CobordismGeneral.Generation.IsAxisModel.lineCoords`, `lineRows`, `lineForms`: their data.

## Main results

* `CobordismGeneral.Generation.IsAxisLine.isBirthLine`: they give lines.
* `CobordismGeneral.Generation.IsAxisLine.family_marked`: their families at the marks.
* `CobordismGeneral.Generation.IsAxisLine.coords_eq_of_change`: changes keep the coordinates.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Sites (spanFold)
open CobordismLow.Opens (value)
open CobordismLow.Patches (markPoint)
open scoped Matrix ContDiff Topology unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- Constant data along the axis with lower times linear from zero, zero being in the span. -/
structure IsAxisLine (p : Fin (j + 2)) (A : AxisModel P k m) : Prop where
  /-- The form is constant. -/
  form_eq : ∀ X s, A.form (X, s) = A.form (0, s)
  /-- The frame is constant. -/
  frame_eq : ∀ X s, A.frame (X, s) = A.frame (0, s)
  /-- The label is constant. -/
  label_eq : ∀ X s, A.label (X, s) = A.label (0, s)
  /-- There is no shear. -/
  tilt_eq : ∀ q, A.tilt q = 0
  /-- The lower times move linearly from zero. -/
  shift_eq : ∀ X s, ∀ r : Fin (j + 1), (r : ℕ) < j → A.shift (X, s) r = X * A.shift (1, s) r
  /-- Without a row they do not move. -/
  untimed_eq : ∀ r : Fin (j + 1), (r : ℕ) + p < j → ∀ s, A.shift (1, s) r = 0
  /-- Zero is in the span. -/
  origin : ∀ s, (0 : ℝ) ∈ A.axisSpan s

namespace IsAxisModel

variable {A : AxisModel P k m} (h : IsAxisModel p A)
include h

/-- The linear map of the frame at zero. -/
def lineFrame : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2)) :=
  ⟨fun s ↦ frameMap (A.frame (0, s)), continuous_clm_apply.2 fun u ↦ by
    simp only [frameMap_apply]
    exact continuous_finsetSum _ fun i _ ↦ Continuous.const_smul ((continuous_apply i).comp
      (h.continuous_frame.comp (continuous_const.prodMk continuous_id)) :
        Continuous fun s ↦ A.frame (0, s) i) (u i)⟩

/-- The coordinates in the frame at zero. -/
def lineCoords : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2)) :=
  ⟨fun s ↦ (h.lineFrame s).inverse, continuous_iff_continuousAt.2 fun s ↦ by
    let e := (LinearEquiv.ofBijective (h.lineFrame s : Coord (j + 2) →ₗ[ℝ] Coord (j + 2))
      (bijective_frameMap (h.frame_indep (0, s)))).toContinuousLinearEquiv
    exact ContinuousAt.comp (f := fun s ↦ h.lineFrame s)
      (contDiffAt_map_inverse (n := 0) e).continuousAt h.lineFrame.continuous.continuousAt⟩

/-- The coordinates invert the frame. -/
@[simp]
theorem lineCoords_frame (s : P) (v : Coord (j + 2)) :
    h.lineCoords s (frameMap (A.frame (0, s)) v) = v := by
  let e := (LinearEquiv.ofBijective (h.lineFrame s : Coord (j + 2) →ₗ[ℝ] Coord (j + 2))
    (bijective_frameMap (h.frame_indep (0, s)))).toContinuousLinearEquiv
  change (h.lineFrame s).inverse (e v) = v
  rw [show h.lineFrame s = (e : Coord (j + 2) →L[ℝ] Coord (j + 2)) from rfl,
    ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

/-- The frame inverts the coordinates. -/
@[simp]
theorem frame_lineCoords (s : P) (u : Coord (j + 2)) :
    frameMap (A.frame (0, s)) (h.lineCoords s u) = u := by
  obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, s))).2 u
  rw [h.lineCoords_frame]

/-- The coordinates lose nothing. -/
theorem injective_lineCoords (s : P) : Injective (h.lineCoords s) :=
  LeftInverse.injective (h.frame_lineCoords s)

/-- The slopes of the lower times below the last. -/
def lineRate : C(P, Fin (j + 1) → ℝ) :=
  ⟨fun s r ↦ if (r : ℕ) < j then A.shift (1, s) r else 0, continuous_pi fun r ↦ by
    split_ifs
    · exact (continuous_apply r).comp ((continuousOn_univ.1 h.smooth_shift.continuousOn).comp
        (continuous_const.prodMk continuous_id))
    · exact continuous_const⟩

/-- The rows in the frame at zero. -/
def lineRows : Rows P (j + 1) :=
  ⟨fun s ↦ (axisRows p + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
    p).smulRight (h.lineRate s)).comp (h.lineFrame s), by
    refine continuous_clm_apply.2 fun u ↦ ?_
    have hu : Continuous fun s ↦ h.lineFrame s u :=
      h.lineFrame.continuous.clm_apply continuous_const
    exact ((axisRows p).continuous.comp hu).add
      (((continuous_apply p).comp hu).smul h.lineRate.continuous)⟩

/-- The value of the rows. -/
theorem lineRows_apply (s : P) (v : Coord (j + 2)) (r : Fin (j + 1)) :
    h.lineRows s v r = axisRows p (frameMap (A.frame (0, s)) v) r +
      frameMap (A.frame (0, s)) v p * h.lineRate s r := by
  simp [lineRows, lineFrame]

/-- The form in the frame at zero. -/
def lineForms : Forms P (j + 1) :=
  ⟨fun s ↦ (A.form (0, s)).bilinearComp (h.lineFrame s) (h.lineFrame s), by
    refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun w ↦ ?_
    exact (((continuousOn_univ.1 h.smooth_form.continuousOn).comp
      (continuous_const.prodMk continuous_id)).clm_apply
        (h.lineFrame.continuous.clm_apply continuous_const)).clm_apply
          (h.lineFrame.continuous.clm_apply continuous_const)⟩

/-- The value of the form. -/
theorem lineForms_apply (s : P) (v w : Coord (j + 2)) :
    h.lineForms s v w = A.form (0, s) (frameMap (A.frame (0, s)) v)
      (frameMap (A.frame (0, s)) w) :=
  rfl

end IsAxisModel

namespace IsAxisLine

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (hl : IsAxisLine p A)
  (h : IsAxisBirth p Q A)
include hl h

/-- The times at a point in the frame at zero are those of the profile model. -/
theorem axisTimes_frame (v : Coord (j + 2)) (s : P) :
    A.axisTimes p (frameMap (A.frame (0, s)) v, s) =
      profileTimes h.lineRows (foldProfile j A.profile) h.lineForms (v, s) := by
  funext r
  cases r using Fin.lastCases with
  | last =>
    rw [AxisModel.axisTimes_last, profileTimes_last, h.axisTime_eq, hl.form_eq,
      h.lineForms_apply, foldProfile]
    dsimp only
    rw [h.lineRows_apply]
    simp [IsAxisModel.lineRate]
  | cast r =>
    rw [profileTimes_castSucc, h.lineRows_apply]
    rcases eq_or_ne r (Fin.last j) with rfl | hr
    · rw [AxisModel.axisTimes_penult, h.axisTime_eq]
      simp [IsAxisModel.lineRate]
    · have hlt : (r : ℕ) < j := Fin.val_lt_last hr
      rw [AxisModel.axisTimes_castSucc, AxisModel.axisBase, if_neg hr, h.axisTime_eq,
        hl.shift_eq _ _ _ hlt, h.coords_eq]
      simp [IsAxisModel.lineRate, hlt, add_comm]

/-- **Any shape of an axis of the data makes them a line.** -/
theorem isBirthLine {B : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))}
    (hshape : ∀ s, IsAxisShape (B s) (h.lineRows s) (h.lineForms s) (A.label (0, s))) :
    IsBirthLine B h.lineRows h.lineForms (fun s ↦ A.label (0, s)) A.grid A.profile A.left
      A.right := by
  have htilt : ∀ (s : P) (e : Fin (j + 1)), (e : ℕ) < j →
      rowTilt (B s) (h.lineRows s) e = A.shift (1, s) e := fun s e he ↦ by
    set b := (B s).1 (Fin.last (p : ℕ))
    set x := frameMap (A.frame (0, s)) b with hxdef
    have hb : h.lineRows s b (Fin.last j) = b ⬝ᵥ b :=
      (hshape s).row_last (Fin.last j) (by simp)
    have hbx : x p = b ⬝ᵥ b := by
      rw [← hb, h.lineRows_apply]
      simp [IsAxisModel.lineRate, hxdef]
    have hker : ∀ w, A.form (0, s) x w = 0 := fun w ↦ by
      obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, s))).2 w
      exact (h.lineForms_apply s b v).symm.trans ((hshape s).ker v)
    have hz : x - Pi.single p (x p) = 0 := by
      refine h.eq_zero_of_flat (0, s) (by simp [h.coords_eq]) fun w _ ↦ ?_
      have h₀ : A.form (0, s) (Pi.single p (x p)) = 0 :=
        h.kernel (0, s) _ fun i hi ↦ by simp [h.coords_eq, hi]
      simp [hker w, h₀]
    have hrow : axisRows p x e = 0 := by
      rw [sub_eq_zero.1 hz, ← zero_add (Pi.single p (x p) : Coord (j + 2)),
        IsAxisBirth.axisRows_add_single _ _ (Fin.ne_of_val_ne he.ne)]
      simp
    rw [rowTilt, h.lineRows_apply, ← hxdef, hrow, zero_add, hbx]
    simp only [IsAxisModel.lineRate, ContinuousMap.coe_mk, if_pos he]
    exact mul_div_cancel_left₀ _ (dotProduct_self_framing_pos (B s) (Fin.last (p : ℕ))).ne'
  have horigin : ∀ s, (0 : ℝ) ∈ A.axisSpan s := hl.origin
  have hzero : ∀ s, ∀ e : Fin (j + 1), (e : ℕ) < j → A.shift (0, s) e = 0 := fun s e he ↦ by
    rw [hl.shift_eq 0 s e he, zero_mul]
  refine
    { fold := h.fold
      shape := hshape
      rows_untimed := fun e he s v ↦ ?_
      origin := horigin
      centre := fun e he s ↦ by simpa [hzero s e he] using h.shift_mem e he s 0 (horigin s)
      untimed := fun e he i s ↦ ?_
      avoid := fun e he _ i s X hX ↦ ?_
      row := fun e he he' i s X hX u hu hflat hi ↦ ?_ }
  · have hlt : (e : ℕ) < j := by omega
    rw [h.lineRows_apply, axisRows_apply_of_lt _ _ (by omega)]
    simp [IsAxisModel.lineRate, hlt, hl.untimed_eq e (by omega)]
  · have hlt : (e : ℕ) < j := by omega
    simpa [hzero s e hlt] using h.untimed e (by omega) i s 0 (horigin s)
  · rw [htilt s e he, ← hl.shift_eq X s e he]
    exact h.shift_notMem he i s hX
  · set w := frameMap (A.frame (0, s)) u
    have hw : w p = 0 := by
      rw [h.lineRows_apply] at hu
      simpa [IsAxisModel.lineRate] using hu
    have hwflat : A.IsFlat p X s e w := by
      refine ⟨by simpa [h.coords_eq] using hw, fun y hy hyr ↦ ?_⟩
      rw [hl.form_eq]
      obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, s))).2 y
      refine (h.lineForms_apply s u v).symm.trans (hflat v fun e' he'' ↦ ?_)
      rw [h.lineRows_apply]
      simp only [h.coords_eq, ContinuousLinearMap.id_apply] at hy hyr
      simp [hy, hyr e' he'']
    have hX' : X ∈ A.axisSpan s := Ioo_subset_Icc_self hX
    rw [h.lineRows_apply, show frameMap (A.frame (0, s)) u p = 0 from hw, zero_mul, add_zero,
      htilt s e he, ← hl.shift_eq X s e he,
      add_comm (axisRows p (frameMap (A.frame (0, s)) u) e)] at hi
    have hle := h.row e he (by omega) i s X hX' X hX' w hwflat
      (by rw [h.coords_eq]; exact hi)
    rwa [hl.form_eq] at hle

/-- **A change keeps the coordinates of the frames.** -/
theorem coords_eq_of_change {A' : AxisModel P k m} (hl' : IsAxisLine p A')
    (h' : IsAxisBirth p Q A') {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsAxisChange p A A' Ψ) (q : Coord (j + 2) × P) :
    h'.lineCoords q.2 (Ψ q) = h.lineCoords q.2 q.1 := by
  obtain ⟨u, s⟩ := q
  set L : Coord (j + 2) →L[ℝ] Coord (j + 2) := (h'.lineFrame s).comp (h.lineCoords s)
  have hd : ∀ x, fderiv ℝ (fun y ↦ Ψ (y, s)) x = L := fun x ↦ by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, s))).2 w
    have e : ∀ i, fderiv ℝ (fun y ↦ Ψ (y, s)) x (A.frame (0, s) i) = A'.frame (0, s) i :=
      fun i ↦ by
        have := hΨ.frame_eq (x, s) i
        simpa [AxisModel.tiltedFrame, hl.tilt_eq, hl'.tilt_eq, hl.frame_eq (A.axisTime p (x, s)),
          hl'.frame_eq (A'.axisTime p (Ψ (x, s), s)), fibreDeriv] using this
    rw [show L (frameMap (A.frame (0, s)) v) = frameMap (A'.frame (0, s)) v by
      simp [L, IsAxisModel.lineFrame]]
    simp [frameMap_apply, map_sum, map_smul, e]
  have hdiff : Differentiable ℝ fun y ↦ Ψ (y, s) := fun x ↦
    (hΨ.smooth.hasFDerivAt (q := (x, s)) trivial).differentiableAt
  have hlin : ∀ x, Ψ (x, s) = L x + Ψ (0, s) := fun x ↦ by
    have := is_const_of_fderiv_eq_zero (hdiff.sub L.differentiable) (fun y ↦ by
      rw [fderiv_sub (hdiff y) L.differentiableAt, hd y, L.fderiv, sub_self]) x 0
    simp only [Pi.sub_apply, map_zero, sub_zero] at this
    rw [← this, add_sub_cancel]
  set b := Ψ (0, s)
  have hb : b = 0 := by
    have hform : ∀ x, A'.form (0, s) (L x + b) (L x + b) = A.form (0, s) x x := fun x ↦ by
      have := hΨ.form_eq (x, s)
      rwa [hl.form_eq, hl'.form_eq, hlin] at this
    have hcross : ∀ x, A'.form (0, s) b (L x) = 0 := fun x ↦ by
      have e₁ := hform x
      have e₂ := hform (-x)
      have e₀ := hform 0
      simp only [map_zero, zero_add] at e₀
      simp only [map_neg, map_add, add_apply, neg_apply, neg_neg, h'.symm _ (L x) b] at e₁ e₂
      linarith
    refine h'.eq_zero_of_flat (0, s) ?_ fun w _ ↦ ?_
    · have := hΨ.time_eq (0, s)
      rw [h'.axisTime_eq, h.axisTime_eq] at this
      simpa [h'.coords_eq] using this
    · obtain ⟨v, rfl⟩ := (bijective_frameMap (h'.frame_indep (0, s))).2 w
      have := hcross (frameMap (A.frame (0, s)) v)
      simpa [L, IsAxisModel.lineFrame] using this
  rw [show Ψ (u, s) = _ from hlin u, hb, add_zero]
  exact h'.lineCoords_frame s (h.lineCoords s u)

variable [CompactSpace P] [T2Space P] {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **At the marks the families are those of the profile model.** -/
theorem family_marked (hm : IsAxisModel p (A.marked h.lineCoords))
    (hP : IsProfileModel A.grid h.lineRows (foldProfile j A.profile) h.lineForms
      (standardFrame (j + 1) P) (some A.colour))
    (ha : ContinuousOn (fun q : Coord (j + 2) × P ↦ A.label (0, q.2))
      {q | profileTimes h.lineRows (foldProfile j A.profile) h.lineForms q ∈ A.grid.span q.2}) :
    hm.family g = hP.family ha g := by
  set M : P → Coord (j + 2) → Coord (j + 2) := fun s ↦ frameMap (A.frame (0, s))
  have htimes : ∀ v s, (A.marked h.lineCoords).axisTimes p (M s v, s) =
      profileTimes h.lineRows (foldProfile j A.profile) h.lineForms (v, s) :=
    fun v s ↦ hl.axisTimes_frame h v s
  have hparam : ∀ v s, ((axisPatches p (A.marked h.lineCoords)).param 0 (M s v, s)) =
      (markPoint 0 v, profileTimes h.lineRows (foldProfile j A.profile) h.lineForms (v, s)) :=
    fun v s ↦ Prod.ext (congrArg (markPoint 0) (h.lineCoords_frame s v)) (htimes v s)
  have hframe : ∀ v s i, (axisPatches p (A.marked h.lineCoords)).frame 0 (M s v, s) i =
      M s (Pi.single i 1) := fun v s i ↦ by
    change (A.marked h.lineCoords).tiltedFrame p (M s v, s) i = _
    have e : A.frame ((A.marked h.lineCoords).axisTime p (M s v, s), s) = A.frame (0, s) :=
      hl.frame_eq _ s
    simp [AxisModel.tiltedFrame, AxisModel.marked, AxisModel.withPlace, hl.tilt_eq,
      hl.frame_eq, M, frameMap_apply, Pi.single_apply]
  refine Sites.eq_labelled hP.isPlaced (tag := fun _ q ↦ A.label (0, q.2)) (fun _ ↦ ha) g rfl
    (fun β ↦ Set.ext fun x ↦ ?_) fun i v x hv he ↦ ?_
  · change (x ∈ (axisPatches p (A.marked h.lineCoords)).piece g fun _ ↦ A.colour = β) ↔ _
    refine ((axisPatches p (A.marked h.lineCoords)).mem_piece_iff g _ x).trans
      (Iff.trans ?_ ((profilePatches h.lineRows (foldProfile j A.profile) h.lineForms A.grid
        (standardFrame (j + 1) P) (some A.colour)).mem_piece_iff g _ x).symm)
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, g x.2))).2 u
      refine ⟨⟨0, Nat.one_pos⟩, v, hi, ?_, ?_⟩
      · change profileTimes _ _ _ (v, g x.2) ∈ A.grid.span (g x.2)
        rw [← htimes]
        exact hu
      · rw [← he]
        exact congrArg (inclLinear (j + 2) (j + 2 + 1)) (hparam v (g x.2)).symm
    · rintro ⟨i, v, hi, hv, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩
      refine ⟨0, M (g x.2) v, hi, ?_, ?_⟩
      · change (A.marked h.lineCoords).axisTimes p (M (g x.2) v, g x.2) ∈ A.grid.span (g x.2)
        rw [htimes]
        exact hv
      · rw [← he]
        exact congrArg (inclLinear (j + 2) (j + 2 + 1)) (hparam v (g x.2))
  · obtain rfl := Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩
    set s := g x.1.2
    have hu : (M s v, s) ∈ (axisPatches p (A.marked h.lineCoords)).dom 0 := by
      change (A.marked h.lineCoords).axisTimes p (M s v, s) ∈ A.grid.span s
      rw [htimes]
      exact hv
    refine (Sites.value_labelled hm.isPlaced _ g x (i := 0) hu
      ((congrArg (inclLinear (j + 2) (j + 2 + 1)) (hparam v s)).trans he)).trans
        (Prod.ext (funext fun l ↦ congrArg (inclLinear (j + 2) (j + 2 + 1)) ?_) ?_)
    · rw [hframe]
      have h₀ := hm.isSmoothAlongFibres_param.hasFDerivAt (q := (M s v, s)) trivial
      have h₂ := hasFDerivAt_profileParam (L := h.lineRows) (B := h.lineForms)
        (isSmoothAlongFibres_foldProfile h.fold.smooth) (v, s)
      exact (DFunLike.congr_fun ((h₀.comp v (frameMap (A.frame (0, s))).hasFDerivAt).unique
        (h₂.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hparam y s)))
          (Pi.single l 1)).trans (DFunLike.congr_fun h₂.fderiv.symm (Pi.single l 1))
    · exact hl.label_eq _ s

end IsAxisLine

end CobordismGeneral.Generation
