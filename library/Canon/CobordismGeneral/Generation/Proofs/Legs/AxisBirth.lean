import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisModelFamily
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Conditions
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Contract

/-!
# Models with data along the axis as families of a star

In a model whose coordinates are those of the chart, with the time before the last as the
coordinate of the axis, the last time is a function with a fold along the axis: across the axis it
is the form, on it the profile.  When the data at every point of the axis over the span, with the
second derivative of any other point or less, lie in a condition, the families have a chart of a
star with that condition, whose fold is the profile over the box.  Their critical points away from
a birth ask nothing of a slope.

## Main definitions

* `CobordismGeneral.Generation.AxisModel.axisDataAt`: the jet at a point of the axis.
* `CobordismGeneral.Generation.IsAxisBirth p Q A`: models with data in the condition.
* `CobordismGeneral.Generation.IsAxisBirth.birthChart`: the chart of their families.

## Main results

* `CobordismGeneral.Generation.IsAxisBirth.isAxisFunction`: the fold along the axis.
* `CobordismGeneral.Generation.IsAxisBirth.hessian_axisDataAt`: the Hessian of the jet.
* `CobordismGeneral.Generation.IsAxisBirth.foldSet_birthChart`, `profile_birthChart`: the fold.
* `CobordismGeneral.Generation.IsAxisBirth.hasCriticalPointsIn`: the data at critical points.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (IsStarFold spanFold)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- The last time of a model. -/
def AxisModel.axisFunc (A : AxisModel P k m) (p : Fin (j + 2)) (q : Coord (j + 2) × P) : ℝ :=
  A.axisTimes p q (Fin.last (j + 1))

/-- The second derivative of the profile. -/
def AxisModel.profileSecond (A : AxisModel P k m) (z : ℝ × P) : ℝ :=
  deriv (deriv fun x ↦ A.profile (x, z.2)) z.1

/-- The jet at a point of the axis, with a number for the second derivative along it. -/
def AxisModel.axisDataAt (A : AxisModel P k m) (p : Fin (j + 2)) (z : ℝ × P) (c : ℝ) :
    CriticalJet (j + 2) :=
  axisJet (fun y ↦ A.axisFunc p (y, z.2)) p z.1
    (fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p z.1, z.2)) (A.frame z) (A.label z) c

/-- A model in the coordinates of its chart whose data over the span of the time before the last,
with the second derivative along the axis at any other point shrunk, lie in a condition. -/
structure IsAxisBirth (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop)
    (A : AxisModel P k m) : Prop extends IsAxisModel p A where
  /-- The coordinates are those of the model. -/
  coords_eq : ∀ s, A.coords s = ContinuousLinearMap.id ℝ (Coord (j + 2))
  /-- The origin has time zero. -/
  centre_eq : ∀ s, A.centre s = 0
  /-- The data along the axis lie in the condition. -/
  data : ∀ s, ∀ X ∈ A.axisSpan s, ∀ Y ∈ A.axisSpan s, ∀ c ∈ uIcc 0 (A.profileSecond (X, s)),
    Q (ofJet (A.axisDataAt p (Y, s) c))

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (h : IsAxisBirth p Q A)
include h

/-- The time before the last is the coordinate of the axis. -/
theorem axisTime_eq (q : Coord (j + 2) × P) : A.axisTime p q = q.1 p := by
  simp [AxisModel.axisTime, h.coords_eq, h.centre_eq]

/-- The last time is smooth along fibres. -/
theorem isSmoothAlongFibres_axisFunc : IsSmoothAlongFibres (A.axisFunc p) univ :=
  h.isSmoothAlongFibres_axisTimes.comp_left
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) (Fin.last (j + 1)))

/-- The last time on a member is smooth. -/
theorem contDiff_axisFunc (s : P) : ContDiff ℝ ∞ fun y ↦ A.axisFunc p (y, s) :=
  contDiff_iff_contDiffAt.2 fun y ↦ h.isSmoothAlongFibres_axisFunc.1 (y, s) trivial

/-- Across the axis the derivative of the last time is twice the form. -/
theorem fderiv_axisFunc_across (x : Coord (j + 2)) (s : P) {v : Coord (j + 2)} (hv : v p = 0) :
    fderiv ℝ (fun y ↦ A.axisFunc p (y, s)) x v = 2 * A.form (x p, s) x v := by
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := (x, s)) trivial)
    (Fin.last (j + 1))
  have e : fderiv ℝ (fun y ↦ A.axisFunc p (y, s)) x v =
      fibreDeriv (fun q ↦ A.axisTimes p q) (x, s) v (Fin.last (j + 1)) :=
    DFunLike.congr_fun hd.fderiv v
  rw [e, h.fibreDeriv_axisTimes_across (x, s) (by simpa [h.coords_eq] using hv), Fin.snoc_last,
    h.axisTime_eq]

/-- Across the axis the second derivative of the last time is twice the form. -/
theorem fderiv_fderiv_axisFunc_across (x : Coord (j + 2)) (s : P) {v w : Coord (j + 2)}
    (hv : v p = 0) (hw : w p = 0) :
    fderiv ℝ (fderiv ℝ fun y ↦ A.axisFunc p (y, s)) x v w = 2 * A.form (x p, s) v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y ↦ A.axisFunc p (y, s)) x :=
    (((h.contDiff_axisFunc s).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      one_ne_zero) x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun y ↦ A.axisFunc p (y, s)) (x + t • v) w)
      (fderiv ℝ (fderiv ℝ fun y ↦ A.axisFunc p (y, s)) x v w) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
  refine h₁.unique ?_
  simp only [h.fderiv_axisFunc_across _ s hw, Pi.add_apply, Pi.smul_apply, hv, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul, mul_add]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (A.form (x p, s) v w)).const_mul 2).const_add
    (2 * A.form (x p, s) x w)

/-- The restriction of the last time to the axis is the profile. -/
theorem axisRestriction_axisFunc (s : P) :
    axisRestriction (fun y ↦ A.axisFunc p (y, s)) p = fun X ↦ A.profile (X, s) := funext fun X ↦ by
  rw [axisRestriction, AxisModel.axisFunc, AxisModel.axisTimes_last, h.axisTime_eq,
    h.kernel _ _ fun i hi ↦ by simp [h.coords_eq, hi]]
  simp

/-- **The last time has a fold along the axis.** -/
theorem isAxisFunction (s : P) : IsAxisFunction (fun y ↦ A.axisFunc p (y, s)) p where
  neg x v hv hv₀ := by
    rw [h.fderiv_fderiv_axisFunc_across x s (hv₀ p le_rfl) (hv₀ p le_rfl)]
    linarith [h.neg (x p, s) v hv fun i hi ↦ by simpa [h.coords_eq] using hv₀ i hi]
  pos x v hv hv₀ := by
    rw [h.fderiv_fderiv_axisFunc_across x s (hv₀ p le_rfl) (hv₀ p le_rfl)]
    linarith [h.pos (x p, s) v hv fun i hi ↦ by simpa [h.coords_eq] using hv₀ i hi]
  axis X v hv := by
    rw [h.fderiv_axisFunc_across _ s hv, h.kernel _ (Pi.single p X) fun i hi ↦ by
      simp [h.coords_eq, hi]]
    simp
  third X := by
    rw [h.axisRestriction_axisFunc]
    exact h.fold.third s X

/-- The Hessian of the jet: twice the form and the number along the axis. -/
theorem hessian_axisDataAt (z : ℝ × P) (c : ℝ) (u w : Coord (j + 2)) :
    (A.axisDataAt p z c).1 u w = 2 * A.form z (frameMap (A.frame z) u) (frameMap (A.frame z) w) +
      c * (frameMap (A.frame z) u p * frameMap (A.frame z) w p) := by
  have hf := (h.contDiff_axisFunc z.2).of_le
    (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
  refine (axisJet_hessian_eq hf (h.isAxisFunction z.2) u w).trans ?_
  rw [h.fderiv_fderiv_axisFunc_across _ _ (Function.update_self ..) (Function.update_self ..),
    Pi.single_eq_same]
  congr 2
  have hk : ∀ b : Coord (j + 2), A.form z (b p • Pi.single p 1) = 0 := fun b ↦
    h.kernel z _ fun i hi ↦ by simp [h.coords_eq, hi]
  conv_rhs =>
    rw [← update_add_single p (frameMap (A.frame z) u),
      ← update_add_single p (frameMap (A.frame z) w)]
  simp [map_add, h.symm z (Function.update _ p 0) (_ • _), hk]

/-- A point of the axis is over the box when its last two times are. -/
theorem mem_dom_axis (s : P) (X : ℝ) :
    (Pi.single p X, s) ∈ (axisPatches p A).dom 0 ↔
      X ∈ spanFold (lastTwoGrid A.grid) A.profile s := by
  have hX : A.axisTime p (Pi.single p X, s) = X := by simp [h.axisTime_eq]
  have hlast : A.axisTimes p (Pi.single p X, s) (Fin.last (j + 1)) = A.profile (X, s) :=
    congrFun (h.axisRestriction_axisFunc s) X
  constructor
  · intro hq r
    match r with
    | 0 =>
      have := hq (Fin.last j).castSucc
      rw [AxisModel.axisTimes_penult, hX] at this
      exact this
    | 1 =>
      have := hq (Fin.last (j + 1))
      rw [hlast] at this
      exact this
  · intro hX' r
    cases r using Fin.lastCases with
    | last =>
      rw [hlast]
      exact hX' 1
    | cast r =>
      rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hlt
      · rw [AxisModel.axisTimes_penult, hX]
        exact hX' 0
      · have hrow : axisRows p (Pi.single p X : Coord (j + 2)) r = 0 := by
          rcases le_or_gt j ((r : ℕ) + p) with hr | hr
          · rw [axisRows_apply_of_le _ _ hr, Pi.single_eq_of_ne (Fin.ne_of_val_ne ?_)]
            have hlt' : (r : ℕ) < j := hlt
            simp only
            omega
          · exact axisRows_apply_of_lt _ _ hr
        rw [AxisModel.axisTimes_castSucc, hX, h.coords_eq, ContinuousLinearMap.id_apply, hrow,
          add_zero, AxisModel.axisBase, if_neg hlt.ne]
        exact h.shift_mem r hlt s X (Ioo_subset_Icc_self (hX' 0))

variable [CompactSpace P] [T2Space P] {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The points of the patch of a family. -/
theorem isPatchOf_family :
    IsPatchOf (h.family g).family.total univ {q | (q.1, g q.2) ∈ (axisPatches p A).dom 0}
      (fun q ↦ (A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2))) :=
  Sites.isPatchOf_labelled h.isPlaced _ g 0 fun i ↦ Subsingleton.elim (α := Fin 1) i 0

omit [CompactSpace P] [T2Space P] h in
/-- The differential of the points of a family. -/
theorem fibreDeriv_points (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    fibreDeriv (fun q ↦ (A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2))) q =
      (axisPatches p A).deriv 0 (q.1, g q.2) :=
  rfl

/-- The frame and label of a family in the coordinates of the model, on the axis. -/
theorem coordinateFrame_family {q : Coord (j + 2) × Canon.TopologicalSimplex a.len}
    (hq : (q.1, g q.2) ∈ (axisPatches p A).dom 0) (hax : q.1 = Pi.single p (q.1 p))
    {x : (h.family g).family.total}
    (hx : inclPoint A.size ((A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2)), q.2) = x.1)
    {M : Fin (j + 2) → Coord (j + 2)}
    (hM : ∀ i, inclLinear (j + 2) A.size ((axisPatches p A).deriv 0 (q.1, g q.2) (M i)) =
      (value (h.family g) x).1 i) :
    M = A.frame (q.1 p, g q.2) ∧ (value (h.family g) x).2 = A.label (q.1 p, g q.2) := by
  have hs : x.1.2 = q.2 := by
    rw [← hx]
    simp [inclPoint_eq]
  have he : (axisPatches p A).point 0 (q.1, g x.1.2) = x.1.1 := by
    rw [hs, ← hx]
    simp only [inclPoint_eq]
    rfl
  have hv : value (h.family g) x = (fun i ↦ inclLinear (j + 2) A.size
      ((axisPatches p A).deriv 0 (q.1, g x.1.2) (A.tiltedFrame p (q.1, g x.1.2) i)),
      A.label (A.axisTime p (q.1, g x.1.2), g x.1.2)) :=
    Sites.value_labelled h.isPlaced (tag := fun _ q ↦ A.label (A.axisTime p q, q.2))
      (fun _ ↦ (h.continuous_label.comp
        ((continuousOn_univ.1 (A.isSmoothAlongFibres_axisTime p).continuousOn).prodMk
          continuous_snd)).continuousOn) g x (i := 0) (u := q.1) (by rwa [hs]) he
  rw [hs] at hv
  have htilt : A.tilt (q.1, g q.2) = 0 := h.tilt_axis _ fun i hi ↦ by
    rw [hax]
    simp [h.coords_eq, hi]
  have hfr : ∀ i, A.tiltedFrame p (q.1, g q.2) i = A.frame (q.1 p, g q.2) i := fun i ↦ by
    simp [AxisModel.tiltedFrame, h.axisTime_eq, htilt]
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · refine h.isPlaced.injective_deriv (i := 0) hq
      ((LeftInverse.injective projLinear_inclLinear) ?_)
    refine (hM i).trans ((congrFun (congrArg Prod.fst hv) i).trans ?_)
    rw [← hfr]
  · refine (congrArg Prod.snd hv).trans ?_
    change A.label (A.axisTime p _, _) = _
    rw [h.axisTime_eq]

/-- **The chart of a family**: its fold is the profile over the box. -/
def birthChart : BirthChart p Q (h.family g) where
  size := A.size
  dom := {q | (q.1, g q.2) ∈ (axisPatches p A).dom 0}
  map q := (A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2))
  func q := A.axisFunc p (q.1, g q.2)
  shift z i := if hi : i < p ∧ (p : ℕ) ≤ j + i then
    A.shift (z.1, g z.2) ⟨j + i - p, by have := i.isLt; omega⟩ else 0
  form :=
    { isPatch := h.isPatchOf_family g
      smooth := (h.isSmoothAlongFibres_axisFunc.pullback g.continuous).mono fun _ _ ↦ trivial
      smooth_shift := ((h.smooth_shift.pullback g.continuous).mono
        (U := univ) fun _ _ ↦ trivial).comp_contDiff
          (g := fun (z : Fin (j + 1) → ℝ) (i : Fin (j + 2)) ↦
            if hi : i < p ∧ (p : ℕ) ≤ j + i then z ⟨j + i - p, by have := i.isLt; omega⟩ else 0)
          (contDiff_pi.2 fun i ↦ by
            by_cases hi : i < p ∧ (p : ℕ) ≤ j + i
            · simp only [dif_pos hi]
              exact contDiff_apply ℝ ℝ _
            · simp only [dif_neg hi]
              exact contDiff_const) isOpen_univ
      isAxisFunction := fun s ↦ h.isAxisFunction (g s)
      shift_axis := fun z ↦ dif_neg fun hi ↦ lt_irrefl _ hi.1
      last := fun q _ ↦ rfl
      row := fun q _ i hi ↦ by
        have hp := p.isLt
        have hi' := i.isLt
        change A.axisTimes p (q.1, g q.2) (rowDir i) = _
        rcases lt_or_eq_of_le (show (i : ℕ) ≤ p by omega) with hlt | heq
        · have e : (rowDir i : Fin (j + 2)) = (⟨j + i - p, by omega⟩ : Fin (j + 1)).castSucc :=
            Fin.ext (by simp only [val_rowDir, Fin.val_castSucc]; omega)
          have hr : i.castLE p.isLt < p ∧ (p : ℕ) ≤ j + (i.castLE p.isLt : Fin (j + 2)) :=
            ⟨Fin.lt_def.2 (by simpa using hlt), by simp only [Fin.val_castLE]; omega⟩
          rw [e, AxisModel.axisTimes_castSucc, axisRows_apply_of_le _ _ (by simp only; omega),
            h.axisTime_eq, h.coords_eq, dif_pos hr, AxisModel.axisBase,
            if_neg (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega)), add_comm]
          congr 1
          exact congrArg q.1 (Fin.ext (by simp only [Fin.val_castLE]; omega))
        · obtain rfl : i = Fin.last (p : ℕ) := Fin.ext heq
          rw [show (rowDir (Fin.last (p : ℕ)) : Fin (j + 2)) = (Fin.last j).castSucc from
              Fin.ext (by simp [val_rowDir_last]), AxisModel.axisTimes_penult, h.axisTime_eq,
            show ((Fin.last (p : ℕ)).castLE p.isLt : Fin (j + 2)) = p from Fin.ext rfl,
            dif_neg fun hh ↦ lt_irrefl _ hh.1, add_zero]
      data := fun q hq hax x hx M hM c hc ↦ by
        obtain ⟨rfl, hl⟩ := h.coordinateFrame_family g hq hax hx hM
        have hX : q.1 p ∈ A.axisSpan (g q.2) := by
          have := hq (Fin.last j).castSucc
          rw [AxisModel.axisTimes_penult, h.axisTime_eq] at this
          exact Ioo_subset_Icc_self this
        have := h.data (g q.2) _ hX _ hX c (by rwa [AxisModel.profileSecond,
          ← h.axisRestriction_axisFunc])
        simp only [AxisModel.axisDataAt] at this
        rw [hl, show (ContinuousLinearMap.snd ℝ (Fin A.size → ℝ) (Fin (j + 2) → ℝ)).comp
            (fibreDeriv (fun q ↦ (A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2))) q) =
          fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p (q.1 p), g q.2) by
            rw [fibreDeriv_points (A := A) (p := p) g, h.deriv_axisPatches, ← hax]
            rfl]
        exact this }
  star := by
    have hgrid : lastTwoGrid (gridOf (h.family g).family.intervals) =
        (lastTwoGrid A.grid).comap g := MovingGrid.ext_ends rfl rfl
    have hprof : axisProfile p (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
        A.axisFunc p (q.1, g q.2)) = fun z ↦ A.profile (z.1, g z.2) := funext fun z ↦
      congrFun (h.axisRestriction_axisFunc (g z.2)) z.1
    rw [hgrid, hprof]
    convert (h.fold.comap g).isStarFold using 2 with s
    ext X
    exact h.mem_dom_axis (g s) X

/-- The fold of the chart is the profile over the box. -/
theorem foldSet_birthChart (s : Canon.TopologicalSimplex a.len) :
    (h.birthChart g).foldSet s = spanFold (lastTwoGrid A.grid) A.profile (g s) :=
  Set.ext fun X ↦ h.mem_dom_axis (g s) X

/-- The values along the fold of the chart. -/
theorem profile_birthChart (z : ℝ × Canon.TopologicalSimplex a.len) :
    (h.birthChart g).profile z = A.profile (z.1, g z.2) :=
  congrFun (h.axisRestriction_axisFunc (g z.2)) z.1

/-- **The critical data** are in the condition and have the slope of a birth when they do so at
the births on the axis. -/
theorem hasCriticalPointsIn {R : CriticalData (j + 2) → Prop} (hR : ∀ J, Q J → R J)
    (hRk : IsKernelDetermined R)
    (hbirth : ∀ s, ∀ X ∈ spanFold (lastTwoGrid A.grid) A.profile s,
      deriv (fun x ↦ A.profile (x, s)) X = 0 → A.profileSecond (X, s) = 0 →
        (ofJet (A.axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ)) :
    HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦ R J ∧ J.IsBirthSlope (p : ℕ))
      (h.family g) := by
  intro x
  obtain ⟨q, hq, hx⟩ : x.1 ∈ (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
    inclPoint A.size
      ((A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2)), q.2)) ''
        {q | (q.1, g q.2) ∈ (axisPatches p A).dom 0} := by
    rw [(h.isPatchOf_family g).image_eq]
    exact ⟨mem_univ _, x.2⟩
  have hK : IsKernelDetermined fun J : CriticalData (j + 1 + 1) ↦ R J ∧ J.IsBirthSlope (p : ℕ) :=
    fun J J' hs e₁ e₂ hc hz ↦
      ⟨hRk J J' hs e₁ e₂ hc hz.1, isKernelDetermined_isBirthSlope _ J J' hs e₁ e₂ hc hz.2⟩
  refine ((h.isPatchOf_family g).isCriticalIn_iff_axisJet
    ((h.isSmoothAlongFibres_axisFunc.pullback g.continuous).mono fun _ _ ↦ trivial)
    (fun s ↦ h.isAxisFunction (g s)) (fun q _ ↦ rfl) hq hx hK).2 fun hax hg ↦ ?_
  obtain rfl : x = ⟨_, ((h.isPatchOf_family g).mem_inter hq).2⟩ := Subtype.ext hx.symm
  obtain ⟨hM, hl⟩ := h.coordinateFrame_family g hq hax hx
    ((h.isPatchOf_family g).fibreDeriv_frame hq)
  rw [hM, hl, show (ContinuousLinearMap.snd ℝ (Fin A.size → ℝ) (Fin (j + 2) → ℝ)).comp
      (fibreDeriv (fun q ↦ (A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2))) q) =
    fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p (q.1 p), g q.2) by
      rw [fibreDeriv_points (A := A) (p := p) g, h.deriv_axisPatches, ← hax]
      rfl]
  have hfun : axisRestriction (fun y ↦ A.axisFunc p (y, g q.2)) p =
      fun X ↦ A.profile (X, g q.2) := h.axisRestriction_axisFunc (g q.2)
  have hX : q.1 p ∈ spanFold (lastTwoGrid A.grid) A.profile (g q.2) :=
    (h.mem_dom_axis _ _).1 (by rw [← hax]; exact hq)
  have hXspan : q.1 p ∈ A.axisSpan (g q.2) := Ioo_subset_Icc_self (hX 0)
  rw [hfun] at hg ⊢
  refine ⟨hR _ (h.data (g q.2) _ hXspan _ hXspan _ right_mem_uIcc), ?_⟩
  rcases eq_or_ne (A.profileSecond (q.1 p, g q.2)) 0 with h0 | h0
  · have := hbirth _ _ hX hg h0
    rw [← h0] at this
    exact this
  · intro _ _ P v _ _ hv hker
    have := eq_zero_of_axisJet_hessian
      ((h.contDiff_axisFunc (g q.2)).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞))
      (h.isAxisFunction _) (h.frame_indep _) h0 hker
    rw [this, zero_dotProduct] at hv
    exact absurd hv zero_ne_one

end IsAxisBirth

end CobordismGeneral.Generation
