import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamily
import Canon.CobordismGeneral.Generation.Proofs.Slopes.HessianScale
import Canon.CobordismGeneral.Generation.Proofs.Star.AxisData
import Canon.CobordismGeneral.Generation.Proofs.Star.Part

/-!
# Charts of the stages of the blow-up of a star family

The patch of a stage of the blow-up across the axis of a chart is a chart: the last time is the
restriction to the axis plus a multiple of the zoom, so it has the same fold, and the rows keep
their shifts.  On the axis the frames and labels are the old ones, the Hessian across the axis is
multiplied by the factor and the rows have the same differentials, so the data stay in a condition
which only reads the Hessian up to positive multiples, and births keep their slopes.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.shrinkChart`: the chart of a stage.

## Main results

* `CobordismGeneral.Generation.isAxisFunction_axisZoom`: the last time of a stage has a fold.
* `CobordismGeneral.Generation.BirthChart.profile_shrinkChart`: its values along the fold.
* `CobordismGeneral.Generation.BirthChart.hasCriticalPointsIn_shrinkChart`: the slopes at births.
* `CobordismGeneral.Generation.BirthChart.isStarFold_squeezed`, `axisStep_of_smul_hessian`: the
  hypotheses for the squeezed intervals and the condition of the form.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (IsStarFold)
open CobordismLow.DimensionTwo (zoom isSmoothAlongFibres_zoom)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

/-! ### The last time of a stage -/

section Zoom

variable {N : ℕ} {P : Type} [TopologicalSpace P] {p : Fin N} {F : Coord N × P → ℝ}
  (hF : IsSmoothAlongFibres F univ) (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
  (s : P) (r c : ℝ)
include hF hA

omit hA in
/-- The last time of a stage is smooth in the coordinates. -/
theorem contDiff_axisZoom_add :
    ContDiff ℝ ∞ fun x : Coord N ↦ F (Pi.single p (x p), s) + c * axisZoom p F (x, s, r) :=
  (((contDiff_iff_contDiffAt (f := fun y ↦ F (y, s))).2 fun y ↦ hF.1 (y, s) trivial).comp
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp (contDiff_apply ℝ ℝ p))).add
    (contDiff_const.mul ((contDiff_iff_contDiffAt (f := fun y ↦ axisZoom p F (y, s, r))).2 fun y ↦
      (isSmoothAlongFibres_axisZoom p hF).1 (y, s, r) trivial))

omit hA in
/-- Its derivative across the axis. -/
theorem fderiv_axisZoom_add (x : Coord N) {v : Coord N} (hv : v p = 0) :
    fderiv ℝ (fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r)) x v =
      c * fibreDeriv (zoom (axisSlice p F)) (x, (x p, s), r) v := by
  have h₁ : HasFDerivAt (fun y : Coord N ↦ F (axisPart p y, s))
      ((fibreDeriv F (axisPart p x, s)).comp (axisPart p)) x :=
    HasFDerivAt.comp (g := fun e ↦ F (e, s)) x
      (hF.hasFDerivAt (q := (axisPart p x, s)) (mem_univ _)) (axisPart p).hasFDerivAt
  have h₂ := ((isSmoothAlongFibres_axisZoom p hF).hasFDerivAt (q := (x, s, r))
    (mem_univ _)).const_mul c
  have he := (h₁.add h₂).congr_of_eventuallyEq
    (f₁ := fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r))
    (.of_forall fun y ↦ by
      change _ = F (axisPart p y, s) + c * axisZoom p F (y, s, r)
      rw [axisPart_apply])
  rw [he.fderiv]
  simp [axisPart_apply, hv, fibreDeriv_axisZoom_cross p hF x s r hv]

/-- Its second derivative across the axis is that of the function, multiplied by the factor. -/
theorem fderiv_fderiv_axisZoom_add (x : Coord N) {v w : Coord N} (hv : v p = 0) (hw : w p = 0) :
    fderiv ℝ (fderiv ℝ fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r))
        x v w =
      c * fibreDeriv (fibreDeriv F) (Pi.single p (x p) + axisCross p (r • x), s) v w := by
  set f := fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r)
  have hf : ContDiff ℝ ∞ f := contDiff_axisZoom_add hF s r c
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
    ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x).hasFDerivAt
      ).comp_hasDerivAt_of_eq 0 hline (by simp)
  have hS := isSmoothAlongFibres_zoom (isSmoothAlongFibres_axisSlice p hF)
  have h₂ := (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
    ((hS.fibreDeriv isOpen_univ).hasFDerivAt (q := (x, (x p, s), r)) (mem_univ _))
      ).comp_hasDerivAt_of_eq 0 hline (by simp)).const_mul c
  have e := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [comp_apply, ContinuousLinearMap.apply_apply]
    rw [fderiv_axisZoom_add hF s r c (x + t • v) hw]
    simp [hv]))
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.apply_apply] at e
  rw [e, fibreDeriv_fibreDeriv_zoom_of_mem isOpen_univ (fun _ _ _ _ ↦ trivial)
    (isSmoothAlongFibres_axisSlice p hF) (fibreDeriv_axisSlice_zero p hF hA (x p) s) (mem_univ _),
    fibreDeriv_fibreDeriv_axisSlice p hF,
    axisCross_eq_self p hv, axisCross_eq_self p hw]

omit hA in
/-- Its restriction to the axis is that of the function. -/
theorem axisRestriction_axisZoom_add :
    axisRestriction (fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r)) p =
      axisRestriction (fun y ↦ F (y, s)) p :=
  funext fun X ↦ by simp [axisRestriction, axisZoom_single p hF]

/-- **The last time of a stage has a fold along the axis.** -/
theorem isAxisFunction_axisZoom (hc : 0 < c) :
    IsAxisFunction
      (fun y : Coord N ↦ F (Pi.single p (y p), s) + c * axisZoom p F (y, s, r)) p where
  neg x v hv h := by
    rw [fderiv_fderiv_axisZoom_add hF hA s r c x (h p le_rfl) (h p le_rfl)]
    exact mul_neg_of_pos_of_neg hc ((hA s).neg _ v hv h)
  pos x v hv h := by
    rw [fderiv_fderiv_axisZoom_add hF hA s r c x (h p le_rfl) (h p le_rfl)]
    exact mul_pos hc ((hA s).pos _ v hv h)
  axis X v hv := by
    rw [fderiv_axisZoom_add hF s r c _ hv, Pi.single_eq_same,
      fibreDeriv_zoom_axisSlice_single p hF hA]
    simp
  third X := by
    rw [axisRestriction_axisZoom_add hF]
    exact (hA s).third X

end Zoom

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) {R : Type} [TopologicalSpace R] [T2Space R]
  {S : BlowStage (Canon.TopologicalSimplex a.len) R}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k}
  (hA : (C.shrinkPatches S D).IsPlaced (D.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, R))

variable (S) in
/-- The last time of a stage. -/
def shrinkFunc (q : Coord (j + 2) × Canon.TopologicalSimplex b.len) : ℝ :=
  C.func (Pi.single p (q.1 p), S.base (g q.2)) +
    S.factor (g q.2) * axisZoom p C.func (q.1, S.base (g q.2), S.scale (g q.2))

variable (S) in
omit [T2Space R] in
/-- The axis stays in place: its times are the old ones. -/
theorem scaledTimes_single {q : Coord (j + 2) × R} (hax : q.1 = Pi.single p (q.1 p))
    (hq : (q.1, S.base q.2) ∈ C.dom) :
    scaledTimes p (fun x ↦ (C.map x).2) C.func (S.lift q) = (C.map (q.1, S.base q.2)).2 := by
  obtain ⟨u, w⟩ := q
  dsimp only at hax hq
  have hs : axisScale p (S.scale w) u = u := by
    rw [axisScale_apply, hax, axisCross_single, smul_zero, add_zero, Pi.single_eq_same]
  funext r
  rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
  · have hz : axisZoom p C.func (u, S.base w, S.scale w) = 0 := by
      rw [hax]
      exact axisZoom_single p C.smooth _ _ _
    rw [IsAxisPatch.scaledTimes_last, C.time_last _ hq]
    simp only [BlowStage.lift, hz, mul_zero, add_zero, ← hax]
  · have h0 : rowPart p u r = 0 := by
      rw [rowPart_congr p (v := 0) fun i hi ↦ by rw [hax]; simp [hi.ne]]
      simp
    rw [IsAxisPatch.scaledTimes_of_ne hr]
    simp only [BlowStage.lift, hs, h0, mul_zero, add_zero]

/-- At a point of the family the frame and the label are those of the stage. -/
theorem frame_eq {q : Coord (j + 2) × Canon.TopologicalSimplex b.len}
    (hq : (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom)
    (x : (C.shrinkFamily hA g).family.total)
    (hx : inclPoint (blowCoords j C.size) (blowParam p C.map C.func S (q.1, g q.2), q.2) = x.1) :
    (∀ M : Fin (j + 2) → Coord (j + 2), (∀ i, inclLinear (j + 2) (blowCoords j C.size)
        (fibreDeriv (fun z ↦ blowParam p C.map C.func S (z.1, g z.2)) q (M i)) =
          (value (C.shrinkFamily hA g) x).1 i) → M = C.shrinkFrame S (q.1, g q.2)) ∧
      (value (C.shrinkFamily hA g) x).2 =
        (coordinateValue σ C.map (axisScale p (S.scale (g q.2)) q.1, S.base (g q.2))).2 := by
  obtain ⟨u, t⟩ := q
  have hxs : x.1.2 = t := by rw [← hx, inclPoint_eq]
  have h := C.value_shrinkFamily hA g x (u := u) (by rw [hxs]; exact hq)
    (by rw [← hx, inclPoint_eq])
  rw [hxs] at h
  refine ⟨fun M hM ↦ funext fun i ↦ injective_fibreDeriv_blowParam C.isAxisPatch C.isPatch.smooth
    C.isPatch.injective_fibreDeriv (z := (u, g t)) hq.1
      (LeftInverse.injective projLinear_inclLinear ?_), (congrArg Prod.snd h :)⟩
  exact (hM i).trans (congrFun (congrArg Prod.fst h) i)

/-- **The data on the axis**: the Hessian is multiplied by the factor, with the second derivative
along the axis divided by it, and the cubic term, the labels and the rows are the old ones. -/
theorem axisJet_shrink {q : Coord (j + 2) × Canon.TopologicalSimplex b.len}
    (hq : (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom)
    (hax : q.1 = Pi.single p (q.1 p)) (x : (C.shrinkFamily hA g).family.total)
    (hx : inclPoint (blowCoords j C.size) (blowParam p C.map C.func S (q.1, g q.2), q.2) = x.1)
    {M : Fin (j + 2) → Coord (j + 2)}
    (hM : ∀ i, inclLinear (j + 2) (blowCoords j C.size)
      (fibreDeriv (fun z ↦ blowParam p C.map C.func S (z.1, g z.2)) q (M i)) =
        (value (C.shrinkFamily hA g) x).1 i)
    (c : ℝ) {J J₀ : CriticalData (j + 1 + 1)}
    (hJ : J = ofJet (axisJet (fun y ↦ C.shrinkFunc S g (y, q.2)) p (q.1 p)
      ((ContinuousLinearMap.snd ℝ (Fin (blowCoords j C.size) → ℝ) (Coord (j + 1 + 1))).comp
        (fibreDeriv (fun z ↦ blowParam p C.map C.func S (z.1, g z.2)) q)) M
      (value (C.shrinkFamily hA g) x).2 c))
    (hJ₀ : J₀ = ofJet (C.axisData (q.1 p, S.base (g q.2)) (c / S.factor (g q.2)))) :
    (∀ u v, J.hessian u v = S.factor (g q.2) * J₀.hessian u v) ∧ J.label = J₀.label ∧
      J.cubic = J₀.cubic ∧
      ∀ u (i : Fin ((p : ℕ) + 1)), J.slope u (rowDir i) = J₀.slope u (rowDir i) := by
  obtain ⟨u, t⟩ := q
  obtain ⟨hMf, hlab⟩ := C.frame_eq hA g hq x hx
  dsimp only at hq hax hM hJ hJ₀ hlab ⊢
  have hold : axisLine p (u p, S.base (g t)) = u := hax.symm
  have hM' : M = coordinateFrame σ C.map (axisLine p (u p, S.base (g t)), S.base (g t)) := by
    rw [hold]
    exact (hMf M hM).trans (blowFrame_single p _ hax)
  have hlab' : (value (C.shrinkFamily hA g) x).2 =
      (coordinateValue σ C.map (axisLine p (u p, S.base (g t)), S.base (g t))).2 := by
    rw [hold]
    rw [hlab, show axisScale p (S.scale (g t)) u = u by
      rw [axisScale_apply, hax, axisCross_single, smul_zero, add_zero, Pi.single_eq_same]]
  have hl := (zero_lt_one.trans_le (S.one_le_factor (g t)))
  set f : Coord (j + 2) → ℝ := fun y ↦ C.shrinkFunc S g (y, t) with hf_def
  set f₀ : Coord (j + 2) → ℝ := fun y ↦ C.func (y, S.base (g t))
  have hres : axisRestriction f p = axisRestriction f₀ p :=
    axisRestriction_axisZoom_add (N := j + 2) C.smooth (S.base (g t)) (S.scale (g t))
      (S.factor (g t))
  have hf : ContDiff ℝ 2 f := (contDiff_axisZoom_add (N := j + 2) (p := p) C.smooth
    (S.base (g t)) (S.scale (g t)) (S.factor (g t))).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hf₀ : ContDiff ℝ 2 f₀ := (contDiff_member C.smooth _).of_le (WithTop.coe_le_coe.2 le_top)
  have hfold : IsAxisFunction f p :=
    isAxisFunction_axisZoom C.smooth C.axis (S.base (g t)) (S.scale (g t)) _ hl
  have hH : ∀ v w, fderiv ℝ (fderiv ℝ f) (Pi.single p (u p)) v w =
      S.factor (g t) * (fderiv ℝ (fderiv ℝ f₀) (Pi.single p (u p)) v w -
        v p * w p * deriv (deriv (axisRestriction f₀ p)) (u p)) +
      v p * w p * deriv (deriv (axisRestriction f p)) (u p) := fun v w ↦ by
    rw [hfold.hessian_eq hf, (C.axis (S.base (g t))).hessian_eq hf₀, add_sub_cancel_right]
    congr 1
    refine (fderiv_fderiv_axisZoom_add C.smooth C.axis (S.base (g t)) (S.scale (g t))
      (S.factor (g t)) (Pi.single p (u p)) (Function.update_self p 0 v)
      (Function.update_self p 0 w)).trans ?_
    rw [Pi.single_eq_same, map_smul, axisCross_single, smul_zero, add_zero]
    rfl
  subst hJ hJ₀ hM'
  refine ⟨fun v w ↦ ?_, hlab', funext fun v ↦ ?_, fun v i ↦ ?_⟩
  · refine (axisJet_hessian v w).trans (Eq.trans ?_ (congrArg _ (axisJet_hessian v w)).symm)
    rw [hH]
    field_simp
    ring
  · refine (axisJet_cubic v).trans (Eq.trans ?_ (axisJet_cubic v).symm)
    rw [hres]
  · set y := frameMap (coordinateFrame σ C.map (axisLine p (u p, S.base (g t)), S.base (g t))) v
    change (fibreDeriv (fun z ↦ blowParam p C.map C.func S (z.1, g z.2)) (u, t) y).2 (rowDir i) =
      (fibreDeriv C.map (axisLine p (u p, S.base (g t)), S.base (g t)) y).2 (rowDir i)
    rw [hold]
    change (fibreDeriv (blowParam p C.map C.func S) (u, g t) y).2 (rowDir i) = _
    have hu : (u, S.base (g t)) ∈ C.dom := by rw [hax]; exact hq.1.1
    rw [fibreDeriv_blowParam_snd C.isAxisPatch C.isPatch.smooth hq.1,
      ← fibreDeriv_snd_apply C.isPatch.smooth hu]
    generalize hr : (rowDir i : Fin (j + 1 + 1)) = r
    have hrv : (r : ℕ) = j + 1 + (i : ℕ) - ((p : ℕ) + 1) := by rw [← hr]; rfl
    have hlt := i.isLt
    rcases Nat.lt_or_ge (r : ℕ) j with h | h
    · have h' : j ≤ (r : ℕ) + p := by omega
      simp only [BlowStage.lift]
      rw [C.isAxisPatch.fibreDeriv_scaledTimes_row hq.1 h h',
        C.isAxisPatch.fibreDeriv_row hu hq.1.1 h h']
    · obtain rfl : r = (Fin.last j).castSucc := Fin.ext (by simp; omega)
      simp only [BlowStage.lift]
      rw [C.isAxisPatch.fibreDeriv_scaledTimes_pen hq.1, C.isAxisPatch.fibreDeriv_pen hu]

variable
  (hQ : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
    (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
      (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) → Q J → Q J')
  (hstar : IsStarFold (lastTwoGrid D) C.profile fun s ↦
    {X | X ∈ C.foldSet s ∧ (C.map (axisLine p (X, s), s)).2 ∈ D.span s})
include hQ

/-- **The patch of a stage has the form of a birth.** -/
theorem isBirthChart_shrink :
    IsBirthChart (n := j + 1) p Q (C.shrinkFamily hA g) univ
      {q | (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom}
      (fun q ↦ blowParam p C.map C.func S (q.1, g q.2)) (C.shrinkFunc S g)
      (fun z ↦ C.shift (z.1, S.base (g z.2))) where
  isPatch := C.isPatchOf_shrinkFamily hA g
  smooth := by
    have h₀ : IsSmoothAlongFibres
        (fun z : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
          C.func (z.1, S.base (g z.2))) univ :=
      (C.smooth.pullback (S.base.continuous.comp g.continuous)).mono fun _ _ ↦ trivial
    have h₁ := h₀.comp (IsSmoothAlongFibres.of_contDiff
      (g := fun u : Coord (j + 2) ↦ (Pi.single p (u p) : Coord (j + 2)))
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (j + 2) ↦ ℝ) ∞ p).comp
        (contDiff_apply ℝ ℝ p))) isOpen_univ isOpen_univ (mapsTo_univ _ _)
    have h₂ : IsSmoothAlongFibres (fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦
        axisZoom p C.func (q.1, S.base (g q.2), S.scale (g q.2))) univ :=
      ((isSmoothAlongFibres_axisZoom p C.smooth).pullback
      (by fun_prop : Continuous fun t : Canon.TopologicalSimplex b.len ↦
        (S.base (g t), S.scale (g t)))).mono fun _ _ ↦ trivial
    refine (h₁.add (IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 * z.2)
      (contDiff_fst.mul contDiff_snd) ((IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (j + 2) × ℝ ↦ z.2) contDiff_snd
        (S.factor.continuous.comp g.continuous) univ).prodMk h₂) isOpen_univ)).congr isOpen_univ
      fun q _ ↦ rfl
  smooth_shift := (C.form.smooth_shift.pullback (S.base.continuous.comp g.continuous)).mono
    fun _ _ ↦ trivial
  isAxisFunction t := isAxisFunction_axisZoom C.smooth C.axis (S.base (g t)) (S.scale (g t)) _
    (zero_lt_one.trans_le (S.one_le_factor (g t)))
  shift_axis z := C.form.shift_axis _
  last q _ := by
    simp only [blowParam]
    exact IsAxisPatch.scaledTimes_last
  row q hq i hi := by
    simp only [blowParam]
    generalize hr : (rowDir i : Fin (j + 1 + 1)) = r
    have hrv : (r : ℕ) = j + 1 + (i : ℕ) - ((p : ℕ) + 1) := by rw [← hr]; rfl
    have hlt := i.isLt
    rcases Nat.lt_or_ge (r : ℕ) j with h | h
    · have h' : j ≤ (r : ℕ) + p := by omega
      have e := C.form.row _ hq.1.1 i hi
      have hne : (i.castLE p.isLt : Fin (j + 2)) ≠ p := fun e₀ ↦ by
        have := congrArg Fin.val e₀
        simp at this
        omega
      dsimp only [BlowStage.lift] at e
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, zero_add, hr] at e
      rw [C.isAxisPatch.scaledTimes_row hq.1 h h']
      simp only [BlowStage.lift]
      rw [e, rowPart_apply p h h']
      congr 2
      exact congrArg q.1 (Fin.ext (by simp; omega))
    · obtain rfl : r = (Fin.last j).castSucc := Fin.ext (by simp; omega)
      have hp : (i.castLE p.isLt : Fin (j + 2)) = p :=
        Fin.ext (by simp only [Fin.val_castLE]; simp at hrv; omega)
      rw [C.isAxisPatch.scaledTimes_pen hq.1, hp, C.form.shift_axis, add_zero]
      rfl
  data q hq hax x hx M hM c hc := by
    obtain ⟨hH, hl, hK, hS⟩ := C.axisJet_shrink hA g hq hax x hx hM c rfl rfl
    have h1 := S.one_le_factor (g q.2)
    refine hQ (zero_lt_one.trans_le h1) hH hl hK hS (C.mem_axisData ?_ ?_)
    · exact hq.1.1
    · simp only [shrinkFunc] at hc
      rw [axisRestriction_axisZoom_add (F := C.func) C.smooth] at hc
      rw [profileSecond]
      have hs : uIcc 0 (deriv (deriv fun X ↦ C.profile (X, S.base (g q.2))) (q.1 p)) =
          uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ C.func (y, S.base (g q.2))) p))
            (q.1 p)) := rfl
      rw [hs]
      rw [mem_uIcc] at hc ⊢
      have h0 := zero_lt_one.trans_le h1
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨div_nonneg h₁ h0.le, (div_le_self h₁ h1).trans h₂⟩
      · refine Or.inr ⟨h₁.trans ?_, div_nonpos_of_nonpos_of_nonneg h₂ h0.le⟩
        rw [le_div_iff₀ h0]
        nlinarith

omit [T2Space R] hQ in
/-- The axis of a stage lies where the old one has its times over the squeezed intervals. -/
theorem mem_shrink_axis_iff (t : Canon.TopologicalSimplex b.len) (X : ℝ) :
    (axisLine p (X, t), g t) ∈ blowSpan p C.map C.func S D C.dom ↔
      X ∈ C.foldSet (S.base (g t)) ∧
        (C.map (axisLine p (X, S.base (g t)), S.base (g t))).2 ∈ D.span (S.base (g t)) := by
  have hax : axisLine p (X, t) = Pi.single p (axisLine p (X, t) p) := by
    rw [axisLine, Pi.single_eq_same]
  have hs : axisScale p (S.scale (g t)) (axisLine p (X, t)) = axisLine p (X, t) := by
    rw [axisScale_apply, axisLine, axisCross_single, smul_zero, add_zero, Pi.single_eq_same]
  have e := fun h : (axisLine p (X, t), S.base (g t)) ∈ C.dom ↦
    C.scaledTimes_single S (q := (axisLine p (X, t), g t)) hax h
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    dsimp only [BlowStage.lift] at h₂
    rw [hs] at h₂
    exact ⟨h₂, by have := e h₂; dsimp only [axisLine] at this h₃ ⊢; rw [← this]; exact h₃⟩
  · rintro ⟨h₁, h₂⟩
    have e₁ := e h₁
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [BlowStage.lift]
      rw [← hax]
      exact h₁
    · dsimp only [BlowStage.lift]
      rw [hs]
      exact h₁
    · dsimp only at e₁ ⊢
      rw [e₁]
      exact h₂

include hstar

/-- **The chart of a stage.** -/
def shrinkChart : BirthChart p Q (C.shrinkFamily hA g) where
  size := blowCoords j C.size
  dom := _
  map := _
  func := _
  shift := _
  form := C.isBirthChart_shrink hA g hQ
  star := by
    have hI : (fun t ↦ {X | (X, t) ∈ axisSet
          {q | (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom}
          (axisLine p)}) =
        fun t ↦ {X | X ∈ C.foldSet (S.base (g t)) ∧
          (C.map (axisLine p (X, S.base (g t)), S.base (g t))).2 ∈ D.span (S.base (g t))} :=
      funext fun t ↦ Set.ext fun X ↦ C.mem_shrink_axis_iff (D := D) g t X
    have hμ : axisProfile p (C.shrinkFunc S g) = fun z ↦ C.profile (z.1, S.base (g z.2)) :=
      funext fun z ↦ congrFun (axisRestriction_axisZoom_add C.smooth _ _ _) z.1
    rw [hI, hμ]
    exact
      { isOpen := hstar.isOpen.preimage
          (f := fun z : ℝ × Canon.TopologicalSimplex b.len ↦ (z.1, S.base (g z.2))) (by fun_prop)
        subset := fun t X hX ↦ hstar.subset _ hX
        closed := fun t ↦ hstar.closed _
        avoid := fun t ↦ hstar.avoid _
        exists_level := fun t ↦ hstar.exists_level _
        unique := fun t ↦ hstar.unique _
        rise := fun t ↦ hstar.rise _ }

/-- The values along the fold of a stage are the old ones. -/
theorem profile_shrinkChart (t : Canon.TopologicalSimplex b.len) (X : ℝ) :
    (C.shrinkChart hA g hQ hstar).profile (X, t) =
      C.profile (X, S.base (g t)) :=
  congrFun (axisRestriction_axisZoom_add C.smooth _ _ _) X

/-- **A stage keeps allowed data with slopes at births.** -/
theorem hasCriticalPointsIn_shrinkChart
    (hQa : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (h : HasCriticalPointsIn
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) σ) :
    HasCriticalPointsIn
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ))
      (C.shrinkFamily hA g) := by
  have hK := (isOpenCondition_isAllowed (n := j + 1) ((p : ℕ) + 1)).isKernelDetermined.and
    (isKernelDetermined_isBirthSlope (n := j + 1) (p : ℕ))
  intro x
  obtain ⟨q, hq, hx⟩ := (C.shrinkChart hA g hQ hstar).exists_eq x
  set C' := C.shrinkChart hA g hQ hstar
  refine (C'.isPatch.isCriticalIn_iff_axisJet C'.smooth C'.axis C'.time_last hq hx hK).2
    fun hax hd ↦ ?_
  obtain rfl : x = ⟨_, (C'.isPatch.mem_inter hq).2⟩ := Subtype.ext hx.symm
  have hM := C'.isPatch.fibreDeriv_frame hq
  obtain ⟨u, t⟩ := q
  set s := S.base (g t)
  have hdom : (axisLine p (u p, s), s) ∈ C.dom := hq.1.1
  have hres : axisRestriction (fun y ↦ C'.func (y, t)) p =
      axisRestriction (fun y ↦ C.func (y, s)) p :=
    axisRestriction_axisZoom_add (N := j + 2) C.smooth s (S.scale (g t)) (S.factor (g t))
  have hp : axisLine p (u p, s) p = u p :=
    Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p _
  have hd₀ := (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hdom rfl hK).1
    (h ⟨_, (C.isPatch.mem_inter hdom).2⟩)
  have hold : (ofJet (C.axisData (u p, s) (C.profileSecond (u p, s)))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (C.axisData (u p, s) (C.profileSecond (u p, s)))).IsBirthSlope (p : ℕ) := by
    have := hd₀ (by dsimp only; rw [hp]; rfl)
      (by dsimp only; rw [hp]; rw [hres] at hd; exact hd)
    dsimp only at this
    rw [← C.isPatch.coordinateValue_eq hdom, hp] at this
    exact this
  obtain ⟨hH, hl, hCu, hS⟩ :=
    C.axisJet_shrink hA g hq hax _ rfl hM
      (deriv (deriv (axisRestriction (fun y ↦ C'.func (y, t)) p)) (u p)) rfl rfl
  have h1 := zero_lt_one.trans_le (S.one_le_factor (g t))
  by_cases h0 : deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) (u p) = 0
  · have e : deriv (deriv (axisRestriction (fun y ↦ C'.func (y, t)) p)) (u p) /
        S.factor (g t) = C.profileSecond (u p, s) := by
      rw [hres, h0, zero_div]
      exact h0.symm
    rw [e] at hH hl hCu hS
    exact ⟨hold.1.of_smul_hessian h1 hH hl hCu, hold.2.of_smul_hessian h1 hH hl hCu hS⟩
  · -- off the births the Hessian has no kernel
    have hli : LinearIndependent ℝ (coordinateFrame (C.shrinkFamily hA g) C'.map (u, t)) :=
      (C'.isPatch.isFrameChart_planeChart hq rfl hM).2
    set f : Coord (j + 2) → ℝ := fun y ↦ C'.func (y, t)
    have hf : ContDiff ℝ 2 f := ((contDiff_iff_contDiffAt (f := f)).2 fun y ↦
      C'.smooth.1 (y, t) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    refine ⟨hQa _ (C'.form.data (u, t) hq hax _ rfl _ hM _ right_mem_uIcc),
      fun _ _ _ v _ _ hv₁ hker ↦ absurd hv₁ ?_⟩
    set y := frameMap (coordinateFrame (C.shrinkFamily hA g) C'.map (u, t)) v with hy
    have hyw : ∀ w, fderiv ℝ (fderiv ℝ f) (Pi.single p (u p)) y w = 0 := fun w ↦ by
      obtain ⟨w', rfl⟩ := (bijective_frameMap hli).2 w
      have e := (axisJet_hessian v w').symm.trans (hker w')
      simpa using e
    have hyp : y p = 0 := by
      have e := hyw (Pi.single p 1)
      rw [(C'.axis t).hessian_eq hf, Pi.single_eq_same, mul_one,
        show Function.update (Pi.single p (1 : ℝ) : Coord (j + 2)) p 0 = 0 from
          funext fun i ↦ by rcases eq_or_ne i p with rfl | hi <;> simp [*], map_zero, zero_add,
        hres] at e
      exact (mul_eq_zero.1 e).resolve_right h0
    have hy0 : y = 0 := (C'.axis t).eq_zero_of_hessian hf (u p) hyp fun w _ ↦ hyw w
    obtain rfl : v = 0 :=
      (bijective_frameMap hli).1 ((hy.symm.trans hy0).trans (map_zero _).symm)
    simp

end BirthChart

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) {s : Canon.TopologicalSimplex a.len} {X : ℝ}

/-- A point of the fold without rise, or at a level inside an interval, has its times over the
squeezed intervals. -/
theorem map_mem_span_squeezed (hX : X ∈ C.foldSet s)
    (h : deriv (fun Y ↦ C.profile (Y, s)) X ≤ 0 ∨ ∃ l, C.profile (X, s) ∈
      Ioo ((starSqueezedGrid (gridOf σ.family.intervals) C.starProfile).lo (lastDirections j 1) l s)
        ((starSqueezedGrid (gridOf σ.family.intervals) C.starProfile).hi (lastDirections j 1) l
          s)) :
    (C.map (axisLine p (X, s), s)).2 ∈
      (starSqueezedGrid (gridOf σ.family.intervals) C.starProfile).span s := by
  have e := fun r i ↦ starSqueezeGrid_one (gridOf σ.family.intervals) C.starProfile r i s
  have h' := C.axisPoint_mem_span (s, 1) hX (h.imp_right fun ⟨l, hl⟩ ↦ ⟨l,
    (DFunLike.congr_fun (starSqueezeGrid_lastTwo _ C.starProfile 1 l).1 (s, 1)).symm.trans_lt
      ((e (lastDirections j 1) l).1.trans_lt hl.1),
    (hl.2.trans_eq (e (lastDirections j 1) l).2.symm).trans_eq
      (DFunLike.congr_fun (starSqueezeGrid_lastTwo _ C.starProfile 1 l).2 (s, 1))⟩)
  have e₂ : (C.axisPoint (X, s)).2 = (C.map (axisLine p (X, s), s)).2 := by
    simp only [axisPoint, inclPoint_eq]
    rfl
  intro r
  have := h' r
  rw [(e r 0).1, (e r (Fin.last _)).2, e₂] at this
  exact this

/-- **The fold over the squeezed intervals is a star.** -/
theorem isStarFold_squeezed :
    IsStarFold (lastTwoGrid (starSqueezedGrid (gridOf σ.family.intervals) C.starProfile))
      C.profile fun s ↦ {X | X ∈ C.foldSet s ∧ (C.map (axisLine p (X, s), s)).2 ∈
        (starSqueezedGrid (gridOf σ.family.intervals) C.starProfile).span s} := by
  set D := starSqueezedGrid (gridOf σ.family.intervals) C.starProfile with hD
  have hsq := C.isAxisSqueeze
  have hax : ∀ {s X}, X ∈ C.foldSet s →
      (C.map (axisLine p (X, s), s)).2 (Fin.last j).castSucc = X ∧
        (C.map (axisLine p (X, s), s)).2 (Fin.last (j + 1)) = C.profile (X, s) := fun hX ↦
    ⟨(C.time_axis _ hX).trans (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p _),
      C.time_last _ hX⟩
  have hlev : ∀ {s l v}, v ∈ Ioo (D.lo (lastDirections j 1) l s) (D.hi (lastDirections j 1) l s) →
      v ∈ Ioo ((lastTwoGrid (gridOf σ.family.intervals)).lo 1 l s)
        ((lastTwoGrid (gridOf σ.family.intervals)).hi 1 l s) := fun {s l v} hv ↦ by
    have h := StarProfile.squeezeGrid_levels (C := C.starProfile) (z := (s, 1)) l
    have e := starSqueezeGrid_lastTwo (gridOf σ.family.intervals) C.starProfile 1 l
    have e₁ :=
      starSqueezeGrid_one (gridOf σ.family.intervals) C.starProfile (lastDirections j 1) l s
    rw [hD, ← e₁.1, ← e₁.2, e.1, e.2] at hv
    exact ⟨h.1.trans_lt hv.1, hv.2.trans_le h.2⟩
  refine
    { isOpen := ?_
      subset := fun s X hX r ↦ ?_
      closed := fun s X ⟨hcl, hspan⟩ ↦ ?_
      avoid := fun s X hX i ↦ ?_
      exists_level := fun s l v hv ↦ ?_
      unique := fun s l v hv X hX Y hY ↦ C.star.unique s l v (hlev hv) X hX.1 Y hY.1
      rise := fun s l v hv X hX ↦ C.star.rise s l v (hlev hv) X hX.1 }
  · have hO : IsOpen {q : Coord (j + 2) × Canon.TopologicalSimplex a.len | q.1 ∈ D.span q.2} := by
      change IsOpen {q : Coord (j + 2) × Canon.TopologicalSimplex a.len |
        ∀ r, q.1 r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last _) q.2)}
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun r ↦ ?_
      have hc : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦ q.1 r :=
        (continuous_apply r).comp continuous_fst
      exact (isOpen_lt ((D.lo r 0).continuous.comp continuous_snd) hc).inter
        (isOpen_lt hc ((D.hi r (Fin.last (k r))).continuous.comp continuous_snd))
    exact ((C.isPatch.smooth.continuousOn.snd.prodMk continuousOn_snd).isOpen_inter_preimage
      C.isPatch.isOpen hO).preimage
        (f := fun z : ℝ × Canon.TopologicalSimplex a.len ↦ (axisLine p z, z.2))
        ((continuous_axisLine p).prodMk continuous_snd)
  · match r with
    | 0 =>
      have := hX.2 (Fin.last j).castSucc
      rw [(hax hX.1).1] at this
      exact this
    | 1 =>
      have := hX.2 (Fin.last (j + 1))
      rw [(hax hX.1).2] at this
      exact this
  · have hX : X ∈ C.foldSet s := C.star.closed s ⟨closure_mono (fun Y hY ↦ hY.1) hcl, fun r ↦
      Ioo_subset_Ioo (hsq.span_subset _ s).1 (hsq.span_subset _ s).2 (hspan r)⟩
    refine ⟨hX, fun r ↦ ?_⟩
    induction r using direction_cases with
    | h₀ r =>
      have hr : ((r.castSucc.castSucc : Fin (j + 2)) : ℕ) < j := r.2
      rw [(hsq.lower _ hr 0 s).1, (hsq.lower _ hr (Fin.last _) s).2]
      exact C.isPatch.mem_box (q := (axisLine p (X, s), s)) hX _
    | h₁ => exact (hax hX).1.symm ▸ hspan 0
    | h₂ => exact (hax hX).2.symm ▸ hspan 1
  · have h₀ := hX.2 (Fin.last j).castSucc
    have h₁ := hX.2 (Fin.last (j + 1))
    rw [(hax hX.1).1] at h₀
    rw [(hax hX.1).2] at h₁
    exact hsq.first s X h₀ h₁ i
  · obtain ⟨X, hX, eX⟩ := C.star.exists_level s l v (hlev hv)
    exact ⟨X, ⟨hX, C.map_mem_span_squeezed hX (Or.inr ⟨l, by
      rw [show C.profile (X, s) = v from eX]; exact hv⟩)⟩, eX⟩

end BirthChart

/-- The condition of the form passes to positive multiples of the Hessian. -/
theorem axisStep_of_smul_hessian {n i : ℕ} ⦃J J' : CriticalData (n + 1)⦄ ⦃c : ℝ⦄ (hc : 0 < c)
    (hH : ∀ u v, J'.hessian u v = c * J.hessian u v) (hl : J'.label = J.label)
    (hC : J'.cubic = J.cubic)
    (hS : ∀ u (l : Fin (i + 1)), J'.slope u (rowDir l) = J.slope u (rowDir l))
    (h : J.IsAllowed (i + 1) ∧ J.IsAxisSlope i) : J'.IsAllowed (i + 1) ∧ J'.IsAxisSlope i :=
  ⟨h.1.of_smul_hessian hc hH hl hC, h.2.of_smul_hessian hc hH hl hC hS⟩

end CobordismGeneral.Generation
