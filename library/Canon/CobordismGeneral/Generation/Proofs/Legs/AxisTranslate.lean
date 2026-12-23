import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisSweep

/-!
# Moving a point of the axis of a model to time zero

Times moved by continuous amounts in each direction but the last give a model again: the intervals
and the lower times move back by them and the coordinate of the axis is read from the moved point.
The jet at a point of the axis is that at the point it comes from, so models of births stay models
of births, the fold stays the moved fold, and models which agree up to a change still do.

## Main definitions

* `CobordismGeneral.Generation.offsetGrid`: moved intervals.
* `CobordismGeneral.Generation.AxisModel.translate`, `translation`: the moved model, and the
  deformation to it.

## Main results

* `CobordismGeneral.Generation.IsAxisBirth.translate`, `IsAxisBirth.translation`.
* `CobordismGeneral.Generation.IsAxisBirth.mem_spanFold_translate`: the moved fold.
* `CobordismGeneral.Generation.IsAxisChange.translate`: naturality.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ}

/-- The intervals moved back by `o`. -/
def offsetGrid (D : MovingGrid P k) (o : Fin (j + 2) → C(P, ℝ)) : MovingGrid P k where
  lo r i := D.lo r i - o r
  hi r i := D.hi r i - o r
  lo_lt_hi r i s := sub_lt_sub_right (D.lo_lt_hi r i s) _
  monotone_lo r s _ _ h := sub_le_sub_right (D.monotone_lo r s h) _
  monotone_hi r s _ _ h := sub_le_sub_right (D.monotone_hi r s h) _

/-- A moved left end. -/
@[simp]
theorem offsetGrid_lo (D : MovingGrid P k) (o : Fin (j + 2) → C(P, ℝ)) (r : Fin (j + 2))
    (i : Fin (k r + 1)) (s : P) : (offsetGrid D o).lo r i s = D.lo r i s - o r s :=
  rfl

/-- A moved right end. -/
@[simp]
theorem offsetGrid_hi (D : MovingGrid P k) (o : Fin (j + 2) → C(P, ℝ)) (r : Fin (j + 2))
    (i : Fin (k r + 1)) (s : P) : (offsetGrid D o).hi r i s = D.hi r i s - o r s :=
  rfl

/-- The amounts by which times move: `c` in the time before the last, `a` below it. -/
def timeOffset (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) : Fin (j + 2) → C(P, ℝ) :=
  Fin.snoc (fun r ↦ if r = Fin.last j then c else a r) 0

/-- The last time does not move. -/
@[simp]
theorem timeOffset_last (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) :
    timeOffset c a (Fin.last (j + 1)) = 0 :=
  Fin.snoc_last ..

/-- A lower time. -/
@[simp]
theorem timeOffset_castSucc (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) (r : Fin (j + 1)) :
    timeOffset c a r.castSucc = if r = Fin.last j then c else a r :=
  Fin.snoc_castSucc ..

namespace AxisModel

variable (A : AxisModel P k m) (p : Fin (j + 2)) (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ))

/-- The model with the point `c` of the axis and the lower times `a` moved to time zero, for a model
in the coordinates of its chart, as models of births are.  The positions and the shear are read at
the point moved by `c` in the direction `p`: this is along the axis if `coords` is the identity, and
need not be for other coordinates. -/
def translate : AxisModel P k m where
  grid := offsetGrid A.grid (timeOffset c a)
  centre := A.centre
  left := A.left - c
  right := A.right - c
  coords := A.coords
  shift z r := A.shift (z.1 + c z.2, z.2) r - a r z.2
  profile z := A.profile (z.1 + c z.2, z.2)
  form z := A.form (z.1 + c z.2, z.2)
  size := A.size
  place q := A.place (q.1 + Pi.single p (c q.2), q.2)
  frame z := A.frame (z.1 + c z.2, z.2)
  tilt q := A.tilt (q.1 + Pi.single p (c q.2), q.2)
  label z := A.label (z.1 + c z.2, z.2)
  colour := A.colour

/-- The deformation moving the point `c` of the axis and the lower times `a` to time zero, again for
a model in the coordinates of its chart. -/
def translation : AxisModel (P × I) k m :=
  (A.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).translate p
    ⟨fun z ↦ (z.2 : ℝ) * c z.1, by fun_prop⟩ fun r ↦ ⟨fun z ↦ (z.2 : ℝ) * a r z.1, by fun_prop⟩

/-- The closed span of the moved time before the last. -/
theorem mem_axisSpan_translate {X : ℝ} {s : P} :
    X ∈ (A.translate p c a).axisSpan s ↔ X + c s ∈ A.axisSpan s := by
  simp only [axisSpan, translate, offsetGrid_lo, offsetGrid_hi, timeOffset_castSucc, if_true,
    mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]

/-- The moved fold over the box. -/
theorem mem_spanFold_translate {X : ℝ} {s : P} :
    X ∈ spanFold (lastTwoGrid (A.translate p c a).grid) (A.translate p c a).profile s ↔
      X + c s ∈ spanFold (lastTwoGrid A.grid) A.profile s := by
  simp only [spanFold, mem_ofPred_eq, MovingGrid.span, lastTwoGrid, translate, Fin.forall_fin_two,
    lastDirections, Matrix.cons_val_zero, Matrix.cons_val_one, offsetGrid_lo, offsetGrid_hi,
    timeOffset_castSucc, timeOffset_last, if_true, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt,
    ContinuousMap.zero_apply, add_zero]

/-- The slope of the moved profile. -/
theorem deriv_profile_translate (X : ℝ) (s : P) :
    deriv (fun x ↦ (A.translate p c a).profile (x, s)) X =
      deriv (fun x ↦ A.profile (x, s)) (X + c s) :=
  deriv_comp_add_const (fun x ↦ A.profile (x, s)) (c s) X

/-- The second derivative of the moved profile. -/
theorem profileSecond_translate (X : ℝ) (s : P) :
    (A.translate p c a).profileSecond (X, s) = A.profileSecond (X + c s, s) := by
  simp only [profileSecond]
  rw [show (deriv fun x ↦ (A.translate p c a).profile (x, s)) =
    fun X ↦ deriv (fun x ↦ A.profile (x, s)) (X + c s) from
      funext fun X ↦ A.deriv_profile_translate p c a X s]
  exact deriv_comp_add_const (deriv fun x ↦ A.profile (x, s)) (c s) X

end AxisModel

/-- A straight fold moved along the first time. -/
theorem isStraightFold_translate {k : Fin 2 → ℕ} {D D' : MovingGrid P k} {μ : ℝ × P → ℝ}
    {l r : C(P, ℝ)} (h : IsStraightFold D μ l r) (c : C(P, ℝ))
    (h₀ : ∀ i s, D'.lo 0 i s = D.lo 0 i s - c s ∧ D'.hi 0 i s = D.hi 0 i s - c s)
    (h₁ : ∀ i s, D'.lo 1 i s = D.lo 1 i s ∧ D'.hi 1 i s = D.hi 1 i s) :
    IsStraightFold D' (fun z ↦ μ (z.1 + c z.2, z.2)) (l - c) (r - c) where
  smooth := h.smooth.comp
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ z.1 + z.2)
      (contDiff_fst.add contDiff_snd) (φ := fun s ↦ c s) c.continuous univ)
    isOpen_univ isOpen_univ (mapsTo_univ _ _)
  third s x := by
    refine lt_of_lt_of_eq (h.third s (x + c s)) ?_
    exact (congrFun (iteratedDeriv_comp_add_const 3 (fun x ↦ μ (x, s)) (c s)) x).symm
  inside s := by
    obtain ⟨a₁, a₂, a₃⟩ := h.inside s
    simp only [(h₀ _ s).1, (h₀ _ s).2, ContinuousMap.sub_apply]
    exact ⟨sub_lt_sub_right a₁ _, sub_lt_sub_right a₂ _, sub_lt_sub_right a₃ _⟩
  first s i := (h.first s i).imp
    (fun e ↦ by rw [(h₀ i s).2, ContinuousMap.sub_apply]; linarith)
    fun e ↦ by rw [(h₀ i s).1, ContinuousMap.sub_apply]; linarith
  left s X hX hX' := by
    rw [(h₀ 0 s).1] at hX
    rw [ContinuousMap.sub_apply] at hX'
    obtain ⟨e₁, e₂⟩ := h.left s (X + c s) (by linarith) (by linarith)
    rw [(h₁ 0 s).1]
    exact ⟨e₁, e₂.trans_eq (deriv_comp_add_const (fun x ↦ μ (x, s)) (c s) X).symm⟩
  right s X hX hX' := by
    rw [(h₀ _ s).2] at hX'
    rw [ContinuousMap.sub_apply] at hX
    obtain ⟨e₁, e₂⟩ := h.right s (X + c s) (by linarith) (by linarith)
    rw [(h₁ _ s).2]
    exact ⟨e₁, e₂.trans_eq (deriv_comp_add_const (fun x ↦ μ (x, s)) (c s) X).symm⟩
  rise s X hX i hi := by
    rw [(h₁ i s).1, (h₁ i s).2] at hi
    refine lt_of_lt_of_eq ?_ (deriv_comp_add_const (fun x ↦ μ (x, s)) (c s) X).symm
    exact h.rise s (X + c s) ⟨by linarith [hX.1, ContinuousMap.sub_apply l c s],
      by linarith [hX.2, ContinuousMap.sub_apply r c s]⟩ i hi
  window s X hX hd := by
    replace hd := (deriv_comp_add_const (fun x ↦ μ (x, s)) (c s) X).symm.trans hd
    rw [(h₁ 0 s).1, (h₁ _ s).2]
    exact h.window s (X + c s) ⟨by linarith [hX.1, ContinuousMap.sub_apply l c s],
      by linarith [hX.2, ContinuousMap.sub_apply r c s]⟩ hd

namespace IsAxisBirth

variable {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m}
  (h : IsAxisBirth p Q A) (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ))

/-- Models of births pulled back along a map of parameters. -/
theorem comap (h : IsAxisBirth p Q A) {P' : Type} [TopologicalSpace P'] (φ : C(P', P)) :
    IsAxisBirth p Q (A.comap φ) where
  toIsAxisModel := h.toIsAxisModel.comap φ
  coords_eq s := h.coords_eq (φ s)
  centre_eq s := h.centre_eq (φ s)
  data s := h.data (φ s)

omit [TopologicalSpace P] in
/-- A lower row of a moved point. -/
theorem axisRows_add_single (u : Coord (j + 2)) (x : ℝ) {r : Fin (j + 1)} (hr : r ≠ Fin.last j) :
    axisRows p (u + Pi.single p x) r = axisRows p u r := by
  have hlt : (r : ℕ) < j := Fin.val_lt_last hr
  by_cases hle : j ≤ (r : ℕ) + p
  · rw [axisRows_apply_of_le _ _ hle, axisRows_apply_of_le _ _ hle, Pi.add_apply,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp only; omega)), add_zero]
  · simp [axisRows_apply_of_lt _ _ (not_le.1 hle)]

include h

/-- The form reads a moved point as the point. -/
theorem form_add_single (z : ℝ × P) (u : Coord (j + 2)) (x : ℝ) :
    A.form z (u + Pi.single p x) (u + Pi.single p x) = A.form z u u := by
  have hk : A.form z (Pi.single p x) = 0 := h.kernel z _ fun i hi ↦ by simp [h.coords_eq, hi]
  simp [hk, h.symm z u (Pi.single p x)]

/-- The times of the moved model. -/
theorem axisTimes_translate (q : Coord (j + 2) × P) :
    (A.translate p c a).axisTimes p q =
      fun r ↦ A.axisTimes p (q.1 + Pi.single p (c q.2), q.2) r - timeOffset c a r q.2 := by
  have hX : A.axisTime p (q.1 + Pi.single p (c q.2), q.2) = q.1 p + c q.2 := by
    rw [h.axisTime_eq]; simp
  have hX' : (A.translate p c a).axisTime p q = q.1 p := by
    simp [AxisModel.axisTime, AxisModel.translate, h.coords_eq, h.centre_eq]
  funext r
  cases r using Fin.lastCases with
  | last =>
    rw [AxisModel.axisTimes_last, AxisModel.axisTimes_last, hX, hX', h.form_add_single]
    simp [AxisModel.translate]
  | cast r =>
    rcases eq_or_ne r (Fin.last j) with rfl | hr
    · rw [AxisModel.axisTimes_penult, AxisModel.axisTimes_penult, hX, hX']
      simp
    · rw [AxisModel.axisTimes_castSucc, AxisModel.axisTimes_castSucc, hX, hX',
        AxisModel.axisBase, AxisModel.axisBase, if_neg hr, if_neg hr]
      simp only [AxisModel.translate, timeOffset_castSucc, if_neg hr, h.coords_eq,
        ContinuousLinearMap.id_apply, axisRows_add_single _ _ hr]
      ring

/-- The jet at a point of the axis of the moved model. -/
theorem axisDataAt_translate (X : ℝ) (s : P) (e : ℝ) :
    (A.translate p c a).axisDataAt p (X, s) e = A.axisDataAt p (X + c s, s) e := by
  set v : Coord (j + 2) := Pi.single p (c s)
  have hF : (fun y ↦ (A.translate p c a).axisFunc p (y, s)) =
      fun y ↦ A.axisFunc p (y + v, s) := funext fun y ↦ by
    simp only [AxisModel.axisFunc]
    rw [h.axisTimes_translate c a]
    simp [v]
  have hT : fibreDeriv (fun q ↦ (A.translate p c a).axisTimes p q) (Pi.single p X, s) =
      fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p (X + c s), s) := by
    change fderiv ℝ (fun y ↦ (A.translate p c a).axisTimes p (y, s)) _ = _
    rw [show (fun y ↦ (A.translate p c a).axisTimes p (y, s)) =
        fun y ↦ (fun y ↦ A.axisTimes p (y, s)) (y + v) - fun r ↦ timeOffset c a r s from
      funext fun y ↦ h.axisTimes_translate c a (y, s), fderiv_sub_const,
      fderiv_comp_add_right (f := fun y ↦ A.axisTimes p (y, s)) v, ← Pi.single_add]
    rfl
  have h2 : fderiv ℝ (fderiv ℝ fun y ↦ A.axisFunc p (y + v, s)) (Pi.single p X) =
      fderiv ℝ (fderiv ℝ fun y ↦ A.axisFunc p (y, s)) (Pi.single p (X + c s)) := by
    rw [show (fderiv ℝ fun y ↦ A.axisFunc p (y + v, s)) =
        fun x ↦ fderiv ℝ (fun y ↦ A.axisFunc p (y, s)) (x + v) from
      funext fun x ↦ fderiv_comp_add_right (f := fun y ↦ A.axisFunc p (y, s)) v,
      fderiv_comp_add_right (f := fderiv ℝ fun y ↦ A.axisFunc p (y, s)) v, ← Pi.single_add]
  have hR : axisRestriction (fun y ↦ A.axisFunc p (y + v, s)) p =
      fun X ↦ axisRestriction (fun y ↦ A.axisFunc p (y, s)) p (X + c s) := funext fun X ↦ by
    simp only [axisRestriction, v, ← Pi.single_add]
  simp only [AxisModel.axisDataAt, axisJet, hF, hT, h2, hR]
  simp only [AxisModel.translate]
  rw [show (deriv fun X ↦ axisRestriction (fun y ↦ A.axisFunc p (y, s)) p (X + c s)) =
      fun X ↦ deriv (axisRestriction (fun y ↦ A.axisFunc p (y, s)) p) (X + c s) from
    funext fun X ↦ deriv_comp_add_const .., deriv_comp_add_const, iteratedDeriv_comp_add_const]

/-- **The moved model is a model of a birth.** -/
theorem translate : IsAxisBirth p Q (A.translate p c a) where
  smooth_shift := by
    have hX : IsSmoothAlongFibres (fun z : ℝ × P ↦ z.1 + c z.2) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ z.1 + z.2)
        (contDiff_fst.add contDiff_snd) (φ := fun s ↦ c s) c.continuous univ
    have ha : IsSmoothAlongFibres (fun z : ℝ × P ↦ fun r ↦ a r z.2) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × (Fin (j + 1) → ℝ) ↦ z.2)
        contDiff_snd (φ := fun s r ↦ a r s) (continuous_pi fun r ↦ (a r).continuous) univ
    exact ((h.smooth_shift.comp hX isOpen_univ isOpen_univ (mapsTo_univ _ _)).prodMk ha)
      |>.comp_contDiff (g := fun z : (Fin (j + 1) → ℝ) × (Fin (j + 1) → ℝ) ↦ z.1 - z.2)
        (contDiff_fst.sub contDiff_snd) isOpen_univ
  smooth_form := h.smooth_form.comp
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ z.1 + z.2)
      (contDiff_fst.add contDiff_snd) (φ := fun s ↦ c s) c.continuous univ)
    isOpen_univ isOpen_univ (mapsTo_univ _ _)
  continuous_frame := h.continuous_frame.comp (by fun_prop)
  continuous_label := h.continuous_label.comp (by fun_prop)
  frame_indep z := h.frame_indep _
  continuous_tilt := h.continuous_tilt.comp
    ((continuous_fst.add ((continuous_single p).comp (c.continuous.comp continuous_snd))).prodMk
      continuous_snd)
  tilt_cross q := (h.tilt_cross (q.1 + Pi.single p (c q.2), q.2) :)
  tilt_axis q hq := h.tilt_axis _ fun i hi ↦ by
    have := hq i hi
    simp only [AxisModel.translate, h.coords_eq, ContinuousLinearMap.id_apply] at this ⊢
    simp [this, hi]
  smooth_place := h.smooth_place.comp
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × ℝ ↦ z.1 + Pi.single p z.2)
      (contDiff_fst.add ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (j + 2) ↦ ℝ) ∞ p).comp
        contDiff_snd)) (φ := fun s ↦ c s) c.continuous univ)
    isOpen_univ isOpen_univ (mapsTo_univ _ _)
  inj_place s u u' e e' := by
    have e₁ : A.place (u + Pi.single p (c s), s) = A.place (u' + Pi.single p (c s), s) := e'
    refine add_right_cancel (h.inj_place s _ _ ?_ e₁)
    simpa [AxisModel.axisTime, AxisModel.translate, h.coords_eq, h.centre_eq] using e
  imm_place q v hv e := by
    refine h.imm_place (q.1 + Pi.single p (c q.2), q.2) v hv ?_
    rwa [show fibreDeriv (A.translate p c a).place q =
      fibreDeriv A.place (q.1 + Pi.single p (c q.2), q.2) from
        fderiv_comp_add_right (f := fun y ↦ A.place (y, q.2)) (Pi.single p (c q.2))] at e
  bijective := h.bijective
  symm z := h.symm _
  kernel z u hu := h.kernel (z.1 + c z.2, z.2) u hu
  neg z u hu₀ hu := h.neg (z.1 + c z.2, z.2) u hu₀ hu
  pos z u hu₀ hu := h.pos (z.1 + c z.2, z.2) u hu₀ hu
  fold := isStraightFold_translate h.fold c
    (fun i s ↦ ⟨(offsetGrid_lo ..).trans (by simp; rfl), (offsetGrid_hi ..).trans (by simp; rfl)⟩)
    fun i s ↦ ⟨(offsetGrid_lo ..).trans (by simp; rfl), (offsetGrid_hi ..).trans (by simp; rfl)⟩
  shift_mem r hr s X hX := by
    have hne : r ≠ Fin.last j := Fin.ne_of_val_ne hr.ne
    obtain ⟨e₁, e₂⟩ := h.shift_mem r hr s _ ((A.mem_axisSpan_translate p c a).1 hX)
    simp only [AxisModel.translate, offsetGrid_lo, offsetGrid_hi, timeOffset_castSucc, if_neg hne]
    exact ⟨sub_lt_sub_right e₁ _, sub_lt_sub_right e₂ _⟩
  untimed r hr i s X hX hi := by
    have hne : r ≠ Fin.last j := Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega)
    simp only [AxisModel.translate, offsetGrid_lo, offsetGrid_hi, timeOffset_castSucc,
      if_neg hne, mem_Icc, sub_le_sub_iff_right] at hi
    exact h.untimed r hr i s _ ((A.mem_axisSpan_translate p c a).1 hX) hi
  row r hr hr' i s X hX Y hY u hu hi := by
    have hne : r ≠ Fin.last j := Fin.ne_of_val_ne hr.ne
    simp only [AxisModel.translate, offsetGrid_lo, offsetGrid_hi, timeOffset_castSucc,
      if_neg hne, mem_Icc, timeOffset_last, ContinuousMap.zero_apply, sub_zero] at hi ⊢
    exact h.row r hr hr' i s _ ((A.mem_axisSpan_translate p c a).1 hX) _
      ((A.mem_axisSpan_translate p c a).1 hY) u hu ⟨by linarith [hi.1], by linarith [hi.2]⟩
  coords_eq := h.coords_eq
  centre_eq := h.centre_eq
  data s X hX Y hY e he := by
    rw [h.axisDataAt_translate c a Y s e]
    rw [A.profileSecond_translate p c a X s] at he
    exact h.data s _ ((A.mem_axisSpan_translate p c a).1 hX) _
      ((A.mem_axisSpan_translate p c a).1 hY) e he

/-- **The deformation is by models of births.** -/
theorem translation : IsAxisBirth p Q (A.translation p c a) :=
  (h.comap _).translate _ _

end IsAxisBirth

/-- **Moved models agree up to the moved change.** -/
theorem IsAxisChange.translate {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
    {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsAxisChange p A A' Ψ) (h : IsAxisBirth p Q A) (h' : IsAxisBirth p Q A')
    (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) :
    IsAxisChange p (A.translate p c a) (A'.translate p c a)
      fun q ↦ Ψ (q.1 + Pi.single p (c q.2), q.2) - Pi.single p (c q.2) where
  smooth := by
    have hs : IsSmoothAlongFibres
        (fun q : Coord (j + 2) × P ↦ (Pi.single p (c q.2) : Coord (j + 2))) univ :=
      IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (j + 2) × ℝ ↦ (Pi.single p z.2 : Coord (j + 2)))
        ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (j + 2) ↦ ℝ) ∞ p).comp
          (contDiff_snd (𝕜 := ℝ) (E := Coord (j + 2)) (F := ℝ)))
        (φ := fun s ↦ c s) c.continuous univ
    have hu : IsSmoothAlongFibres (fun q : Coord (j + 2) × P ↦ q.1 + Pi.single p (c q.2)) univ :=
      IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (j + 2) × ℝ ↦ z.1 + Pi.single p z.2)
        (contDiff_fst.add ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (j + 2) ↦ ℝ) ∞ p).comp
          contDiff_snd)) (φ := fun s ↦ c s) c.continuous univ
    exact ((hΨ.smooth.comp hu isOpen_univ isOpen_univ (mapsTo_univ _ _)).prodMk hs).comp_contDiff
      (g := fun z : Coord (j + 2) × Coord (j + 2) ↦ z.1 - z.2)
      (contDiff_fst.sub contDiff_snd) isOpen_univ
  surjective s v := by
    obtain ⟨u, hu⟩ := hΨ.surjective s (v + Pi.single p (c s))
    refine ⟨u - Pi.single p (c s), ?_⟩
    simp only at hu ⊢
    rw [sub_add_cancel, hu, add_sub_cancel_right]
  grid_eq := congrArg (fun D ↦ offsetGrid D (timeOffset c a)) hΨ.grid_eq
  colour_eq := hΨ.colour_eq
  profile_eq := funext fun z ↦ congrFun hΨ.profile_eq _
  shift_eq := funext fun z ↦ funext fun r ↦
    congrArg (fun x : Fin (j + 1) → ℝ ↦ x r - a r z.2) (congrFun hΨ.shift_eq _)
  label_eq := funext fun z ↦ congrFun hΨ.label_eq _
  time_eq q := by
    have e := hΨ.time_eq (q.1 + Pi.single p (c q.2), q.2)
    rw [(h'.translate c a).axisTime_eq, (h.translate c a).axisTime_eq]
    rw [h'.axisTime_eq, h.axisTime_eq] at e
    simp only [Pi.add_apply, Pi.single_eq_same] at e
    simp [e]
  row_eq q r hr := by
    have e := hΨ.row_eq (q.1 + Pi.single p (c q.2), q.2) r hr
    simp only [AxisModel.translate, h.coords_eq, h'.coords_eq, ContinuousLinearMap.id_apply,
      IsAxisBirth.axisRows_add_single _ _ hr] at e ⊢
    rw [sub_eq_add_neg, ← Pi.single_neg, IsAxisBirth.axisRows_add_single _ _ hr, e]
  form_eq q := by
    have e := hΨ.form_eq (q.1 + Pi.single p (c q.2), q.2)
    rw [(h.translate c a).axisTime_eq]
    simp only [h.axisTime_eq, Pi.add_apply, Pi.single_eq_same, h.form_add_single] at e
    simp only [AxisModel.translate]
    rw [sub_eq_add_neg, ← Pi.single_neg, h'.form_add_single, e]
  place_eq q t := by
    simp only [AxisModel.translate, sub_add_cancel]
    exact hΨ.place_eq (q.1 + Pi.single p (c q.2), q.2) t
  frame_eq q i := by
    have e := hΨ.frame_eq (q.1 + Pi.single p (c q.2), q.2) i
    simp only [AxisModel.tiltedFrame, h.axisTime_eq, h'.axisTime_eq,
      (h.translate c a).axisTime_eq, (h'.translate c a).axisTime_eq, Pi.add_apply,
      Pi.single_eq_same] at e ⊢
    simp only [AxisModel.translate, sub_add_cancel]
    have hd : fibreDeriv (fun q ↦ Ψ (q.1 + Pi.single p (c q.2), q.2) - Pi.single p (c q.2)) q =
        fibreDeriv Ψ (q.1 + Pi.single p (c q.2), q.2) := by
      change fderiv ℝ (fun y ↦ Ψ (y + Pi.single p (c q.2), q.2) - Pi.single p (c q.2)) q.1 =
        fderiv ℝ (fun y ↦ Ψ (y, q.2)) (q.1 + Pi.single p (c q.2))
      rw [fderiv_sub_const, fderiv_comp_add_right (f := fun y ↦ Ψ (y, q.2))]
    rw [hd, e]
    have ht := hΨ.time_eq (q.1 + Pi.single p (c q.2), q.2)
    rw [h'.axisTime_eq, h.axisTime_eq] at ht
    simp only [Pi.add_apply, Pi.single_eq_same] at ht
    simp [ht]

end CobordismGeneral.Generation
