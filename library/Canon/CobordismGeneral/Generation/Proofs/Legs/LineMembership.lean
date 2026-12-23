import Canon.CobordismGeneral.Generation.Proofs.Data.AxisJet
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Generation.Proofs.Star.BirthSlope
import Canon.Lemmas.CobordismGeneral.Sites.AxisBilin

/-!
# Families of constant data of a birth in the star part

In coordinates of the data the family of a model with constant data is one patch with a fold along
the axis, and the jets on its axis are those of the data, with twice the form, and the fold.  So
when these are allowed with the condition along the axis the family has a chart of a star whose
fold is the profile over the box, and when moreover they have the slope of a birth at the
degenerate critical points of the fold it is in the star part.

## Main definitions

* `CobordismGeneral.Generation.IsBirthLine.family`: the families.
* `CobordismGeneral.Generation.lineChartMap`, `lineFunc`, `lineShift`: the chart in coordinates.

## Main results

* `CobordismGeneral.Generation.IsBirthLine.axis_mem`: the axis is over the box of the lower
  directions.
* `CobordismGeneral.Generation.IsBirthLine.exists_birthChart`: the chart.
* `CobordismGeneral.Generation.IsBirthLine.hasCriticalPointsIn_birthStep`: the slopes.
-/

open CategoryTheory Set Matrix Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Sites (IsStarFold spanFold)
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf gridOf coordinateFrame coordinateValue)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

namespace IsBirthLine

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
  {B : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))} {T : Rows P (j + 1)} {H : Forms P (j + 1)}
  {L : P → Fin (j + 2) → Coord (j + 2)} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {l r : C(P, ℝ)}
  (h : IsBirthLine B T H L D μ l r)
include h

/-- **The axis is over the box of the lower directions**: it avoids their intervals from the
origin on. -/
theorem axis_mem {e : Fin (j + 1)} (he : (e : ℕ) < j) (s : P) {X : ℝ}
    (hX : X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s)) :
    rowTilt (B s) (T s) e * X ∈
      Ioo (D.lo e.castSucc 0 s) (D.hi e.castSucc (Fin.last _) s) := by
  obtain ⟨hlo, hhi⟩ := h.centre e he s
  by_cases hep : j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1)
  swap
  · rw [rowTilt, h.rows_untimed e (by omega) s _, zero_div, zero_mul]
    exact ⟨hlo, hhi⟩
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, θ * (X * rowTilt (B s) (T s) e) ∉
      Icc (D.lo e.castSucc i s) (D.hi e.castSucc i s) := fun θ hθ i ↦ by
    rw [← mul_assoc]
    refine h.avoid e he hep i s (θ * X) ?_
    simpa using (convex_Icc _ _) (h.origin s) hX (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  rw [mul_comm]
  constructor
  · by_contra hle
    rw [not_lt] at hle
    have hneg := hle.trans_lt hlo
    refine hseg (D.lo e.castSucc 0 s / (X * rowTilt (B s) (T s) e))
      ⟨div_nonneg_of_nonpos hlo.le hneg.le, (div_le_one_of_neg hneg).2 hle⟩ 0 ?_
    rw [div_mul_cancel₀ _ hneg.ne]
    exact ⟨le_rfl, (D.lo_lt_hi e.castSucc 0 s).le⟩
  · by_contra hle
    rw [not_lt] at hle
    have hpos := hhi.trans_le hle
    refine hseg (D.hi e.castSucc (Fin.last _) s / (X * rowTilt (B s) (T s) e))
      ⟨div_nonneg hhi.le hpos.le, (div_le_one hpos).2 hle⟩ (Fin.last _) ?_
    rw [div_mul_cancel₀ _ hpos.ne']
    exact ⟨(D.lo_lt_hi e.castSucc _ s).le, le_rfl⟩

variable [T2Space P]

/-- The family of constant data with a colour. -/
abbrev family (hL : Continuous L) (β : Fin m) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (j + 1 + 1))) m k a :=
  (h.isProfileModel (map_continuous (standardFrame (j + 1) P)) linearIndependent_standardFrame
    (some β)).family (tag := fun q ↦ L q.2) (hL.comp continuous_snd).continuousOn g

end IsBirthLine

section Chart

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
  {B : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))} {T : Rows P (j + 1)} {H : Forms P (j + 1)}
  {L : P → Fin (j + 2) → Coord (j + 2)} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {l r : C(P, ℝ)}
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
  (E : Canon.TopologicalSimplex a.len → Coord (j + 2) →L[ℝ] Coord (j + 2))

/-- The points of constant data in coordinates. -/
def lineChartMap (T : Rows P (j + 1)) (H : Forms P (j + 1)) (μ : ℝ × P → ℝ)
    (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    (Fin (j + 1 + 1 + 1) → ℝ) × Coord (j + 2) :=
  (Patches.markPoint 0 (E q.2 q.1), profileTimes T (foldProfile j μ) H (E q.2 q.1, g q.2))

/-- The last time of constant data in coordinates. -/
def lineFunc (H : Forms P (j + 1)) (μ : ℝ × P → ℝ) (p : Fin (j + 2))
    (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) : ℝ :=
  μ (q.1 p, g q.2) + ((H (g q.2)).bilinearComp (E q.2) (E q.2)) q.1 q.1

/-- The shift of the rows along the axis of constant data. -/
def lineShift (B : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))) (T : Rows P (j + 1))
    (z : ℝ × Canon.TopologicalSimplex a.len) : Coord (j + 2) :=
  z.1 • fun i ↦ if hi : i < p ∧ (p : ℕ) ≤ j + i then
    rowTilt (B (g z.2)) (T (g z.2)) ⟨j + i - p, by have := i.isLt; omega⟩ else 0

variable {g E} (h : IsBirthLine B T H L D μ l r)
  (hE : IsLineCoordinates (fun s ↦ B (g s)) (fun s ↦ T (g s)) (fun s ↦ H (g s)) E)
include h hE

omit h in
/-- The time before the last is the coordinate of the axis. -/
theorem lineCoordinates_time (w : Coord (j + 2)) (s : Canon.TopologicalSimplex a.len) :
    T (g s) (E s w) (Fin.last j) = w p := by
  rw [hE.rows, if_pos rfl, add_zero, axisRows_last]

omit h in
/-- The last time in coordinates. -/
theorem lineChartMap_last (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    (lineChartMap g E T H μ q).2 (Fin.last (j + 1)) = lineFunc g E H μ p q := by
  simp only [lineChartMap, lineFunc, profileTimes_last, foldProfile, lineCoordinates_time hE,
    ContinuousLinearMap.bilinearComp_apply]

/-- The axis pairs to zero with everything. -/
theorem lineForm_single (s : Canon.TopologicalSimplex a.len) (v : Coord (j + 2)) :
    (H (g s)).bilinearComp (E s) (E s) (Pi.single p 1) v = 0 ∧
      (H (g s)).bilinearComp (E s) (E s) v (Pi.single p 1) = 0 :=
  ⟨hE.kernel s _, ((h.shape (g s)).symm _ _).trans (hE.kernel s _)⟩

/-- The restriction of the last time to the axis. -/
theorem axisRestriction_lineFunc (s : Canon.TopologicalSimplex a.len) :
    axisRestriction (fun y ↦ lineFunc g E H μ p (y, s)) p = fun x ↦ μ (x, g s) :=
  Sites.axisRestriction_axisBilin (g := fun x ↦ μ (x, g s))
    fun v ↦ (lineForm_single h hE s v).1

/-- The last time has a fold along the axis. -/
theorem isAxisFunction_lineFunc (s : Canon.TopologicalSimplex a.len) :
    IsAxisFunction (fun y ↦ lineFunc g E H μ p (y, s)) p :=
  Sites.isAxisFunction_axisBilin (g := fun x ↦ μ (x, g s))
    ((h.fold.contDiff (g s)).of_le (by norm_num)) (h.fold.third (g s))
    (fun v ↦ (lineForm_single h hE s v).1) (fun v ↦ (lineForm_single h hE s v).2)
    (hE.neg s) (hE.pos s)

/-- The last time is smooth along fibres. -/
theorem isSmoothAlongFibres_lineFunc : IsSmoothAlongFibres (lineFunc g E H μ p) univ := by
  have hμ : IsSmoothAlongFibres
      (fun z : ℝ × Canon.TopologicalSimplex a.len ↦ μ (z.1, g z.2)) univ :=
    (h.fold.smooth.pullback g.continuous).mono fun _ _ ↦ trivial
  have hA : Continuous fun s ↦ (H (g s)).bilinearComp (E s) (E s) :=
    continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦
      ((H.continuous.comp g.continuous).clm_apply (hE.continuous.clm_apply
        continuous_const)).clm_apply (hE.continuous.clm_apply continuous_const)
  exact (hμ.comp (IsSmoothAlongFibres.of_contDiff (P := Canon.TopologicalSimplex a.len)
      (U := univ) (contDiff_apply ℝ ℝ p)) isOpen_univ isOpen_univ (mapsTo_univ _ _)).add
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) ↦ z.2 z.1 z.1)
      ((contDiff_snd.clm_apply contDiff_fst).clm_apply contDiff_fst) hA univ)

omit h hE in
/-- The shift is smooth along fibres. -/
theorem isSmoothAlongFibres_lineShift :
    IsSmoothAlongFibres (lineShift g B T) univ := by
  have hτc : Continuous fun (s : Canon.TopologicalSimplex a.len) (i : Fin (j + 2)) ↦
      if hi : i < p ∧ (p : ℕ) ≤ j + i then
        rowTilt (B (g s)) (T (g s)) ⟨j + i - p, by have := i.isLt; omega⟩ else 0 :=
    continuous_pi fun i ↦ by
      split_ifs
      · have hb : Continuous fun s ↦ (B (g s)).1 (Fin.last (p : ℕ)) :=
          (continuous_apply _).comp (continuous_subtype_val.comp (B.continuous.comp g.continuous))
        exact ((continuous_apply _).comp ((T.continuous.comp g.continuous).clm_apply hb)).div
          (hb.dotProduct hb) fun s ↦ (dotProduct_self_framing_pos (B (g s)) _).ne'
      · exact continuous_const
  exact IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × Coord (j + 2) ↦ z.1 • z.2)
    (contDiff_fst.smul contDiff_snd) hτc _

/-- A point of the axis is over the box when its last two times are. -/
theorem mem_lineDomain_single_iff (s : Canon.TopologicalSimplex a.len) (X : ℝ) :
    (lineChartMap g E T H μ (Pi.single p X, s)).2 ∈ D.span (g s) ↔
      X ∈ spanFold (lastTwoGrid D) μ (g s) := by
  have hl : (lineChartMap g E T H μ (Pi.single p X, s)).2 (Fin.last (j + 1)) = μ (X, g s) :=
    (lineChartMap_last hE _).trans (congrFun (axisRestriction_lineFunc h hE s) X)
  have hpen : (lineChartMap g E T H μ (Pi.single p X, s)).2 (Fin.last j).castSucc = X := by
    simp only [lineChartMap, profileTimes_castSucc, lineCoordinates_time hE, Pi.single_eq_same]
  constructor
  · intro hq e
    match e with
    | 0 => exact hpen ▸ hq (Fin.last j).castSucc
    | 1 => exact hl ▸ hq (Fin.last (j + 1))
  · intro hX' e
    cases e using Fin.lastCases with
    | last => rw [hl]; exact hX' 1
    | cast e =>
      rcases (Nat.le_of_lt_succ e.isLt).lt_or_eq with hej | hej
      · simp only [lineChartMap, profileTimes_castSucc, hE.rows, Pi.single_eq_same,
          if_neg (Fin.ne_of_val_ne (show (e : ℕ) ≠ (Fin.last j : ℕ) from hej.ne))]
        have hrow : axisRows p (Pi.single p X : Coord (j + 2)) e = 0 := by
          rcases le_or_gt j ((e : ℕ) + p) with hr | hr
          · rw [axisRows_apply_of_le _ _ hr, Pi.single_eq_of_ne (Fin.ne_of_val_ne ?_)]
            simp only
            omega
          · exact axisRows_apply_of_lt _ _ hr
        rw [hrow, zero_add]
        exact h.axis_mem hej (g s) (Ioo_subset_Icc_self (hX' 0))
      · rw [show e = Fin.last j from Fin.ext hej, hpen]
        exact hX' 0

omit hE in
/-- The derivative of the points in coordinates. -/
theorem fibreDeriv_lineChartMap (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    fibreDeriv (lineChartMap g E T H μ) q =
      ((fderiv ℝ (Patches.markPoint 0) (E q.2 q.1)).prod
        (profileDeriv T (foldProfile j μ) H (E q.2 q.1, g q.2))).comp (E q.2) :=
  (HasFDerivAt.comp q.1 (hasFDerivAt_profileParam
    (isSmoothAlongFibres_foldProfile h.fold.smooth) (E q.2 q.1, g q.2))
      (E q.2).hasFDerivAt).fderiv

variable [T2Space P] (hL : Continuous L) (β : Fin m)

/-- The coordinates parametrise the family. -/
theorem isPatchOf_lineChartMap :
    IsPatchOf (h.family hL β g).family.total univ
      {q | (lineChartMap g E T H μ q).2 ∈ D.span (g q.2)} (lineChartMap g E T H μ) := by
  have hmodel := h.isProfileModel (F := standardFrame (j + 1) P)
    (map_continuous (standardFrame (j + 1) P)) linearIndependent_standardFrame (some β)
  set A := profilePatches T (foldProfile j μ) H D (standardFrame (j + 1) P) (some β)
  have hP : IsPatchOf (h.family hL β g).family.total univ
      {q | (q.1, g q.2) ∈ A.dom ⟨0, Nat.one_pos⟩}
      (fun q ↦ A.param ⟨0, Nat.one_pos⟩ (q.1, g q.2)) :=
    Sites.isPatchOf_labelled hmodel.isPlaced _ g _ fun e ↦ Fin.ext (Nat.lt_one_iff.1 e.2)
  have hc : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦ E q.2 q.1 :=
    (hE.continuous.comp continuous_snd).clm_apply continuous_fst
  refine hP.comp (ξ := fun q ↦ E q.2 q.1) (hP.isOpen.preimage (hc.prodMk continuous_snd))
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) hE.continuous _)
    ⟨fun q hq ↦ hq, fun q _ q' _ e ↦ ?_, fun q hq ↦ ?_⟩ fun q _ ↦ ?_
  · obtain ⟨u, s⟩ := q
    obtain ⟨u', s'⟩ := q'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl : s = s' := e₂
    exact Prod.ext ((hE.bijective s).1 e₁) rfl
  · obtain ⟨w, hw⟩ := (hE.bijective q.2).2 q.1
    refine ⟨(w, q.2), ?_, Prod.ext hw rfl⟩
    change (E q.2 w, g q.2) ∈ A.dom ⟨0, Nat.one_pos⟩
    rw [hw]
    exact hq
  · rw [show fibreDeriv (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦ E q.2 q.1) q =
      E q.2 from (E q.2).fderiv]
    exact (hE.bijective q.2).1

/-- **The jets on the axis** are those of the data, with twice the form. -/
theorem axisJet_line {q : Coord (j + 2) × Canon.TopologicalSimplex a.len}
    (hq : (lineChartMap g E T H μ q).2 ∈ D.span (g q.2)) {x : (h.family hL β g).family.total}
    (hx : inclPoint (j + 1 + 1 + 1) (lineChartMap g E T H μ q, q.2) = x.1)
    {M : Fin (j + 1 + 1) → Coord (j + 1 + 1)}
    (hM : ∀ i, inclLinear (j + 2) (j + 1 + 1 + 1) (fibreDeriv (lineChartMap g E T H μ) q (M i)) =
      (value (h.family hL β g) x).1 i) :
    (axisJet (fun y ↦ lineFunc g E H μ p (y, q.2)) p (q.1 p)
        ((ContinuousLinearMap.snd ℝ (Fin (j + 1 + 1 + 1) → ℝ) (Coord (j + 1 + 1))).comp
          (fibreDeriv (lineChartMap g E T H μ) q)) M
        (value (h.family hL β g) x).2 0).1 = (2 : ℝ) • H (g q.2) ∧
      lowerRows (axisJet (fun y ↦ lineFunc g E H μ p (y, q.2)) p (q.1 p)
        ((ContinuousLinearMap.snd ℝ (Fin (j + 1 + 1 + 1) → ℝ) (Coord (j + 1 + 1))).comp
          (fibreDeriv (lineChartMap g E T H μ) q)) M
        (value (h.family hL β g) x).2 0) = T (g q.2) ∧
      (value (h.family hL β g) x).2 = L (g q.2) ∧
      ∀ y, (fibreDeriv (lineChartMap g E T H μ) q y).2 (rowDir (Fin.last (p : ℕ))) = y p := by
  have hmodel := h.isProfileModel (F := standardFrame (j + 1) P)
    (map_continuous (standardFrame (j + 1) P)) linearIndependent_standardFrame (some β)
  set A := profilePatches T (foldProfile j μ) H D (standardFrame (j + 1) P) (some β)
  have hxs : x.1.2 = q.2 := by rw [← hx, inclPoint_eq]
  have hval : value (h.family hL β g) x = ((fun i ↦ inclLinear (j + 2) A.coords
      (A.deriv ⟨0, Nat.one_pos⟩ (E q.2 q.1, g q.2)
        (A.frame ⟨0, Nat.one_pos⟩ (E q.2 q.1, g q.2) i))), L (g q.2)) := by
    have e := Sites.value_labelled hmodel.isPlaced
      (tag := fun _ (q : Coord (j + 2) × P) ↦ L q.2)
      (fun _ ↦ (hL.comp continuous_snd).continuousOn) g x (i := ⟨0, Nat.one_pos⟩)
      (u := E q.2 q.1) (by rw [hxs]; exact hq) (by rw [← hx, inclPoint_eq]; rfl)
    rw [hxs] at e
    exact e
  have hA : A.deriv ⟨0, Nat.one_pos⟩ (E q.2 q.1, g q.2) =
      (fderiv ℝ (Patches.markPoint 0) (E q.2 q.1)).prod
        (profileDeriv T (foldProfile j μ) H (E q.2 q.1, g q.2)) :=
    (hasFDerivAt_profileParam (isSmoothAlongFibres_foldProfile h.fold.smooth)
      (E q.2 q.1, g q.2)).fderiv
  have hMi : ∀ i, E q.2 (M i) = Pi.single i 1 := fun i ↦ by
    refine hmodel.isPlaced.injective_deriv (i := ⟨0, Nat.one_pos⟩)
      (q := (E q.2 q.1, g q.2)) hq (LeftInverse.injective projLinear_inclLinear ?_)
    have e := hM i
    rw [fibreDeriv_lineChartMap h, hval] at e
    rw [hA] at e ⊢
    exact e
  have hEM : ∀ u, E q.2 (frameMap M u) = u := fun u ↦ by
    rw [frameMap_apply, map_sum]
    simp only [map_smul, hMi]
    exact (pi_eq_sum_univ' u).symm
  refine ⟨ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_,
    ContinuousLinearMap.ext fun u ↦ funext fun e ↦ ?_, congrArg Prod.snd hval, fun y ↦ ?_⟩
  · rw [axisJet_hessian, axisRestriction_lineFunc h hE]
    simp only [lineFunc]
    rw [Sites.fderiv_fderiv_axisBilin (g := fun x ↦ μ (x, g q.2))
      ((h.fold.contDiff (g q.2)).of_le (by norm_num)), Pi.single_eq_same]
    simp only [ContinuousLinearMap.bilinearComp_apply, hEM, (h.shape (g q.2)).symm w u,
      _root_.smul_apply, smul_eq_mul]
    ring
  · change (fibreDeriv (lineChartMap g E T H μ) q (frameMap M u)).2 e.castSucc = _
    rw [fibreDeriv_lineChartMap h]
    change profileDeriv _ _ _ _ (E q.2 (frameMap M u)) e.castSucc = _
    rw [profileDeriv_castSucc, hEM]
  · rw [fibreDeriv_lineChartMap h,
      show (rowDir (Fin.last (p : ℕ)) : Fin (j + 1 + 1)) = (Fin.last j).castSucc from
        Fin.ext (by simp [val_rowDir_last])]
    change profileDeriv _ _ _ _ (E q.2 y) _ = _
    rw [profileDeriv_castSucc, lineCoordinates_time hE]

/-- **The chart of the form** of a family of constant data in coordinates. -/
theorem isBirthChart_line
    (hQ : ∀ s, ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s),
        ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ μ (x, s)) X),
          (ofJet (birthJet ((2 : ℝ) • H s) (T s) (L s) c
            (iteratedDeriv 3 (fun x ↦ μ (x, s)) X))).IsAllowed ((p : ℕ) + 1) ∧
          (ofJet (birthJet ((2 : ℝ) • H s) (T s) (L s) c
            (iteratedDeriv 3 (fun x ↦ μ (x, s)) X))).IsAxisSlope (p : ℕ)) :
    IsBirthChart (n := j + 1) p (fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) (h.family hL β g) univ
      {q | (lineChartMap g E T H μ q).2 ∈ D.span (g q.2)} (lineChartMap g E T H μ)
      (lineFunc g E H μ p) (lineShift g B T) where
  isPatch := isPatchOf_lineChartMap h hE hL β
  smooth := isSmoothAlongFibres_lineFunc h hE
  smooth_shift := isSmoothAlongFibres_lineShift
  isAxisFunction := isAxisFunction_lineFunc h hE
  shift_axis z := by simp [lineShift]
  last q _ := lineChartMap_last hE q
  row q _ i hi := by
    have hi' := i.isLt
    have hp := p.isLt
    simp only [lineChartMap, show (rowDir i : Fin (j + 1 + 1)) = Fin.castSucc
      ⟨j + 1 + i - ((p : ℕ) + 1), by omega⟩ from Fin.ext rfl, profileTimes_castSucc, hE.rows]
    rw [axisRows_apply_of_le _ _ (by simp only; omega)]
    refine congrArg₂ (· + ·) (congrArg q.1 (Fin.ext (by simp only [Fin.val_castLE]; omega))) ?_
    simp only [lineShift, Pi.smul_apply, smul_eq_mul]
    by_cases hip : (i : ℕ) < p
    · rw [if_neg (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega)),
        dif_pos ⟨Fin.lt_def.2 hip, by simp only [Fin.val_castLE]; omega⟩, mul_comm]
      simp only [Fin.val_castLE, show j + 1 + (i : ℕ) - ((p : ℕ) + 1) = j + i - p by omega]
    · rw [if_pos (Fin.ext (by simp only [Fin.val_last]; omega)),
        dif_neg fun e ↦ hip (Fin.lt_def.1 e.1), mul_zero]
  data q hq _ x hx M hM c hc := by
    obtain ⟨hH, hT, hl, htime⟩ := axisJet_line h hE hL β hq hx hM
    refine (axisJet_axisStep_iff (j := (p : ℕ)) j.succ_pos htime).2 ?_
    rw [axisRestriction_lineFunc h hE] at hc ⊢
    rw [hH, hT, hl]
    refine hQ (g q.2) _ ?_ c hc
    have := hq (Fin.last j).castSucc
    simp only [lineChartMap, profileTimes_castSucc, lineCoordinates_time hE] at this
    exact Ioo_subset_Icc_self this

end Chart

namespace IsBirthLine

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
  {B : C(P, FramingSpace ((p : ℕ) + 1) (j + 2))} {T : Rows P (j + 1)} {H : Forms P (j + 1)}
  {L : P → Fin (j + 2) → Coord (j + 2)} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {l r : C(P, ℝ)}
  (h : IsBirthLine B T H L D μ l r)
include h

variable [T2Space P] (hL : Continuous L) (β : Fin m) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))
  (hQ : ∀ s, ∀ X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s),
    ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ μ (x, s)) X),
      (ofJet (birthJet ((2 : ℝ) • H s) (T s) (L s) c
        (iteratedDeriv 3 (fun x ↦ μ (x, s)) X))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (birthJet ((2 : ℝ) • H s) (T s) (L s) c
        (iteratedDeriv 3 (fun x ↦ μ (x, s)) X))).IsAxisSlope (p : ℕ))
include hQ

/-- **The chart** of a family of constant data: its fold is the profile over the box, and the
slope at a birth is that of the data. -/
theorem exists_birthChart :
    ∃ C : BirthChart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) (h.family hL β g),
      (∀ s, C.foldSet s = spanFold (lastTwoGrid D) μ (g s)) ∧
      (∀ z, C.profile z = μ (z.1, g z.2)) ∧
      ∀ s, ∀ X ∈ C.foldSet s,
        (ofJet (birthJet ((2 : ℝ) • H (g s)) (T (g s)) (L (g s)) 0
          (iteratedDeriv 3 (fun x ↦ μ (x, g s)) X))).IsAllowed ((p : ℕ) + 1) ∧
        (ofJet (birthJet ((2 : ℝ) • H (g s)) (T (g s)) (L (g s)) 0
          (iteratedDeriv 3 (fun x ↦ μ (x, g s)) X))).IsBirthSlope (p : ℕ) →
          (ofJet (C.axisData (X, s) 0)).IsBirthSlope (p : ℕ) := by
  obtain ⟨E, hE⟩ := exists_line_coordinates (B.comp g) (T := fun s ↦ T (g s))
    (H := fun s ↦ H (g s)) (L := fun s ↦ L (g s)) (T.continuous.comp g.continuous)
    (hL.comp g.continuous) (fun s ↦ h.shape (g s)) fun e he s v ↦ h.rows_untimed e he (g s) v
  have hchart := isBirthChart_line h hE hL β hQ
  have hstar : IsStarFold (lastTwoGrid (gridOf (h.family hL β g).family.intervals))
      (axisProfile p (lineFunc g E H μ p))
      fun s ↦ {X | (X, s) ∈ axisSet {q | (lineChartMap g E T H μ q).2 ∈ D.span (g q.2)}
        (axisLine p)} := by
    rw [show (fun s ↦ {X | (X, s) ∈ axisSet {q | (lineChartMap g E T H μ q).2 ∈ D.span (g q.2)}
          (axisLine p)}) = fun s ↦ spanFold (lastTwoGrid D) μ (g s) from
        funext fun s ↦ Set.ext fun X ↦ mem_lineDomain_single_iff h hE s X,
      show axisProfile p (lineFunc g E H μ p) = fun z ↦ μ (z.1, g z.2) from
        funext fun z ↦ congrFun (axisRestriction_lineFunc h hE z.2) z.1]
    exact (h.fold.comap g).isStarFold
  refine ⟨⟨_, _, _, _, _, hchart, hstar⟩,
    fun s ↦ Set.ext fun X ↦ mem_lineDomain_single_iff h hE s X,
    fun z ↦ congrFun (axisRestriction_lineFunc h hE z.2) z.1, fun s X hXs hb ↦ ?_⟩
  have hq : (lineChartMap g E T H μ (axisLine p (X, s), s)).2 ∈ D.span (g s) := hXs
  have hp : axisLine p (X, s) p = X := Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p X
  obtain ⟨hH, hT, hl, htime⟩ := axisJet_line h hE hL β
    (q := (axisLine p (X, s), s)) hq (x := ⟨_, (hchart.isPatch.mem_inter hq).2⟩) rfl
    (hchart.isPatch.fibreDeriv_frame hq)
  dsimp only at hH hT hl htime
  rw [hp] at hH hT
  refine ((axisJet_birthStep_iff (j := (p : ℕ)) j.succ_pos htime).2 ?_).2
  change (ofJet (birthJet _ _ (coordinateValue _ _ _).2 _ _)).IsAllowed _ ∧
    (ofJet (birthJet _ _ (coordinateValue _ _ _).2 _ _)).IsBirthSlope _
  rw [hchart.isPatch.coordinateValue_eq hq, axisRestriction_lineFunc h hE, hH, hT, hl]
  exact hb

/-- **The slopes**: at the degenerate critical points of the fold the slope of the data puts the
family in the star part. -/
theorem hasCriticalPointsIn_birthStep
    (hbirth : ∀ s, ∀ X ∈ spanFold (lastTwoGrid D) μ s, deriv (fun x ↦ μ (x, s)) X = 0 →
      deriv (deriv fun x ↦ μ (x, s)) X = 0 →
        (ofJet (birthJet ((2 : ℝ) • H s) (T s) (L s) 0
          (iteratedDeriv 3 (fun x ↦ μ (x, s)) X))).IsBirthSlope (p : ℕ)) :
    HasCriticalPointsIn
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ))
      (h.family hL β g) := by
  obtain ⟨C, hf, hμ, hb⟩ := h.exists_birthChart hL β g hQ
  refine (C.hasCriticalPointsIn_birthStep_iff fun J hJ ↦ hJ.1).2 fun z hz hd h₂ ↦ ?_
  obtain ⟨X, s⟩ := z
  have hX : X ∈ spanFold (lastTwoGrid D) μ (g s) := (hf s).le hz
  have e : (fun Y ↦ C.profile (Y, s)) = fun Y ↦ μ (Y, g s) := funext fun Y ↦ hμ (Y, s)
  rw [show (fun Y ↦ C.profile (Y, (X, s).2)) = fun Y ↦ μ (Y, g s) from e] at hd
  simp only [BirthChart.profileSecond, e] at h₂
  have hX' : X ∈ Icc (D.lo (Fin.last j).castSucc 0 (g s))
      (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) := Ioo_subset_Icc_self (hX 0)
  exact hb s X hz ⟨(hQ (g s) X hX' 0 (h₂.symm ▸ left_mem_uIcc)).1, hbirth (g s) X hX hd h₂⟩

end IsBirthLine

end CobordismGeneral.Generation
