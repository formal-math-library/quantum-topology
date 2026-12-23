import Canon.CobordismGeneral.Generation.Proofs.Analysis.Line
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightBirth
import Canon.CobordismGeneral.Generation.Proofs.Models.Profile

/-!
# Models of families whose data change only along the axis

Near the axis of a birth, after scaling the directions across it, the times of a family depend on
the coordinates across the axis only linearly, for the rows, and quadratically, for the last time.
An axis model has linear coordinates, positions which with the time before the last determine the
point, rows moved along the axis, a profile of critical values, a form across the axis and a label
for each of its points, and frames which differ from those on the axis by a shear along it.  When
the form is negative on the rows before the axis and
positive on the free coordinates, when the values over an interval of a row are below the window
and the last two directions cut a straight fold, the points over the box form a placed patch.

## Main definitions

* `CobordismGeneral.Generation.AxisModel`: the data; `axisTimes`: the times of a point.
* `CobordismGeneral.Generation.AxisModel.IsFlat`: where a row may fail to be submersive.
* `CobordismGeneral.Generation.IsAxisModel`: the conditions.
* `CobordismGeneral.Generation.axisPatches`: the patch of a model.

## Main results

* `CobordismGeneral.Generation.IsAxisModel.neg_of_orth`: the sign on the orthogonal of the free
  coordinates.
* `CobordismGeneral.Generation.IsAxisModel.isPlaced`: the patch of a model is placed.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P]

/-- The data of a model with axis: intervals, the time of the centre and the ends of the fold in
the time before the last, linear coordinates, and along the axis the shift of the lower times, the
profile of critical values, the form across it, a frame and a label; positions, a shear of the
frames and a colour. -/
structure AxisModel (P : Type) [TopologicalSpace P] (k : Fin (j + 2) → ℕ) (m : ℕ) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The time before the last at the origin. -/
  centre : C(P, ℝ)
  /-- The first end of the fold. -/
  left : C(P, ℝ)
  /-- The second end of the fold. -/
  right : C(P, ℝ)
  /-- The coordinates: rows, axis and free ones. -/
  coords : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2))
  /-- The lower times along the axis. -/
  shift : ℝ × P → Fin (j + 1) → ℝ
  /-- The critical values along the axis. -/
  profile : ℝ × P → ℝ
  /-- The forms across the axis. -/
  form : ℝ × P → Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ
  /-- The number of coordinates of the positions. -/
  size : ℕ
  /-- The positions. -/
  place : Coord (j + 2) × P → Fin size → ℝ
  /-- The frames along the axis, in the coordinates of the model. -/
  frame : ℝ × P → Fin (j + 2) → Coord (j + 2)
  /-- The shear of the frames. -/
  tilt : Coord (j + 2) × P → Coord (j + 2)
  /-- The labels along the axis. -/
  label : ℝ × P → Fin (j + 2) → Coord (j + 2)
  /-- The colour. -/
  colour : Fin m

/-- The rows of the lower times in coordinates with axis `p`: those up to the axis, in their order
and ending in the time before the last, and zero in the other directions. -/
def axisRows (p : Fin (j + 2)) :
    Coord (j + 2) →L[ℝ] Fin (j + 1) → ℝ :=
  ContinuousLinearMap.pi fun r ↦
    if j ≤ (r : ℕ) + p then ContinuousLinearMap.proj ⟨r + p - j, by omega⟩ else 0

/-- The row of the axis. -/
@[simp]
theorem axisRows_last (p : Fin (j + 2)) (y : Coord (j + 2)) : axisRows p y (Fin.last j) = y p := by
  simp [axisRows]

/-- The row of a lower direction with one. -/
theorem axisRows_apply_of_le (p : Fin (j + 2)) (y : Coord (j + 2)) {r : Fin (j + 1)}
    (h : j ≤ (r : ℕ) + p) : axisRows p y r = y ⟨r + p - j, by omega⟩ := by
  simp [axisRows, h]

/-- A lower direction without a row. -/
theorem axisRows_apply_of_lt (p : Fin (j + 2)) (y : Coord (j + 2)) {r : Fin (j + 1)}
    (h : (r : ℕ) + p < j) : axisRows p y r = 0 := by
  simp [axisRows, not_le.2 h]

namespace AxisModel

variable {k : Fin (j + 2) → ℕ} (A : AxisModel P k m) (p : Fin (j + 2))

/-- The time before the last of a point. -/
def axisTime (q : Coord (j + 2) × P) : ℝ := A.centre q.2 + A.coords q.2 q.1 p

/-- The lower times of the point of the axis. -/
def axisBase (z : ℝ × P) (r : Fin (j + 1)) : ℝ :=
  if r = Fin.last j then A.centre z.2 else A.shift z r

/-- In the time before the last the point of the axis has the time of the centre. -/
@[simp]
theorem axisBase_last (z : ℝ × P) : A.axisBase z (Fin.last j) = A.centre z.2 := if_pos rfl

/-- The times of a point. -/
def axisTimes (q : Coord (j + 2) × P) : Fin (j + 2) → ℝ :=
  Fin.snoc (fun r ↦ A.axisBase (A.axisTime p q, q.2) r + axisRows p (A.coords q.2 q.1) r)
    (A.profile (A.axisTime p q, q.2) + A.form (A.axisTime p q, q.2) q.1 q.1)

/-- A lower time. -/
@[simp]
theorem axisTimes_castSucc (q : Coord (j + 2) × P) (r : Fin (j + 1)) :
    A.axisTimes p q r.castSucc =
      A.axisBase (A.axisTime p q, q.2) r + axisRows p (A.coords q.2 q.1) r :=
  Fin.snoc_castSucc ..

/-- The time before the last. -/
theorem axisTimes_penult (q : Coord (j + 2) × P) :
    A.axisTimes p q (Fin.last j).castSucc = A.axisTime p q := by
  simp [axisBase, axisTime]

/-- The last time. -/
@[simp]
theorem axisTimes_last (q : Coord (j + 2) × P) :
    A.axisTimes p q (Fin.last (j + 1)) =
      A.profile (A.axisTime p q, q.2) + A.form (A.axisTime p q, q.2) q.1 q.1 :=
  Fin.snoc_last ..

/-- The frame at a point: that of its point of the axis, sheared along it. -/
def tiltedFrame (q : Coord (j + 2) × P) (i : Fin (j + 2)) : Coord (j + 2) :=
  A.frame (A.axisTime p q, q.2) i +
    A.coords q.2 (A.frame (A.axisTime p q, q.2) i) p • A.tilt q

/-- The closed span of the time before the last. -/
def axisSpan (s : P) : Set ℝ :=
  Icc (A.grid.lo (Fin.last j).castSucc 0 s) (A.grid.hi (Fin.last j).castSucc (Fin.last _) s)

/-- A vector across the axis at which the times from the direction `r` on may fail to be
submersive at the point `X` of the axis: the form pairs it to zero with the vectors across the
axis on which all rows from `r` on vanish. -/
def IsFlat (X : ℝ) (s : P) (r : Fin (j + 1)) (u : Coord (j + 2)) : Prop :=
  A.coords s u p = 0 ∧ ∀ w, A.coords s w p = 0 →
    (∀ r', r ≤ r' → axisRows p (A.coords s w) r' = 0) → A.form (X, s) u w = 0

/-- The time before the last is smooth along fibres. -/
theorem isSmoothAlongFibres_axisTime :
    IsSmoothAlongFibres (fun q ↦ A.axisTime p q) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (j + 2) × ℝ × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2.1 + z.2.2 z.1 p)
    ((contDiff_fst.comp contDiff_snd).add ((contDiff_apply ℝ ℝ p).comp
      ((contDiff_snd.comp contDiff_snd).clm_apply contDiff_fst)))
    (φ := fun s ↦ (A.centre s, A.coords s)) (A.centre.continuous.prodMk A.coords.continuous) univ

end AxisModel

/-- The conditions on a model with axis `p`. -/
structure IsAxisModel {k : Fin (j + 2) → ℕ} (p : Fin (j + 2)) (A : AxisModel P k m) : Prop where
  /-- The shift is smooth along fibres. -/
  smooth_shift : IsSmoothAlongFibres A.shift univ
  /-- The forms are smooth along fibres. -/
  smooth_form : IsSmoothAlongFibres A.form univ
  /-- The frames are continuous. -/
  continuous_frame : Continuous A.frame
  /-- The labels are continuous. -/
  continuous_label : Continuous A.label
  /-- The frames are independent. -/
  frame_indep : ∀ z, LinearIndependent ℝ (A.frame z)
  /-- The shear is continuous. -/
  continuous_tilt : Continuous A.tilt
  /-- The shear is across the axis. -/
  tilt_cross : ∀ q, A.coords q.2 (A.tilt q) p = 0
  /-- There is no shear on the axis. -/
  tilt_axis : ∀ q, (∀ i, i ≠ p → A.coords q.2 q.1 i = 0) → A.tilt q = 0
  /-- The positions are smooth along fibres. -/
  smooth_place : IsSmoothAlongFibres A.place univ
  /-- The positions and the time before the last determine the point. -/
  inj_place : ∀ s u u', A.axisTime p (u, s) = A.axisTime p (u', s) →
    A.place (u, s) = A.place (u', s) → u = u'
  /-- The positions immerse the directions across the axis. -/
  imm_place : ∀ q v, A.coords q.2 v p = 0 → fibreDeriv A.place q v = 0 → v = 0
  /-- The coordinates are coordinates. -/
  bijective : ∀ s, Bijective (A.coords s)
  /-- The forms are symmetric. -/
  symm : ∀ z u w, A.form z u w = A.form z w u
  /-- The axis is the kernel of the forms. -/
  kernel : ∀ (z : ℝ × P) u, (∀ i, i ≠ p → A.coords z.2 u i = 0) → A.form z u = 0
  /-- The forms are negative on the rows before the axis. -/
  neg : ∀ (z : ℝ × P) u, u ≠ 0 → (∀ i, p ≤ i → A.coords z.2 u i = 0) → A.form z u u < 0
  /-- The forms are positive on the free coordinates. -/
  pos : ∀ (z : ℝ × P) u, u ≠ 0 → (∀ i, i ≤ p → A.coords z.2 u i = 0) → 0 < A.form z u u
  /-- The last two directions cut a straight fold. -/
  fold : IsStraightFold (lastTwoGrid A.grid) A.profile A.left A.right
  /-- The axis over the span is in the box in the lower directions. -/
  shift_mem : ∀ r : Fin (j + 1), (r : ℕ) < j → ∀ s, ∀ X ∈ A.axisSpan s,
    A.shift (X, s) r ∈ Ioo (A.grid.lo r.castSucc 0 s) (A.grid.hi r.castSucc (Fin.last _) s)
  /-- Over the span a lower time without a row is in no interval. -/
  untimed : ∀ r : Fin (j + 1), (r : ℕ) + p < j → ∀ i s, ∀ X ∈ A.axisSpan s,
    A.shift (X, s) r ∉ Icc (A.grid.lo r.castSucc i s) (A.grid.hi r.castSucc i s)
  /-- Over an interval of a row the values where it may fail to be submersive are below the
  window, whatever the points of the axis of the profile and of the form. -/
  row : ∀ r : Fin (j + 1), (r : ℕ) < j → j ≤ (r : ℕ) + p → ∀ i s, ∀ X ∈ A.axisSpan s,
    ∀ Y ∈ A.axisSpan s, ∀ u, A.IsFlat p Y s r u →
      A.shift (Y, s) r + axisRows p (A.coords s u) r ∈
        Icc (A.grid.lo r.castSucc i s) (A.grid.hi r.castSucc i s) →
      A.profile (X, s) + A.form (Y, s) u u ≤ A.grid.lo (Fin.last (j + 1)) 0 s

/-- The patch of a model: its positions with its times. -/
abbrev axisPatches {k : Fin (j + 2) → ℕ} (p : Fin (j + 2)) (A : AxisModel P k m) :
    Patches P (j + 2) m where
  num := 1
  coords := A.size
  label _ := A.colour
  dom _ := {q | A.axisTimes p q ∈ A.grid.span q.2}
  param _ q := (A.place q, A.axisTimes p q)
  frame _ := A.tiltedFrame p

namespace IsAxisModel

variable {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {A : AxisModel P k m} (h : IsAxisModel p A)
include h

/-- Across the axis a nonzero vector which the form pairs to zero with the free coordinates is
negative. -/
theorem neg_of_orth (z : ℝ × P) {u : Coord (j + 2)} (hu : u ≠ 0) (hp : A.coords z.2 u p = 0)
    (horth : ∀ w, (∀ i, i ≤ p → A.coords z.2 w i = 0) → A.form z u w = 0) :
    A.form z u u < 0 := by
  obtain ⟨e, he⟩ := (h.bijective z.2).2 fun i ↦ if i < p then A.coords z.2 u i else 0
  have hf : ∀ i, i ≤ p → A.coords z.2 (u - e) i = 0 := fun i hi ↦ by
    rw [map_sub, Pi.sub_apply, he]
    rcases hi.lt_or_eq with hlt | rfl
    · simp [hlt]
    · simp [hp]
  have hen : ∀ i, p ≤ i → A.coords z.2 e i = 0 := fun i hi ↦ by rw [he]; simp [hi.not_gt]
  have h₀ := horth _ hf
  simp only [map_sub] at h₀
  have hval : A.form z u u = A.form z e e - A.form z (u - e) (u - e) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, h.symm z e u] at h₀ ⊢
    linarith
  rcases eq_or_ne e 0 with rfl | hne
  · have := h.pos z u hu fun i hi ↦ by simpa using hf i hi
    simp only [map_zero, sub_zero] at hval
    linarith
  · have h₁ := h.neg z e hne hen
    rcases eq_or_ne (u - e) 0 with hd | hd
    · rw [hd] at hval
      simp only [map_zero, sub_zero] at hval
      exact hval ▸ h₁
    · linarith [h.pos z _ hd hf]

/-- A vector across the axis paired to zero with all of these is zero. -/
theorem eq_zero_of_flat (z : ℝ × P) {u : Coord (j + 2)} (hp : A.coords z.2 u p = 0)
    (horth : ∀ w, A.coords z.2 w p = 0 → A.form z u w = 0) : u = 0 := by
  by_contra hu
  exact (h.neg_of_orth z hu hp fun w hw ↦ horth w (hw p le_rfl)).ne (horth u hp)

/-- The unit vector of the axis. -/
theorem exists_axis (s : P) :
    ∃ a, A.coords s a = Pi.single p 1 ∧ ∀ X, A.form (X, s) a = 0 := by
  obtain ⟨a, ha⟩ := (h.bijective s).2 (Pi.single p 1)
  exact ⟨a, ha, fun X ↦ h.kernel (X, s) a fun i hi ↦ by rw [ha, Pi.single_eq_of_ne hi]⟩

/-- The times are smooth along fibres. -/
theorem isSmoothAlongFibres_axisTimes :
    IsSmoothAlongFibres (fun q ↦ A.axisTimes p q) univ := by
  have hX := A.isSmoothAlongFibres_axisTime p
  have hshift := h.smooth_shift.comp hX isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have hprof := h.fold.smooth.comp hX isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have hform := h.smooth_form.comp hX isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have hE : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × P ↦ (q.1, A.centre q.2, A.coords q.2)) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × ℝ × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z) contDiff_id
      (φ := fun s ↦ (A.centre s, A.coords s)) (A.centre.continuous.prodMk A.coords.continuous) univ
  let g : (Coord (j + 2) × ℝ × (Coord (j + 2) →L[ℝ] Coord (j + 2))) × (Fin (j + 1) → ℝ) × ℝ ×
      (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) → Fin (j + 2) → ℝ := fun z ↦
    Fin.snoc (fun r ↦ (if r = Fin.last j then z.1.2.1 else z.2.1 r) + axisRows p (z.1.2.2 z.1.1) r)
      (z.2.2.1 + z.2.2.2 z.1.1 z.1.1)
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_pi.2 fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp only [g, Fin.snoc_last]
      exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
        (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).clm_apply
          (contDiff_fst.comp contDiff_fst)).clm_apply (contDiff_fst.comp contDiff_fst))
    | cast i =>
      simp only [g, Fin.snoc_castSucc]
      refine ContDiff.add ?_ ((contDiff_apply ℝ ℝ i).comp ((axisRows p).contDiff.comp
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).clm_apply
          (contDiff_fst.comp contDiff_fst))))
      split_ifs
      · exact contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
      · exact (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  exact IsSmoothAlongFibres.comp_contDiff (g := g) hg
    (hE.prodMk (hshift.prodMk (hprof.prodMk hform))) isOpen_univ

/-- The times are continuous. -/
theorem continuous_axisTimes : Continuous fun q ↦ A.axisTimes p q :=
  continuousOn_univ.1 h.isSmoothAlongFibres_axisTimes.continuousOn

/-- The derivative of the times along a line across the axis. -/
theorem fibreDeriv_axisTimes_across (q : Coord (j + 2) × P) {v : Coord (j + 2)}
    (hv : A.coords q.2 v p = 0) :
    fibreDeriv (fun q ↦ A.axisTimes p q) q v =
      Fin.snoc (axisRows p (A.coords q.2 v)) (2 * A.form (A.axisTime p q, q.2) q.1 v) := by
  obtain ⟨u, s⟩ := q
  have hd := ((h.isSmoothAlongFibres_axisTimes).hasFDerivAt (q := (u, s)) trivial)
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  refine h₁.unique (hasDerivAt_pi.2 fun r ↦ ?_)
  have hX : ∀ t : ℝ, A.axisTime p (u + t • v, s) = A.axisTime p (u, s) := fun t ↦ by
    simp [AxisModel.axisTime, hv]
  cases r using Fin.lastCases with
  | last =>
    simp only [Function.comp_def, AxisModel.axisTimes_last, hX, Fin.snoc_last]
    have e : (fun t : ℝ ↦ A.profile (A.axisTime p (u, s), s) +
        A.form (A.axisTime p (u, s), s) (u + t • v) (u + t • v)) =
        fun t ↦ A.profile (A.axisTime p (u, s), s) + A.form (A.axisTime p (u, s), s) u u +
          t * (2 * A.form (A.axisTime p (u, s), s) u v) +
          t ^ 2 * A.form (A.axisTime p (u, s), s) v v := funext fun t ↦ by
      simp [h.symm _ v u]
      ring
    rw [e]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      (2 * A.form (A.axisTime p (u, s), s) u v)).const_add _).fun_add
        (((hasDerivAt_pow 2 (0 : ℝ))).mul_const (A.form (A.axisTime p (u, s), s) v v))
  | cast i =>
    simp only [Function.comp_def, AxisModel.axisTimes_castSucc, hX, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (axisRows p (A.coords s v) i)).const_add
      (axisRows p (A.coords s u) i)).const_add (A.axisBase (A.axisTime p (u, s), s) i)

/-- At a point of the axis the last time moves along it as the profile. -/
theorem fibreDeriv_axisTimes_axis {u : Coord (j + 2)} {s : P} (hu : ∀ i, i ≠ p → A.coords s u i = 0)
    {a : Coord (j + 2)} (ha : A.coords s a = Pi.single p 1) :
    fibreDeriv (fun q ↦ A.axisTimes p q) (u, s) a (Fin.last (j + 1)) =
      deriv (fun x ↦ A.profile (x, s)) (A.axisTime p (u, s)) := by
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := (u, s)) trivial)
    (Fin.last (j + 1))
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • a) a 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
  have e : ((fun x ↦ A.axisTimes p (x, s) (Fin.last (j + 1))) ∘ fun t : ℝ ↦ u + t • a) =
      fun t ↦ A.profile (A.axisTime p (u, s) + t, s) := funext fun t ↦ by
    have hX : A.axisTime p (u + t • a, s) = A.axisTime p (u, s) + t := by
      simp [AxisModel.axisTime, ha]
      ring
    rw [Function.comp_apply, AxisModel.axisTimes_last, hX, h.kernel _ (u + t • a) fun i hi ↦ by
      simp [hu i hi, ha, hi]]
    simp
  rw [e]
  have hg : HasDerivAt (fun x ↦ A.profile (x, s))
      (deriv (fun x ↦ A.profile (x, s)) (A.axisTime p (u, s))) (A.axisTime p (u, s) + 0) := by
    rw [add_zero]
    exact ((h.fold.smooth.1 (_, s) trivial).differentiableAt (by simp)).hasDerivAt
  exact hg.comp_const_add (A.axisTime p (u, s)) 0

/-- The derivative of the time before the last. -/
theorem fibreDeriv_axisTimes_penult (q : Coord (j + 2) × P) (v : Coord (j + 2)) :
    fibreDeriv (fun q ↦ A.axisTimes p q) q v (Fin.last j).castSucc = A.coords q.2 v p := by
  obtain ⟨u, s⟩ := q
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := (u, s)) trivial)
    (Fin.last j).castSucc
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
  simpa [Function.comp_def, AxisModel.axisTimes_penult, AxisModel.axisTime] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (A.coords s v p)).const_add (A.coords s u p)).const_add
      (A.centre s)

/-- **Where the form sees a direction across the axis killing the rows from `r` on, the times
from `r` on take every value**: first the axis, then the rows, then the last time. -/
theorem exists_axisTimes_eq_of_form_ne {u : Coord (j + 2)} {s : P} {a : Coord (j + 2)}
    (ha : A.coords s a = Pi.single p 1) {r : Fin (j + 1)} (hr : j ≤ (r : ℕ) + p)
    {v₁ : Coord (j + 2)} (hv₁p : A.coords s v₁ p = 0)
    (hv₁r : ∀ r', r ≤ r' → axisRows p (A.coords s v₁) r' = 0)
    (hv₁ : A.form (A.axisTime p (u, s), s) u v₁ ≠ 0) (w : Fin (j + 2) → ℝ) :
    ∃ v, ∀ r', r.castSucc ≤ r' → fibreDeriv (fun q ↦ A.axisTimes p q) (u, s) v r' = w r' := by
  set D := fibreDeriv (fun q ↦ A.axisTimes p q) (u, s)
  set X := A.axisTime p (u, s)
  -- first the axis, then the rows, then the last time
  set d := w (Fin.last j).castSucc • D a
  obtain ⟨v₀, hv₀⟩ := (h.bijective s).2 fun i ↦
    if hlt : (i : ℕ) < p ∧ (p : ℕ) ≤ j + i then
      w (⟨j + i - p, by omega⟩ : Fin (j + 1)).castSucc -
        d (⟨j + i - p, by omega⟩ : Fin (j + 1)).castSucc
    else 0
  have hv₀p : A.coords s v₀ p = 0 := by rw [hv₀]; simp
  set v := w (Fin.last j).castSucc • a + v₀
  set c := (w (Fin.last (j + 1)) - D v (Fin.last (j + 1))) /
    (2 * A.form (X, s) u v₁)
  refine ⟨v + c • v₁, fun r' hr' ↦ ?_⟩
  rw [map_add, map_smul, show D v₁ = _ from h.fibreDeriv_axisTimes_across (u, s) hv₁p]
  cases r' using Fin.lastCases with
  | last =>
    simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hv₁), add_sub_cancel]
  | cast r' =>
    have hle : (r : ℕ) ≤ r' := hr'
    simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_castSucc,
      hv₁r r' (Fin.castSucc_le_castSucc_iff.1 hr'), smul_eq_mul, mul_zero, add_zero, v,
      map_add, map_smul]
    rw [show D v₀ = _ from h.fibreDeriv_axisTimes_across (u, s) hv₀p, Fin.snoc_castSucc,
      axisRows_apply_of_le _ _ (show j ≤ (r' : ℕ) + p by omega), hv₀]
    rcases eq_or_lt_of_le (Fin.le_last r') with rfl | hlt
    · simp [D, h.fibreDeriv_axisTimes_penult, ha]
    · have hlt' : (r' : ℕ) < j := hlt
      have hcond : ((⟨r' + p - j, by omega⟩ : Fin (j + 2)) : ℕ) < p ∧
          (p : ℕ) ≤ j + ((⟨r' + p - j, by omega⟩ : Fin (j + 2)) : ℕ) := by
        simp only
        omega
      have he : (⟨j + ((r' : ℕ) + p - j) - p, by omega⟩ : Fin (j + 1)) = r' :=
        Fin.ext (by simp only; omega)
      dsimp only
      rw [dif_pos hcond]
      simp only [he, d, Pi.smul_apply, smul_eq_mul, add_sub_cancel]

/-- **Submersiveness over the intervals.** -/
theorem exists_axisTimes_eq {q : Coord (j + 2) × P} (hq : A.axisTimes p q ∈ A.grid.span q.2)
    (r : Fin (j + 2)) (i : Fin (k r + 1))
    (hi : A.axisTimes p q r ∈ Icc (A.grid.lo r i q.2) (A.grid.hi r i q.2))
    (w : Fin (j + 2) → ℝ) :
    ∃ v, ∀ r', r ≤ r' → fibreDeriv (fun q ↦ A.axisTimes p q) q v r' = w r' := by
  obtain ⟨u, s⟩ := q
  simp only at hq hi ⊢
  set D := fibreDeriv (fun q ↦ A.axisTimes p q) (u, s)
  set X := A.axisTime p (u, s) with hXdef
  have hXspan : X ∈ Ioo (A.grid.lo (Fin.last j).castSucc 0 s)
      (A.grid.hi (Fin.last j).castSucc (Fin.last _) s) := by
    simpa only [AxisModel.axisTimes_penult] using hq (Fin.last j).castSucc
  obtain ⟨a, ha, hka⟩ := h.exists_axis s
  set u₀ := u - A.coords s u p • a
  have hu₀p : A.coords s u₀ p = 0 := by simp [u₀, ha]
  have hform : ∀ v, A.form (X, s) u₀ v = A.form (X, s) u v := fun v ↦ by
    simp [u₀, hka X]
  -- where the point is on the axis its last time is the profile
  have haxis : u₀ = 0 → (∀ i, i ≠ p → A.coords s u i = 0) ∧
      A.axisTimes p (u, s) (Fin.last (j + 1)) = A.profile (X, s) := fun e ↦ by
    have hu : ∀ i, i ≠ p → A.coords s u i = 0 := fun i hi ↦ by
      rw [show u = A.coords s u p • a from sub_eq_zero.1 e]
      simp [ha, hi]
    refine ⟨hu, ?_⟩
    rw [AxisModel.axisTimes_last, h.kernel _ u hu]
    simp [hXdef]
  have hfold : u₀ = 0 → X ∈ Ioo (A.left s) (A.right s) := fun e ↦
    h.fold.mem_Ioo_of_mem_span fun r ↦ by
      fin_cases r
      · exact hXspan
      · have := hq (Fin.last (j + 1))
        rw [(haxis e).2] at this
        exact this
  cases r using Fin.lastCases with
  | last =>
    by_cases hv : ∃ v, D v (Fin.last (j + 1)) ≠ 0
    · obtain ⟨v, hv⟩ := hv
      refine ⟨(w (Fin.last (j + 1)) / D v (Fin.last (j + 1))) • v, fun r' hr ↦ ?_⟩
      rw [show r' = Fin.last (j + 1) from le_antisymm (Fin.le_last _) hr, map_smul, Pi.smul_apply,
        smul_eq_mul, div_mul_cancel₀ _ hv]
    · push Not at hv
      have hu₀ : u₀ = 0 := h.eq_zero_of_flat (X, s) hu₀p fun v hv' ↦ by
        have := hv v
        rw [show D v = _ from h.fibreDeriv_axisTimes_across (u, s) hv', Fin.snoc_last] at this
        rw [hform]
        simpa using this
      have hd := hv a
      rw [show D a _ = _ from h.fibreDeriv_axisTimes_axis (haxis hu₀).1 ha] at hd
      rw [(haxis hu₀).2] at hi
      exact absurd hd (h.fold.rise s X (Ioo_subset_Icc_self (hfold hu₀)) i hi).ne'
  | cast r =>
    by_cases hr : (r : ℕ) + p < j
    · simp only [AxisModel.axisTimes_castSucc, axisRows_apply_of_lt _ _ hr, add_zero,
        AxisModel.axisBase, if_neg (show r ≠ Fin.last j from fun e ↦ by simp [e] at hr)] at hi
      exact absurd hi (h.untimed r hr i s X (Ioo_subset_Icc_self hXspan))
    push Not at hr
    by_cases hv : ∃ v, A.coords s v p = 0 ∧
        (∀ r', r ≤ r' → axisRows p (A.coords s v) r' = 0) ∧ A.form (X, s) u₀ v ≠ 0
    · obtain ⟨v₁, hv₁p, hv₁r, hv₁⟩ := hv
      rw [hform] at hv₁
      exact h.exists_axisTimes_eq_of_form_ne ha hr hv₁p hv₁r hv₁ w
    · push Not at hv
      rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hlt
      · have hu₀ : u₀ = 0 := h.eq_zero_of_flat (X, s) hu₀p fun v hv' ↦ hv v hv' fun r' hr' ↦ by
          rw [show r' = Fin.last j from le_antisymm (Fin.le_last _) hr', axisRows_last, hv']
        have hX := hfold hu₀
        rw [AxisModel.axisTimes_penult] at hi
        rcases h.fold.first s i with hle | hle
        · exact absurd (hi.2.trans hle) hX.1.not_ge
        · exact absurd (hle.trans hi.1) hX.2.not_ge
      · have hrj : (r : ℕ) < j := hlt
        have hrow : axisRows p (A.coords s u₀) r = axisRows p (A.coords s u) r := by
          simp only [axisRows_apply_of_le _ _ hr, u₀, map_sub, map_smul, ha, Pi.sub_apply,
            Pi.smul_apply]
          rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp only; omega)), smul_zero, sub_zero]
        simp only [AxisModel.axisTimes_castSucc, AxisModel.axisBase, if_neg hlt.ne] at hi
        have hle := h.row r hrj hr i s X (Ioo_subset_Icc_self hXspan) X
          (Ioo_subset_Icc_self hXspan) u₀ ⟨hu₀p, fun v hv' hvr ↦ hv v hv' hvr⟩ (by rwa [hrow])
        have hlast := (hq (Fin.last (j + 1))).1
        rw [AxisModel.axisTimes_last] at hlast
        rw [hform, h.symm, hform] at hle
        linarith

/-- The region of a model is open. -/
theorem isOpen_dom : IsOpen {q | A.axisTimes p q ∈ A.grid.span q.2} := by
  rw [show {q : Coord (j + 2) × P | A.axisTimes p q ∈ A.grid.span q.2} =
      ⋂ r, {q | A.axisTimes p q r ∈ Ioo (A.grid.lo r 0 q.2) (A.grid.hi r (Fin.last (k r)) q.2)} from
    Set.ext fun q ↦ (mem_iInter (s := fun r : Fin (j + 2) ↦ {q : Coord (j + 2) × P |
      A.axisTimes p q r ∈ Ioo (A.grid.lo r 0 q.2) (A.grid.hi r (Fin.last (k r)) q.2)})).symm]
  refine isOpen_iInter_of_finite fun r ↦ ?_
  have hc : Continuous fun q ↦ A.axisTimes p q r :=
    (continuous_apply r).comp h.continuous_axisTimes
  exact (isOpen_lt ((A.grid.lo r 0).continuous.comp continuous_snd) hc).inter
    (isOpen_lt hc ((A.grid.hi r _).continuous.comp continuous_snd))

/-- Points over a compact set of times and parameters are bounded: on unit vectors the rows and
the form do not vanish together. -/
theorem exists_norm_le {K : Set (Coord (j + 2) × P)} (hK : IsCompact K) :
    ∃ R, ∀ q, (A.axisTimes p q, q.2) ∈ K → ‖q.1‖ ≤ R := by
  set Z := (fun y : Coord (j + 2) × P ↦ (y.1 (Fin.last j).castSucc, y.2)) '' K
  have hZ : IsCompact Z := hK.image (by fun_prop)
  have hs := continuousOn_univ.1 h.smooth_shift.continuousOn
  have hμ := continuousOn_univ.1 h.fold.smooth.continuousOn
  have hH := continuousOn_univ.1 h.smooth_form.continuousOn
  have hbase : Continuous fun z ↦ A.axisBase z := continuous_pi fun r ↦ by
    unfold AxisModel.axisBase
    split_ifs
    · exact A.centre.continuous.comp continuous_snd
    · exact (continuous_apply r).comp hs
  obtain ⟨b₁, hb₁⟩ := (hK.image (f := fun y : Coord (j + 2) × P ↦
    ‖Fin.init y.1 - A.axisBase (y.1 (Fin.last j).castSucc, y.2)‖) (by fun_prop)).bddAbove
  obtain ⟨b₂, hb₂⟩ := (hK.image (f := fun y : Coord (j + 2) × P ↦
    |y.1 (Fin.last (j + 1)) - A.profile (y.1 (Fin.last j).castSucc, y.2)|) (by fun_prop)).bddAbove
  let f : Coord (j + 2) × ℝ × P → ℝ := fun z ↦
    max ‖axisRows p (A.coords z.2.2 z.1)‖ |A.form z.2 z.1 z.1|
  have hf : Continuous f := by fun_prop
  obtain ⟨δ, hδ, hδf⟩ := ((isCompact_sphere (0 : Coord (j + 2)) 1).prod hZ).exists_forall_le'
    hf.continuousOn (a := 0) fun z hz ↦ by
      by_contra hle
      have h₁ : axisRows p (A.coords z.2.2 z.1) = 0 :=
        norm_le_zero_iff.1 ((le_max_left _ _).trans (not_lt.1 hle))
      have h₂ : A.form z.2 z.1 z.1 = 0 :=
        abs_nonpos_iff.1 ((le_max_right _ _).trans (not_lt.1 hle))
      have hrow : ∀ i, i ≤ p → (p : ℕ) ≤ j + i → A.coords z.2.2 z.1 i = 0 := fun i hi hi' ↦ by
        have hi'' : (i : ℕ) ≤ p := hi
        have := congrFun h₁ ⟨j + i - p, by omega⟩
        rw [axisRows_apply_of_le _ _ (by simp only; omega)] at this
        rwa [show (⟨j + (i : ℕ) - p + p - j, by omega⟩ : Fin (j + 2)) = i from
          Fin.ext (by simp only; omega)] at this
      have hz0 : z.1 ≠ 0 := fun e ↦ one_ne_zero <|
        (mem_sphere_zero_iff_norm.1 hz.1).symm.trans (by rw [e, norm_zero])
      by_cases htop : (p : ℕ) ≤ j
      · exact (h.pos z.2 z.1 hz0 fun i hi ↦ hrow i hi (by omega)).ne' h₂
      · exact (h.neg_of_orth z.2 hz0 (hrow p le_rfl (by omega)) fun w hw ↦ by
          have : w = 0 := (h.bijective z.2.2).1 <| (funext fun i ↦ hw i (by
            rw [Fin.le_def]; omega)).trans (map_zero _).symm
          simp [this]).ne h₂
  refine ⟨max 1 (max (b₁ / δ) (b₂ / δ)), fun q hq ↦ ?_⟩
  rcases le_or_gt ‖q.1‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  have hr : 0 < ‖q.1‖ := one_pos.trans h1
  have hzmem : (A.axisTime p q, q.2) ∈ Z := ⟨_, hq, by simp [AxisModel.axisTime]⟩
  have hla : ‖axisRows p (A.coords q.2 q.1)‖ ≤ b₁ := by
    refine le_trans (le_of_eq (congrArg norm (funext fun r ↦ ?_))) (hb₁ ⟨_, hq, rfl⟩)
    simp [Fin.init, AxisModel.axisTime]
  have hlb : |A.form (A.axisTime p q, q.2) q.1 q.1| ≤ b₂ := by
    refine le_trans (le_of_eq (congrArg abs ?_)) (hb₂ ⟨_, hq, rfl⟩)
    simp [AxisModel.axisTime]
  have hmem : (‖q.1‖⁻¹ • q.1, A.axisTime p q, q.2) ∈
      Metric.sphere (0 : Coord (j + 2)) 1 ×ˢ Z :=
    ⟨by simp [norm_smul, inv_mul_cancel₀ hr.ne'], hzmem⟩
  rcases le_max_iff.1 (hδf _ hmem) with hl | hl
  · simp only [map_smul, norm_smul, norm_inv, norm_norm] at hl
    rw [le_inv_mul_iff₀ hr] at hl
    exact le_max_of_le_right (le_max_of_le_left ((le_div_iff₀ hδ).2 (hl.trans hla)))
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_norm] at hl
    rw [le_inv_mul_iff₀ hr, le_inv_mul_iff₀ hr] at hl
    refine le_max_of_le_right (le_max_of_le_right ((le_div_iff₀ hδ).2 ?_))
    exact le_trans (le_mul_of_one_le_left (by positivity) h1.le) (hl.trans hlb)

/-- The points of a model are smooth along fibres. -/
theorem isSmoothAlongFibres_param :
    IsSmoothAlongFibres (fun q ↦ (A.place q, A.axisTimes p q)) univ :=
  h.smooth_place.prodMk h.isSmoothAlongFibres_axisTimes

/-- The derivative of the points of a model along the fibre. -/
theorem deriv_axisPatches (q : Coord (j + 2) × P) :
    (axisPatches p A).deriv 0 q =
      (fibreDeriv A.place q).prod (fibreDeriv (fun q ↦ A.axisTimes p q) q) :=
  ((h.smooth_place.hasFDerivAt (q := q) trivial).prodMk
    (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := q) trivial)).fderiv

/-- Over a compact space of parameters the points over the box are bounded. -/
theorem exists_dom_norm_le [CompactSpace P] :
    ∃ R, ∀ q, A.axisTimes p q ∈ A.grid.span q.2 → ‖q.1‖ ≤ R := by
  obtain ⟨b, hb⟩ := (isCompact_range (show Continuous fun s ↦ ∑ r,
    (|A.grid.lo r 0 s| + |A.grid.hi r (Fin.last _) s|) by fun_prop)).bddAbove
  obtain ⟨R, hR⟩ := h.exists_norm_le
    ((isCompact_closedBall (0 : Coord (j + 2)) b).prod (isCompact_univ (X := P)))
  refine ⟨R, fun q hq ↦ hR q ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩⟩
  have h₀ := hb ⟨q.2, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_trans (Finset.sum_nonneg fun r _ ↦ by positivity) h₀)).2
    fun r ↦ le_trans ?_ h₀
  refine le_trans ?_ (Finset.single_le_sum (f := fun r ↦ |A.grid.lo r 0 q.2| +
    |A.grid.hi r (Fin.last _) q.2|) (fun r _ ↦ by positivity) (Finset.mem_univ r))
  have h₁ := hq r
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    linarith [h₁.1, h₁.2, neg_abs_le (A.grid.lo r 0 q.2),
      le_abs_self (A.grid.hi r (Fin.last _) q.2),
      abs_nonneg (A.grid.lo r 0 q.2), abs_nonneg (A.grid.hi r (Fin.last _) q.2)]

/-- The frames of a model are continuous. -/
theorem continuous_tiltedFrame : Continuous (A.tiltedFrame p) := by
  have hX : Continuous fun q : Coord (j + 2) × P ↦ (A.axisTime p q, q.2) :=
    (continuousOn_univ.1 (A.isSmoothAlongFibres_axisTime p).continuousOn).prodMk continuous_snd
  refine continuous_pi fun i ↦ ?_
  have hM := (continuous_apply i).comp (h.continuous_frame.comp hX)
  exact hM.add ((((continuous_apply p).comp
    ((A.coords.continuous.comp continuous_snd).clm_apply hM))).smul h.continuous_tilt)

/-- The frames of a model are independent. -/
theorem linearIndependent_tiltedFrame (q : Coord (j + 2) × P) :
    LinearIndependent ℝ (A.tiltedFrame p q) := by
  let T : Coord (j + 2) →ₗ[ℝ] Coord (j + 2) := LinearMap.id +
    (((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).comp
      (A.coords q.2 : Coord (j + 2) →ₗ[ℝ] Coord (j + 2)))).smulRight (A.tilt q)
  refine (h.frame_indep (A.axisTime p q, q.2)).map' T (LinearMap.ker_eq_bot'.2 fun w hw ↦ ?_)
  have hw' : w + A.coords q.2 w p • A.tilt q = 0 := hw
  have e := congrFun (congrArg (A.coords q.2) hw') p
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h.tilt_cross, smul_zero, add_zero,
    map_zero, Pi.zero_apply] at e
  simpa [e] using hw'

/-- **The patch of a model is placed.** -/
theorem isPlaced [T2Space P] [CompactSpace P] : (axisPatches p A).IsPlaced A.grid where
  isOpen _ := h.isOpen_dom
  smooth _ := h.isSmoothAlongFibres_param.mono (subset_univ _)
  continuousOn_frame _ := h.continuous_tiltedFrame.continuousOn
  inj {s i i' u u'} _ _ e := by
    refine ⟨Subsingleton.elim (α := Fin 1) i i', h.inj_place s u u' ?_ (congrArg Prod.fst e :)⟩
    rw [← AxisModel.axisTimes_penult, ← AxisModel.axisTimes_penult]
    exact congrFun (congrArg Prod.snd e :) _
  injective_deriv {i q} _ := by
    refine (injective_iff_map_eq_zero _).2 fun v e ↦ ?_
    rw [show (axisPatches p A).deriv i q = _ from h.deriv_axisPatches q] at e
    refine h.imm_place q v ?_ (congrArg Prod.fst e :)
    rw [← h.fibreDeriv_axisTimes_penult q v]
    exact congrFun (congrArg Prod.snd e :) _
  frame_indep {_ q} _ := h.linearIndependent_tiltedFrame q
  mem_span hq := hq
  proper i K hK hKbox := by
    obtain ⟨R, hR⟩ := h.exists_norm_le hK
    refine ((isCompact_closedBall (0 : Coord (j + 2)) R).prod
      (hK.image continuous_snd)).of_isClosed_subset ?_
      fun q hq ↦ ⟨mem_closedBall_zero_iff.2 (hR q hq.2), ⟨_, hq.2, rfl⟩⟩
    rw [show {q | q ∈ (axisPatches p A).dom i ∧ ((axisPatches p A).time i q, q.2) ∈ K} =
        (fun q ↦ (A.axisTimes p q, q.2)) ⁻¹' K from
      Set.ext fun q ↦ ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKbox _ hq, hq⟩⟩]
    exact hK.isClosed.preimage (h.continuous_axisTimes.prodMk continuous_snd)
  bounded i := by
    obtain ⟨R, hR⟩ := h.exists_dom_norm_le
    refine ((((isCompact_closedBall (0 : Coord (j + 2)) R).prod (isCompact_univ (X := P))).image
      (continuousOn_univ.1 h.smooth_place.continuousOn)).isBounded).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨mem_closedBall_zero_iff.2 (hR q hq), trivial⟩, rfl⟩
  regular {i q} hq r l hl w := by
    obtain ⟨v, hv⟩ := h.exists_axisTimes_eq hq r l hl w
    refine ⟨v, fun r' hr' ↦ ?_⟩
    rw [show (axisPatches p A).deriv i q = _ from h.deriv_axisPatches q]
    exact hv r' hr'

end IsAxisModel

end CobordismGeneral.Generation
