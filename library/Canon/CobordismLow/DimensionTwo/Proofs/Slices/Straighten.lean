import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Level
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.UpperTimeChange

/-!
# Straightening surfaces without critical points

A framed family of surfaces on which the last time has no critical point is pulled back along
affine changes of that time, which shrink it to the middle of its box while the intervals go to
the unit interval. At the first stage nothing changes, and at the last the family is the product
of its slice at the middle with the interval: the moved frame has no part along the slice in the
direction of the lift of the time.

## Main definitions

* `CobordismLow.Slices.straighten σ h u`: the family at a stage.

## Main results

* `CobordismLow.Slices.straighten_reindex`, `straighten_eq_self`: naturality and the first stage.
* `CobordismLow.Slices.mem_part_straighten_one`, `vec_straighten_one`: the last stage.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.Slices

variable {m l : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}

/-- The lower end of the box in the last direction. -/
def bottom (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) : ℝ := (I 1).lo 0 s

/-- The upper end of the box in the last direction. -/
def top (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) : ℝ := (I 1).hi (Fin.last _) s

/-- The ends of the box are continuous. -/
theorem continuous_bottom_top (I : IntervalGrid k l) :
    Continuous (bottom I) ∧ Continuous (top I) :=
  ⟨(I 1).continuous_lo 0, (I 1).continuous_hi _⟩

/-- The box is nonempty in the last direction. -/
theorem bottom_lt_top (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) :
    bottom I s < top I s :=
  (((I 1).monotone_lo s (Fin.zero_le (Fin.last _))).trans_lt ((I 1).lo_lt_hi _ s))

/-- The middle lies inside the box. -/
theorem middle_mem (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) :
    middle I s ∈ Ioo (bottom I s) (top I s) := by
  have := bottom_lt_top I s
  have e : middle I s = (bottom I s + top I s) / 2 := rfl
  constructor <;> linarith

/-- The grid at a stage, with the last intervals on the way to the unit interval. -/
def straightGrid (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    IntervalGrid k l :=
  fun i ↦ if i = 1 then (I i).combine (unitIntervals (k i) l) u else I i

/-- The first direction is kept. -/
theorem straightGrid_zero (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    straightGrid I u 0 = I 0 :=
  if_neg (by decide)

/-- The last direction is interpolated. -/
theorem straightGrid_one (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    straightGrid I u 1 = (I 1).combine (unitIntervals (k 1) l) u :=
  if_pos rfl

/-- The rate of the change of time at a stage. -/
def rate (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (s : Canon.TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) * (top I s - bottom I s) /
    ((1 - (u s : ℝ)) * (top I s - bottom I s) + u s)

/-- The width of a box at a stage is positive. -/
theorem width_pos (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (s : Canon.TopologicalSimplex l) :
    0 < (1 - (u s : ℝ)) * (top I s - bottom I s) + u s := by
  have := bottom_lt_top I s
  obtain ⟨h₀, h₁⟩ := (u s).2
  rcases h₀.eq_or_lt with h | h
  · simp [← h, this]
  · nlinarith

/-- The rate is continuous. -/
theorem continuous_rate (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    Continuous (rate I u) := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  obtain ⟨hb, ht⟩ := continuous_bottom_top I
  exact ((continuous_const.sub hu).mul (ht.sub hb)).div
    (((continuous_const.sub hu).mul (ht.sub hb)).add hu) fun s ↦ (width_pos I u s).ne'

/-- The constant part of the change of time at a stage. -/
def offset (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (s : Canon.TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) * bottom I s + u s * middle I s - rate I u s * ((1 - (u s : ℝ)) * bottom I s)

/-- The change of time at a stage: affine in the last time. -/
def straightTime (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) : Fin 2 → ℝ :=
  fun i ↦ (if i = 1 then rate I u x.2 else 1) * x.1 i + if i = 1 then offset I u x.2 else 0

/-- The first time is kept. -/
theorem straightTime_zero (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) : straightTime I u x 0 = x.1 0 := by
  simp [straightTime]

/-- The last time changes affinely. -/
theorem straightTime_one (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) :
    straightTime I u x 1 = rate I u x.2 * x.1 1 + offset I u x.2 := by
  simp [straightTime]

/-- The change of time is smooth along fibres. -/
theorem isSmoothAlongFibres_straightTime (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    IsSmoothAlongFibres (straightTime I u) univ := by
  have hu' : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  obtain ⟨hb, -⟩ := continuous_bottom_top I
  have hr := continuous_rate I u
  have hφ : Continuous fun s ↦ ((fun i : Fin 2 ↦ if i = 1 then rate I u s else 1),
      (fun i : Fin 2 ↦ if i = 1 then offset I u s else 0)) := by
    refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun i ↦ ?_)
    · by_cases hi : i = 1 <;> simp only [hi, if_true, if_false]
      · exact hr
      · exact continuous_const
    · by_cases hi : i = 1 <;> simp only [hi, if_true, if_false]
      · exact (((continuous_const.sub hu').mul hb).add (hu'.mul (continuous_middle I))).sub
          (hr.mul ((continuous_const.sub hu').mul hb))
      · exact continuous_const
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.1 * z.1 + z.2.2) (by fun_prop) hφ _

/-- The derivative of the change of time. -/
theorem fibreDeriv_straightTime (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) (w : Fin 2 → ℝ) :
    fibreDeriv (straightTime I u) x w = ![w 0, rate I u x.2 * w 1] := by
  let L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi fun i ↦ (if i = 1 then rate I u x.2 else 1) •
      ContinuousLinearMap.proj i
  have hf : (fun t ↦ straightTime I u (t, x.2)) =
      fun t ↦ L t + fun i ↦ if i = 1 then offset I u x.2 else 0 := rfl
  have h : fibreDeriv (straightTime I u) x = L := by
    rw [fibreDeriv, hf]
    exact (L.hasFDerivAt.add_const _).fderiv
  rw [h]
  funext i
  fin_cases i <;> simp [L]

variable (σ : StructuredFamily (framingStructure 2) m k a)

/-- The changes of time pull a family without critical points back. -/
theorem isUpperTimeChange_straight (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsUpperTimeChange (straightTime σ.family.intervals u) 1 σ.family.intervals
      (straightGrid σ.family.intervals u) σ.family.total where
  smooth := isSmoothAlongFibres_straightTime _ u
  mapsTo x hx := Fin.forall_fin_two.2 ⟨by
    have := hx 0
    rw [straightGrid_zero] at this
    simpa [straightTime_zero] using this, by
    have := hx 1
    rw [straightGrid_one] at this
    obtain ⟨hlo, hhi⟩ := this
    simp only [IntervalFamily.combine, unitIntervals] at hlo hhi
    set T := σ.family.intervals
    have hm := middle_mem T x.2
    have hw := width_pos T u x.2
    have hr : rate T u x.2 * ((1 - (u x.2 : ℝ)) * (top T x.2 - bottom T x.2) + u x.2) =
        (1 - (u x.2 : ℝ)) * (top T x.2 - bottom T x.2) := div_mul_cancel₀ _ hw.ne'
    obtain ⟨h₀, h₁⟩ := (u x.2).2
    have hr₀ : 0 ≤ rate T u x.2 := by
      refine div_nonneg (mul_nonneg (by linarith) ?_) hw.le
      linarith [bottom_lt_top T x.2]
    show straightTime T u x 1 ∈ Ioo (bottom T x.2) (top T x.2)
    rw [straightTime_one, offset]
    change (1 - (u x.2 : ℝ)) * bottom T x.2 + _ < _ at hlo
    change _ < (1 - (u x.2 : ℝ)) * top T x.2 + _ at hhi
    rcases h₁.eq_or_lt with he | he
    · have : rate T u x.2 = 0 := by simp [rate, he]
      simp [he, this, hm.1, hm.2]
    · have hr₁ : 0 < rate T u x.2 :=
        div_pos (mul_pos (by linarith) (sub_pos.2 (bottom_lt_top T x.2))) hw
      constructor <;> nlinarith [hm.1, hm.2]⟩
  apply_of_lt x j hj := by
    obtain rfl : j = 0 := by omega
    exact straightTime_zero _ u x
  congr x y hxy h j hj := by
    obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
    rw [straightTime_one, straightTime_one, hxy, h 1 le_rfl]
  surjects_or_translation p hp := Or.inl (h _ hp.2)
  submersive p hp := Fin.forall_fin_two.2 ⟨fun j hj ↦
    σ.family.isBordismFamily_total.submersive _ hp.2 0 j (by
      rw [straightGrid_zero] at hj
      simpa [timePoint, timeParam, straightTime_zero] using hj), fun _ _ ↦ h _ hp.2⟩

/-- A family without critical points at a stage of straightening. -/
def straighten (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (framingStructure 2) m k a :=
  σ.upperPullback (straightTime σ.family.intervals u) 1 (straightGrid σ.family.intervals u)
    (isUpperTimeChange_straight σ h u)

/-- Straightened families have no critical points. -/
theorem isRegular_straighten (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsRegular (straighten σ h u).family := by
  intro p hp w
  have hu := isUpperTimeChange_straight σ h u
  have hp' := (StructuredFamily.total_upperPullback hu).le hp
  obtain ⟨e, he, hew⟩ := h _ hp'.2 ![0, rate σ.family.intervals u p.2 * w 1]
  refine ⟨(e.1, ![e.2 0, w 1]), ?_, fun j hj ↦ ?_⟩
  · rw [show (straighten σ h u).family.total = _ from StructuredFamily.total_upperPullback hu,
      σ.family.isBordismFamily_total.verticalTangent_timePullback hu.isTimeChange hp']
    show (e.1, fibreDeriv (straightTime σ.family.intervals u) (timeParam p) ![e.2 0, w 1]) ∈
      verticalTangent σ.family.total (timePoint (straightTime σ.family.intervals u) p)
    rw [fibreDeriv_straightTime]
    have hz : (![(![e.2 0, w 1] : Fin 2 → ℝ) 0, rate σ.family.intervals u p.2 *
        (![e.2 0, w 1] : Fin 2 → ℝ) 1] : Fin 2 → ℝ) = e.2 :=
      funext (Fin.forall_fin_two.2 ⟨rfl, (hew 1 le_rfl).symm⟩)
    simp only [timeParam] at hz ⊢
    rw [hz]
    exact he
  · obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
    rfl

/-- Straightening commutes with reindexing along maps of parameters. -/
theorem straighten_reindex (σ : StructuredFamily (framingStructure 2) m k b)
    (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (straighten σ h u).reindex some (fun _ ↦ OrderHom.id) f =
      straighten (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _)
        (u.comp (Canon.TopologicalSimplex.map f)) :=
  (StructuredFamily.upperPullback_reindex σ _ 1 _ (isUpperTimeChange_straight σ h u) some
    (fun _ ↦ OrderHom.id) (fun _ ↦ OrderHom.id) f _ _
    (isUpperTimeChange_straight (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _)
      (u.comp (Canon.TopologicalSimplex.map f)))
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) fun _ _ ↦ rfl).symm

/-- At the first stage nothing changes. -/
theorem straighten_eq_self (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval))
    (hu : ∀ s, (u s : ℝ) = 0) : straighten σ h u = σ := by
  refine StructuredFamily.upperPullback_eq_self _ (funext (Fin.forall_fin_two.2
    ⟨straightGrid_zero _ u, ?_⟩)) fun x ↦
      funext (Fin.forall_fin_two.2 ⟨straightTime_zero _ u x, ?_⟩)
  · rw [straightGrid_one]
    ext t s <;> simp [IntervalFamily.combine, hu]
  · rw [straightTime_one, offset, show rate σ.family.intervals u x.2 = 1 by
      simp [rate, hu, (sub_pos.2 (bottom_lt_top σ.family.intervals x.2)).ne']]
    simp [hu]

/-- The grid at the last stage. -/
theorem straightGrid_eq_suspGrid (I : IntervalGrid k l) :
    straightGrid I (ContinuousMap.const _ 1) = suspGrid fun j ↦ I j.castSucc := by
  refine funext (Fin.forall_fin_two.2 ⟨straightGrid_zero _ _, ?_⟩)
  rw [straightGrid_one, suspGrid_one]
  ext t s <;> simp [IntervalFamily.combine, unitIntervals]

/-- At the last stage every time goes to the middle. -/
theorem straightTime_const_one (I : IntervalGrid k l)
    (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) :
    straightTime I (ContinuousMap.const _ 1) x = ![x.1 0, middle I x.2] := by
  refine funext (Fin.forall_fin_two.2 ⟨straightTime_zero _ _ x, ?_⟩)
  rw [straightTime_one]
  simp [offset, rate]

/-- The lift of a last time with respect to a frame. -/
theorem timesLift_one_eq (v : Fin 2 → Ambient 2) (hv : (v 0).2 1 ^ 2 + (v 1).2 1 ^ 2 ≠ 0)
    (ν : Fin 2 → ℝ) : timesLift 1 v ν =
      (ν 1 / ((v 0).2 1 ^ 2 + (v 1).2 1 ^ 2)) • ((v 0).2 1 • v 0 + (v 1).2 1 • v 1) := by
  set r := (v 0).2 1 ^ 2 + (v 1).2 1 ^ 2 with hr
  have hG : (upperGram 1 v)⁻¹ = Matrix.diagonal ![1, r⁻¹] := by
    refine Matrix.inv_eq_right_inv (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp [upperGram, upperTimesMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, ← hr, hv]
  simp only [timesLift, LinearMap.comp_apply, Fintype.linearCombination_apply,
    Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec, hG, Fin.sum_univ_two, smul_add, smul_smul]
  congr 2 <;>
    simp [upperTimesMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] <;> ring

/-- A vector moved to a constant last time: its part along the lift of the time is taken off. -/
theorem upperFrame_straightTime_one (I : IntervalGrid k l) (v : Fin 2 → Ambient 2)
    (hv : (v 0).2 1 ^ 2 + (v 1).2 1 ^ 2 ≠ 0) (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
    (i : Fin 2) :
    upperFrame (straightTime I (ContinuousMap.const _ 1)) 1 v x i =
      ((v i).1 - ((v i).2 1 / ((v 0).2 1 ^ 2 + (v 1).2 1 ^ 2)) •
          ((v 0).2 1 • (v 0).1 + (v 1).2 1 • (v 1).1),
        ![(v i).2 0 - (v i).2 1 / ((v 0).2 1 ^ 2 + (v 1).2 1 ^ 2) *
          ((v 0).2 1 * (v 0).2 0 + (v 1).2 1 * (v 1).2 0), (v i).2 1]) := by
  have hd : fibreDeriv (straightTime I (ContinuousMap.const _ 1)) x (v i).2 - (v i).2 =
      ![0, -(v i).2 1] := by
    rw [fibreDeriv_straightTime]
    funext j
    fin_cases j <;> simp [rate]
  have hup : upperFrame (straightTime I (ContinuousMap.const _ 1)) 1 v x i =
      v i + timeMask 1 (timesLift 1 v ![0, -(v i).2 1]) := by
    rw [← hd]
    rfl
  rw [hup, timesLift_one_eq v hv]
  refine Prod.ext (funext fun q ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [timeMask, Matrix.mulVec_diagonal] <;> ring

/-- The members at the last stage are products with the interval of the members at the middle. -/
theorem mem_part_straighten_one (h : IsRegular σ.family) {β : Fin m} {p : Point 2 a.len} :
    p ∈ (straighten σ h (ContinuousMap.const _ 1)).family.part β ↔
      timeParam p ∈ (suspGrid fun j ↦ σ.family.intervals j.castSucc).box ∧
        ((p.1.1, ![p.1.2 0, middle σ.family.intervals p.2]), p.2) ∈ σ.family.part β := by
  show timeParam p ∈ (straightGrid σ.family.intervals _).box ∧
    timePoint (straightTime σ.family.intervals _) p ∈ _ ↔ _
  rw [straightGrid_eq_suspGrid, timePoint, straightTime_const_one]
  rfl

/-- The frames at the last stage. -/
theorem vec_straighten_one (h : IsRegular σ.family) {p : Point 2 a.len}
    (hp : p ∈ (straighten σ h (ContinuousMap.const _ 1)).family.total)
    (hp' : ((p.1.1, ![p.1.2 0, middle σ.family.intervals p.2]), p.2) ∈ σ.family.total) :
    ((straighten σ h (ContinuousMap.const _ 1)).str : Framing _).vec ⟨p, hp⟩ =
      upperFrame (straightTime σ.family.intervals (ContinuousMap.const _ 1)) 1
        ((σ.str : Framing σ.family.total).vec ⟨_, hp'⟩) (timeParam p) := by
  refine (StructuredFamily.vec_upperPullback (isUpperTimeChange_straight σ h _) hp).trans ?_
  congr 2
  refine Subtype.ext ?_
  show timePoint _ p = _
  rw [timePoint, straightTime_const_one]
  rfl

end CobordismLow.Slices
