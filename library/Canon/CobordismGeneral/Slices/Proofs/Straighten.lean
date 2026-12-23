import Canon.CobordismGeneral.Slices.Proofs.Slice
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Straighten
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.UpperTimeChange

/-!
# Straightening bordisms without critical points, in any dimension

A framed family without critical points of the last time is pulled back along affine changes of
that time, which shrink it to the middle of its box while the last intervals go to the unit
interval.  At the first stage nothing changes.  At the last stage the family is the product of its
slice with the interval, since the lift of the last time is the combination of the frame with the
last times as coefficients, scaled.

## Main definitions

* `CobordismGeneral.Slices.straighten σ h u`: the family at a stage.

## Main results

* `CobordismGeneral.Slices.straighten_reindex`, `straighten_eq_self`: naturality, the first stage.
* `CobordismGeneral.Slices.suspFamily_slice`: the product of the slice is the last stage.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism Matrix
open CobordismLow.Slices (IsRegular levelPoint middle continuous_middle unitIntervals
  mem_total_sliceFamily sliceFamily)
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Slices

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- The lower end of the box in the last direction. -/
def bottom (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) : ℝ :=
  (I (Fin.last n)).lo 0 s

/-- The upper end of the box in the last direction. -/
def top (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) : ℝ :=
  (I (Fin.last n)).hi (Fin.last _) s

/-- The box is nonempty in the last direction. -/
theorem bottom_lt_top (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) :
    bottom I s < top I s :=
  (((I _).monotone_lo s (Fin.zero_le (Fin.last _))).trans_lt ((I _).lo_lt_hi _ s))

/-- The grid at a stage, with the last intervals on the way to the unit interval. -/
def straightGrid (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    IntervalGrid k l :=
  fun i ↦ Fin.lastCases ((I (Fin.last n)).combine (unitIntervals _ l) u) (fun j ↦ I j.castSucc) i

/-- The last direction is interpolated. -/
theorem straightGrid_last (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    straightGrid I u (Fin.last n) = (I (Fin.last n)).combine (unitIntervals _ l) u :=
  Fin.lastCases_last

/-- The earlier directions are kept. -/
theorem straightGrid_castSucc (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) (j : Fin n) :
    straightGrid I u j.castSucc = I j.castSucc :=
  Fin.lastCases_castSucc (motive := fun i ↦ IntervalFamily (k i) l) j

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

/-- The constant part of the change of time at a stage. -/
def offset (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (s : Canon.TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) * bottom I s + u s * middle I s - rate I u s * ((1 - (u s : ℝ)) * bottom I s)

/-- The change of time at a stage: affine in the last time. -/
def straightTime (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) : Fin (n + 1) → ℝ :=
  fun i ↦ (if i = Fin.last n then rate I u x.2 else 1) * x.1 i +
    if i = Fin.last n then offset I u x.2 else 0

/-- The earlier times are kept. -/
theorem straightTime_castSucc (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) (j : Fin n) :
    straightTime I u x j.castSucc = x.1 j.castSucc := by
  simp [straightTime, Fin.castSucc_ne_last]

/-- The last time changes affinely. -/
theorem straightTime_last (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) :
    straightTime I u x (Fin.last n) = rate I u x.2 * x.1 (Fin.last n) + offset I u x.2 := by
  simp [straightTime]

/-- The change of time is smooth along fibres. -/
theorem isSmoothAlongFibres_straightTime (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) :
    IsSmoothAlongFibres (straightTime I u) univ := by
  have hu' : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  have hb : Continuous (bottom I) := (I _).continuous_lo 0
  have ht : Continuous (top I) := (I _).continuous_hi _
  have hr : Continuous (rate I u) := ((continuous_const.sub hu').mul (ht.sub hb)).div
    (((continuous_const.sub hu').mul (ht.sub hb)).add hu') fun s ↦ (width_pos I u s).ne'
  have hφ : Continuous fun s ↦ ((fun i : Fin (n + 1) ↦ if i = Fin.last n then rate I u s else 1),
      (fun i : Fin (n + 1) ↦ if i = Fin.last n then offset I u s else 0)) := by
    refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun i ↦ ?_)
    · by_cases hi : i = Fin.last n <;> simp only [hi, if_true, if_false]
      · exact hr
      · exact continuous_const
    · by_cases hi : i = Fin.last n <;> simp only [hi, if_true, if_false]
      · exact (((continuous_const.sub hu').mul hb).add (hu'.mul (continuous_middle I))).sub
          (hr.mul ((continuous_const.sub hu').mul hb))
      · exact continuous_const
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ z.2.1 * z.1 + z.2.2)
    (by fun_prop) hφ _

/-- The derivative of the change of time. -/
theorem fibreDeriv_straightTime (I : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, unitInterval))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) (w : Fin (n + 1) → ℝ) :
    fibreDeriv (straightTime I u) x w =
      fun i ↦ (if i = Fin.last n then rate I u x.2 else 1) * w i := by
  let L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    ContinuousLinearMap.pi fun i ↦ (if i = Fin.last n then rate I u x.2 else 1) •
      ContinuousLinearMap.proj i
  have hf : (fun t ↦ straightTime I u (t, x.2)) =
      fun t ↦ L t + fun i ↦ if i = Fin.last n then offset I u x.2 else 0 := rfl
  have h : fibreDeriv (straightTime I u) x = L := by
    rw [fibreDeriv, hf]
    exact (L.hasFDerivAt.add_const _).fderiv
  rw [h]
  rfl

variable (σ : StructuredFamily (framingStructure (n + 1)) m k a)

/-- The changes of time pull a family without critical points back. -/
theorem isUpperTimeChange_straight (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsUpperTimeChange (straightTime σ.family.intervals u) (Fin.last n) σ.family.intervals
      (straightGrid σ.family.intervals u) σ.family.total where
  smooth := isSmoothAlongFibres_straightTime _ u
  mapsTo x hx := Fin.lastCases (by
    have := hx (Fin.last n)
    rw [straightGrid_last] at this
    obtain ⟨hlo, hhi⟩ := this
    simp only [IntervalFamily.combine, unitIntervals] at hlo hhi
    set T := σ.family.intervals
    have hlt := bottom_lt_top T x.2
    have hm : middle T x.2 = (bottom T x.2 + top T x.2) / 2 := rfl
    have hw := width_pos T u x.2
    have hr : rate T u x.2 * ((1 - (u x.2 : ℝ)) * (top T x.2 - bottom T x.2) + u x.2) =
        (1 - (u x.2 : ℝ)) * (top T x.2 - bottom T x.2) := div_mul_cancel₀ _ hw.ne'
    obtain ⟨h₀, h₁⟩ := (u x.2).2
    change straightTime T u x (Fin.last n) ∈ Ioo (bottom T x.2) (top T x.2)
    rw [straightTime_last, offset]
    change (1 - (u x.2 : ℝ)) * bottom T x.2 + _ < _ at hlo
    change _ < (1 - (u x.2 : ℝ)) * top T x.2 + _ at hhi
    rcases h₁.eq_or_lt with he | he
    · have : rate T u x.2 = 0 := by simp [rate, he]
      simp only [this, he, sub_self, zero_mul, one_mul, mul_zero, sub_zero, zero_add, mem_Ioo]
      constructor <;> linarith
    · have hr₁ : 0 < rate T u x.2 :=
        div_pos (mul_pos (by linarith) (sub_pos.2 hlt)) hw
      constructor <;> nlinarith) fun j ↦ by
    have := hx j.castSucc
    rw [straightGrid_castSucc] at this
    change straightTime _ u x j.castSucc ∈ _
    rw [straightTime_castSucc]
    exact this
  apply_of_lt x j hj := by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj.ne
    exact straightTime_castSucc _ u x j
  congr x y hxy h j hj := by
    obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
    rw [straightTime_last, straightTime_last, hxy, h _ le_rfl]
  surjects_or_translation p hp := Or.inl (h _ hp.2)
  submersive p hp := Fin.lastCases (fun _ _ ↦ h _ hp.2) fun i j hj ↦
    σ.family.isBordismFamily_total.submersive _ hp.2 i.castSucc j (by
      rw [straightGrid_castSucc] at hj
      simpa [timePoint, timeParam, straightTime_castSucc] using hj)

/-- A family without critical points at a stage of straightening. -/
def straighten (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (framingStructure (n + 1)) m k a :=
  σ.upperPullback (straightTime σ.family.intervals u) (Fin.last n)
    (straightGrid σ.family.intervals u) (isUpperTimeChange_straight σ h u)

/-- Framed surfaces are straightened as in `CobordismLow.Slices`. -/
theorem straighten_one {k : Fin 2 → ℕ} (σ : StructuredFamily (framingStructure 2) m k a)
    (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    straighten σ h u = CobordismLow.Slices.straighten σ h u := by
  have hg : straightGrid σ.family.intervals u =
      CobordismLow.Slices.straightGrid σ.family.intervals u :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  unfold straighten CobordismLow.Slices.straighten
  congr 1

/-- Straightened families have no critical points. -/
theorem isRegular_straighten (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    IsRegular (straighten σ h u).family := by
  intro p hp w
  have hu := isUpperTimeChange_straight σ h u
  have hp' := (StructuredFamily.total_upperPullback hu).le hp
  set r := rate σ.family.intervals u p.2
  obtain ⟨e, he, hew⟩ := h _ hp'.2 (Pi.single (Fin.last n) (r * w (Fin.last n)))
  refine ⟨upVec (dropVec e) (w (Fin.last n)), ?_, fun j hj ↦ ?_⟩
  · rw [show (straighten σ h u).family.total = _ from StructuredFamily.total_upperPullback hu,
      σ.family.isBordismFamily_total.verticalTangent_timePullback hu.isTimeChange hp']
    change (e.1, fibreDeriv (straightTime σ.family.intervals u) (timeParam p)
        (upVec (dropVec e) (w (Fin.last n))).2) ∈
      verticalTangent σ.family.total (timePoint (straightTime σ.family.intervals u) p)
    rw [fibreDeriv_straightTime]
    convert he using 1
    refine Prod.ext rfl (funext (Fin.lastCases ?_ fun i ↦ ?_))
    · simpa [upVec_last, timeParam] using (hew _ le_rfl).symm
    · simp [upVec_castSucc, Fin.castSucc_ne_last, dropVec]
  · obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
    exact upVec_last _ _

/-- Straightening commutes with reindexing along maps of parameters. -/
theorem straighten_reindex (σ : StructuredFamily (framingStructure (n + 1)) m k b)
    (h : IsRegular σ.family) (u : C(Canon.TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (straighten σ h u).reindex some (fun _ ↦ OrderHom.id) f =
      straighten (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _)
        (u.comp (Canon.TopologicalSimplex.map f)) :=
  (StructuredFamily.upperPullback_reindex σ _ (Fin.last n) _ (isUpperTimeChange_straight σ h u)
    some (fun _ ↦ OrderHom.id) (fun _ ↦ OrderHom.id) f _ _
    (isUpperTimeChange_straight (σ.reindex some (fun _ ↦ OrderHom.id) f) (h.reindex _ _ _)
      (u.comp (Canon.TopologicalSimplex.map f)))
    (funext (Fin.lastCases (by
      simp only [IntervalGrid.reindex, straightGrid_last]
      rfl) fun j ↦ by
      simp only [IntervalGrid.reindex, straightGrid_castSucc]
      rfl)) fun _ _ ↦ rfl).symm

/-- At the first stage nothing changes. -/
theorem straighten_eq_self (h : IsRegular σ.family)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval))
    (hu : ∀ s, (u s : ℝ) = 0) : straighten σ h u = σ := by
  refine StructuredFamily.upperPullback_eq_self _
    (funext (Fin.lastCases ?_ fun j ↦ straightGrid_castSucc _ u j)) fun x ↦
      funext (Fin.lastCases ?_ fun j ↦ straightTime_castSucc _ u x j)
  · rw [straightGrid_last]
    ext t s <;> simp [IntervalFamily.combine, hu]
  · rw [straightTime_last, offset, show rate σ.family.intervals u x.2 = 1 by
      simp [rate, hu, (sub_pos.2 (bottom_lt_top σ.family.intervals x.2)).ne']]
    simp [hu]

/-- The grid at the last stage. -/
theorem straightGrid_eq_suspGrid (I : IntervalGrid k l) :
    straightGrid I (ContinuousMap.const _ 1) = suspGrid fun j ↦ I j.castSucc := by
  refine funext (Fin.lastCases ?_ fun j ↦ ?_)
  · rw [straightGrid_last, suspGrid_last]
    ext t s <;> simp [IntervalFamily.combine, unitIntervals]
  · rw [straightGrid_castSucc, suspGrid_castSucc]

/-- At the last stage every last time goes to the middle. -/
theorem straightTime_const_one (I : IntervalGrid k l)
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) :
    straightTime I (ContinuousMap.const _ 1) x =
      Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ x.1 j.castSucc) (middle I x.2) := by
  refine funext (Fin.lastCases ?_ fun j ↦ ?_)
  · rw [straightTime_last, Fin.snoc_last]
    simp [offset, rate]
  · rw [straightTime_castSucc, Fin.snoc_castSucc]

/-- The lift of a last time with respect to a tuple: the multiple of the combination with the
last times as coefficients. -/
theorem timesLift_last_eq (v : Fin (n + 1) → Ambient (n + 1)) (hv : lastTimes v ≠ 0)
    (hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n))
    (ν : Fin (n + 1) → ℝ) :
    timesLift (Fin.last n) v ν = (ν (Fin.last n) / (lastTimes v ⬝ᵥ lastTimes v)) •
      ∑ c, lastTimes v c • v c := by
  have hP : ∀ y : Fin (n + 1) → ℝ, (upperTimesMatrix (Fin.last n) v)ᵀ *ᵥ y =
      y (Fin.last n) • lastTimes v := fun y ↦ funext fun c ↦ by
    simp [upperTimesMatrix, mulVec, dotProduct, lastTimes, mul_comm]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, timesLift (Fin.last n) v ν = r • ∑ c, lastTimes v c • v c := by
    simp only [timesLift, LinearMap.comp_apply, Fintype.linearCombination_apply,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hP]
    exact ⟨_, by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ ↦ (smul_smul _ _ _).symm⟩
  have hl := timesLift_snd hs ν (j := Fin.last n) le_rfl
  rw [hr] at hl
  simp only [Prod.smul_snd, Pi.smul_apply, sum_smul_last, smul_eq_mul] at hl
  rw [hr, ← hl, mul_div_assoc, div_self fun h ↦ hv (dotProduct_self_eq_zero.1 h), mul_one]

/-- A vector of a frame moved to a constant last time is the part along the level with the old
last time. -/
theorem upperFrame_straightTime_one (I : IntervalGrid k l) (v : Fin (n + 1) → Ambient (n + 1))
    (hv : lastTimes v ≠ 0)
    (hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last n))
    (x : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l) :
    upperFrame (straightTime I (ContinuousMap.const _ 1)) (Fin.last n) v x =
      suspFrame (sliceValue v hv) := by
  funext i
  have hd : fibreDeriv (straightTime I (ContinuousMap.const _ 1)) x (v i).2 - (v i).2 =
      Pi.single (Fin.last n) (-lastTimes v i) := by
    rw [fibreDeriv_straightTime]
    refine funext (Fin.lastCases ?_ fun j ↦ ?_) <;>
      simp [rate, lastTimes, Fin.castSucc_ne_last]
  have hup : upperFrame (straightTime I (ContinuousMap.const _ 1)) (Fin.last n) v x i =
      v i + timeMask (Fin.last n) (timesLift (Fin.last n) v
        (Pi.single (Fin.last n) (-lastTimes v i))) := by
    rw [← hd]
    rfl
  rw [hup, timesLift_last_eq v hv hs, Pi.single_eq_same, neg_div, neg_smul, map_neg,
    ← sub_eq_add_neg]
  set X := (lastTimes v i / (lastTimes v ⬝ᵥ lastTimes v)) • ∑ c, lastTimes v c • v c with hX
  have hlp : levelPart v i = v i - X := rfl
  have hm : ∀ j : Fin n, (timeMask (Fin.last n) X).2 j.castSucc = X.2 j.castSucc := fun j ↦ by
    change (Matrix.diagonal fun j : Fin (n + 1) ↦ if Fin.last n ≤ j then (0 : ℝ) else 1).mulVec
      X.2 j.castSucc = _
    rw [Matrix.mulVec_diagonal, if_neg (Fin.castSucc_lt_last j).not_ge, one_mul]
  have hl : (timeMask (Fin.last n) X).2 (Fin.last n) = 0 := by
    change (Matrix.diagonal fun j : Fin (n + 1) ↦ if Fin.last n ≤ j then (0 : ℝ) else 1).mulVec
      X.2 (Fin.last n) = 0
    rw [Matrix.mulVec_diagonal, if_pos le_rfl, zero_mul]
  refine Prod.ext ?_ (funext (Fin.lastCases ?_ fun j ↦ ?_))
  · change (v i - timeMask (Fin.last n) X).1 = (levelPart v i).1
    rw [hlp]
    rfl
  · rw [suspFrame_last, Prod.snd_sub, Pi.sub_apply, hl, sub_zero]
    rfl
  · change _ = (upVec _ _).2 j.castSucc
    rw [upVec_castSucc, Prod.snd_sub, Pi.sub_apply, hm]
    change _ = (levelPart v i).2 j.castSucc
    rw [hlp]
    rfl

/-- The product of the slice is the last stage of straightening. -/
theorem suspFamily_slice (h : IsRegular σ.family) :
    (suspFamily (slice σ h) : StructuredFamily (framingStructure (n + 1)) m k a) =
      straighten σ h (ContinuousMap.const _ 1) := by
  have hu := isUpperTimeChange_straight σ h (ContinuousMap.const _ 1)
  have hlp : ∀ p : Point (n + 1) a.len,
      timePoint (straightTime σ.family.intervals (ContinuousMap.const _ 1)) p =
        levelPoint (middle σ.family.intervals) (dropPoint p) := fun p ↦ by
    rw [timePoint, straightTime_const_one]
    rfl
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext
    (straightGrid_eq_suspGrid σ.family.intervals).symm (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · change p.1.2 (Fin.last n) ∈ Ioo (0 : ℝ) 1 ∧ _ ∈ σ.family.part β ↔
      timeParam p ∈ (straightGrid σ.family.intervals (ContinuousMap.const _ 1)).box ∧
        timePoint _ p ∈ σ.family.part β
    rw [straightGrid_eq_suspGrid, hlp, mem_box_suspGrid]
    exact ⟨fun hb ↦ ⟨⟨hb.1, ((sliceFamily σ.family h).isBordismFamily β).mem_box _ hb.2⟩, hb.2⟩,
      fun hb ↦ ⟨hb.1.1, hb.2⟩⟩
  · have hq := ((StructuredFamily.total_upperPullback hu).le hp').2
    refine Eq.trans ?_ (StructuredFamily.vec_upperPullback hu hp').symm
    set v := (σ.str : Framing σ.family.total).vec ⟨_, hq⟩
    have hv : lastTimes v ≠ 0 := lastTimes_ne_zero h σ.str ⟨_, hq⟩
    rw [upperFrame_straightTime_one _ v hv
      ((σ.str : Framing σ.family.total).span_eq ⟨_, hq⟩ ▸ h _ hq)]
    change suspFrame (sliceValue ((σ.str : Framing σ.family.total).vec
      (levelBase h (suspBase (sliceFamily σ.family h) ⟨p, hp⟩))) _) = suspFrame (sliceValue v hv)
    have hvv : (σ.str : Framing σ.family.total).vec
        (levelBase h (suspBase (sliceFamily σ.family h) ⟨p, hp⟩)) = v :=
      congrArg _ (Subtype.ext (hlp p).symm)
    simp only [hvv]

end CobordismGeneral.Slices
