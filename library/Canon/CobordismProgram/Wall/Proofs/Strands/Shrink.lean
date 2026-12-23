import Canon.CobordismProgram.Wall.Proofs.Strands.Slice
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid

/-!
# Shrinking a family of curves to the middle of its box

While a grid goes linearly to a second one, the time is pulled back along the affine maps which
shrink the box to its middle.  So a family increasing in time deforms through such families into
curves which are constant in time, those through its slice at the middle.

## Main definitions

* `CobordismProgram.Strands.shrinkTime I J u`: the change of time at a stage.
* `CobordismProgram.Strands.shrinkCurves h J u`: the sheets at a stage.

## Main results

* `CobordismProgram.Strands.family_shrinkCurves_zero`, `family_shrinkCurves_one`: the two ends.
* `CobordismProgram.Strands.shrinkCurves_reindex`: stages commute with changes of parameters.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Strands

variable {l m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

section Time

variable (I J : IntervalGrid k l) (s : TopologicalSimplex l)

/-- The width of the box. -/
def width : ℝ :=
  (I 0).hi (Fin.last _) s - (I 0).lo 0 s

/-- The box is nonempty. -/
theorem width_pos : 0 < width I s :=
  sub_pos.2 (lo_zero_lt_hi_last (I 0) s)

/-- The width moves continuously. -/
theorem continuous_width : Continuous (width I) :=
  ((I 0).continuous_hi _).sub ((I 0).continuous_lo _)

/-- The grid between two grids at a stage. -/
def mixGrid (u : C(TopologicalSimplex l, unitInterval)) : IntervalGrid k l :=
  fun i ↦ (I i).combine (J i) u

variable (u : C(TopologicalSimplex l, unitInterval))

/-- The rate of the change of time at a stage. -/
def shrinkRate : ℝ :=
  (1 - (u s : ℝ)) * width I s / width (mixGrid I J u) s

/-- The change of time at a stage: the affine map onto a middle part of the box. -/
def shrinkTime (q : ℝ × TopologicalSimplex l) : ℝ :=
  centre I q.2 + shrinkRate I J q.2 u * (q.1 - centre (mixGrid I J u) q.2)

/-- The width at a stage. -/
theorem width_mixGrid :
    width (mixGrid I J u) s = (1 - (u s : ℝ)) * width I s + u s * width J s := by
  simp only [width, mixGrid, IntervalFamily.combine]
  ring

/-- The middle at a stage. -/
theorem centre_mixGrid :
    centre (mixGrid I J u) s = (1 - (u s : ℝ)) * centre I s + u s * centre J s := by
  simp only [centre, mixGrid, IntervalFamily.combine]
  ring

/-- The change of time stays in the box. -/
theorem mapsTo_shrinkTime :
    MapsTo (fun q ↦ (shrinkTime I J u q, q.2)) (span (mixGrid I J u)) (span I) := by
  rintro ⟨t, s⟩ ⟨h₁, h₂⟩
  have hW := width_pos (mixGrid I J u) s
  have hI := width_pos I s
  obtain ⟨hu₀, hu₁⟩ := (u s).2
  have hr₀ : 0 ≤ shrinkRate I J s u := div_nonneg (mul_nonneg (by linarith) hI.le) hW.le
  have hr : shrinkRate I J s u * width (mixGrid I J u) s ≤ width I s := by
    rw [shrinkRate, div_mul_cancel₀ _ hW.ne']
    nlinarith
  simp only [width] at hW hI hr
  simp only [span, shrinkTime, centre, mem_ofPred_eq] at h₁ h₂ ⊢
  rcases hr₀.eq_or_lt with h | h
  · rw [← h, zero_mul]
    constructor <;> linarith
  · constructor <;> nlinarith

/-- The change of time is smooth in the time. -/
theorem isSmoothAlongFibres_shrinkTime :
    IsSmoothAlongFibres (shrinkTime I J u) univ := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1 + z.2.2.1 * (z.1 - z.2.2.2)) (by fun_prop)
    (φ := fun s ↦ (centre I s, shrinkRate I J s u, centre (mixGrid I J u) s))
    ((continuous_centre I).prodMk ((((continuous_const.sub hu).mul (continuous_width I)).div
      (continuous_width _) fun s ↦ (width_pos _ s).ne').prodMk (continuous_centre _))) _

/-- The change of time is continuous. -/
theorem continuous_shrinkTime : Continuous (shrinkTime I J u) :=
  continuousOn_univ.1 (isSmoothAlongFibres_shrinkTime I J u).continuousOn

variable {u}

/-- At the first stage the time is kept. -/
theorem shrinkTime_zero {s : TopologicalSimplex l} (hu : (u s : ℝ) = 0) (t : ℝ) :
    shrinkTime I J u (t, s) = t := by
  simp only [shrinkTime, shrinkRate, width_mixGrid, centre_mixGrid, hu, sub_zero, one_mul,
    zero_mul, add_zero, div_self (width_pos I s).ne']
  ring

/-- At the last stage every time goes to the middle. -/
theorem shrinkTime_one {s : TopologicalSimplex l} (hu : (u s : ℝ) = 1) (t : ℝ) :
    shrinkTime I J u (t, s) = centre I s := by
  simp [shrinkTime, shrinkRate, hu]

end Time

section Curves

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a} (h : IsIncreasing σ)
  (J : IntervalGrid k a.len) (u : C(TopologicalSimplex a.len, unitInterval))

/-- **The sheets of a family at a stage of shrinking.** -/
def shrinkCurves : Curves m k a.len where
  Idx := Sheet σ
  finite := (sheetCurves h).finite
  grid := mixGrid σ.family.intervals J u
  map f q := onPlane f.1 (shrinkTime σ.family.intervals J u q, q.2)
  scale f q := (1 - (u q.2 : ℝ)) * sheetScale f (shrinkTime σ.family.intervals J u q, q.2) + u q.2
  label := sheetLabel
  isGraphData :=
    { exists_bound := by
        obtain ⟨N, hz, hs⟩ := (sheetCurves h).isGraphData.exists_bound
        exact ⟨N, fun f q hq ↦ hz f _ (mapsTo_shrinkTime _ J u hq), fun f ↦
          (hs f).comp ((isSmoothAlongFibres_shrinkTime _ J u).mono (subset_univ _))
            (isOpen_span _) (isOpen_span _) (mapsTo_shrinkTime _ J u)⟩
      bounded := fun f j ↦ ((sheetCurves h).isGraphData.bounded f j).subset (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨_, mapsTo_shrinkTime _ J u hq, rfl⟩)
      injective := fun q hq f f' e ↦
        Sheet.eq_of_apply_eq h (mapsTo_shrinkTime _ J u hq) e }
  scale_pos f q hq := by
    have hs := (sheetCurves h).scale_pos f _ (mapsTo_shrinkTime _ J u hq)
    obtain ⟨hu₀, hu₁⟩ := (u q.2).2
    change 0 < sheetScale f (shrinkTime σ.family.intervals J u q, q.2) at hs
    rcases hu₁.eq_or_lt with e | e
    · simp [e]
    · nlinarith [mul_pos (sub_pos.2 e) hs]
  continuousOn_scale f := by
    have hu : Continuous fun q : ℝ × TopologicalSimplex a.len ↦ (u q.2 : ℝ) :=
      (continuous_subtype_val.comp u.continuous).comp continuous_snd
    exact ((continuous_const.sub hu).continuousOn.mul ((continuousOn_sheetScale f).comp
      ((continuous_shrinkTime _ J u).prodMk continuous_snd).continuousOn
        (mapsTo_shrinkTime _ J u))).add hu.continuousOn

/-- At the first stage nothing changes. -/
theorem family_shrinkCurves_zero (hu : ∀ s, (u s : ℝ) = 0) :
    (shrinkCurves h J u).family = σ := by
  refine Eq.trans ?_ (family_sheetCurves h)
  refine Curves.family_congr ?_ id Function.surjective_id (fun _ ↦ rfl)
    (fun f q _ ↦ ?_) fun f q _ ↦ ?_
  · funext i
    ext t s <;> simp [shrinkCurves, sheetCurves, mixGrid, IntervalFamily.combine, hu]
  · change onPlane f.1 q = onPlane f.1 (shrinkTime _ J u q, q.2)
    rw [shrinkTime_zero _ _ (hu _)]
  · change sheetScale f q = (1 - (u q.2 : ℝ)) * sheetScale f (shrinkTime _ J u q, q.2) + u q.2
    rw [shrinkTime_zero _ _ (hu _), hu]
    simp

/-- The parts at the last stage: the slice at the middle, at every time of the new box. -/
theorem mem_part_shrinkCurves_one (hu : ∀ s, (u s : ℝ) = 1) {β : Fin m} {p : Point 1 a.len} :
    p ∈ (shrinkCurves h J u).bordism.part β ↔ (p.1.2 0, p.2) ∈ span J ∧
      sheetPoint (fun _ ↦ p.1.1) (centre σ.family.intervals p.2, p.2) ∈ σ.family.part β := by
  have hgrid : mixGrid σ.family.intervals J u = J := by
    funext i
    ext t s <;> simp [mixGrid, IntervalFamily.combine, hu]
  constructor
  · intro hp
    obtain ⟨hq, f, hf, e⟩ := (shrinkCurves h J u).mem_part_iff.1 hp
    have e' : onPlane f.1 (centre σ.family.intervals p.2, p.2) = p.1.1 := by
      rw [← shrinkTime_one σ.family.intervals J (hu p.2) (p.1.2 0)]
      exact e
    refine ⟨hgrid ▸ hq, ?_⟩
    have hmem := sheetPoint_mem_part f (centre_mem_span σ.family.intervals p.2)
    rw [show sheetLabel f = β from hf, sheetPoint] at hmem
    rw [sheetPoint, ← e']
    exact hmem
  · rintro ⟨hq, hp⟩
    obtain ⟨f, e⟩ := exists_sheet h (σ.family.mem_total_of_mem_part hp)
    have hq' : (p.1.2 0, p.2) ∈ span (mixGrid σ.family.intervals J u) := by rwa [hgrid]
    refine (shrinkCurves h J u).mem_part_iff.2 ⟨hq', f,
      sheetLabel_eq f (q := (centre σ.family.intervals p.2, p.2)) (centre_mem_span _ _)
        (Set.mem_of_eq_of_mem (eq_sheetPoint (G := onPlane f.1) e).symm hp), ?_⟩
    change onPlane f.1 (shrinkTime _ J u (p.1.2 0, p.2), p.2) = p.1.1
    rw [shrinkTime_one _ _ (hu p.2)]
    exact e

/-- At the last stage the frame is the unit time. -/
theorem frame_shrinkCurves_one (hu : ∀ s, (u s : ℝ) = 1)
    (p : (shrinkCurves h J u).bordism.total) :
    (shrinkCurves h J u).frame p = (0, fun _ ↦ 1) := by
  refine ((shrinkCurves h J u).frame_eq ((shrinkCurves h J u).map_index p)).trans ?_
  set f := (shrinkCurves h J u).index p
  refine Prod.ext (funext fun j ↦ ?_) (funext fun _ ↦ ?_)
  · simp [liftVelocity, velocity, shrinkCurves, shrinkTime_one _ _ (hu _)]
  · simp [liftVelocity, shrinkCurves, hu]

/-- **At the last stage over unit intervals: the constant curves through the middle slice.** -/
theorem family_shrinkCurves_one (k₀ : Fin 0 → ℕ) (hu : ∀ s, (u s : ℝ) = 1) :
    (shrinkCurves h (unitGrid k a.len) u).family =
      (constCurves k (middleSlice h k₀)).family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext ?_
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · funext i
    ext t s <;>
      simp [shrinkCurves, Curves.family, Curves.bordism, constCurves, mixGrid,
        IntervalFamily.combine, hu]
  · refine (mem_part_shrinkCurves_one h _ u hu).trans
      (Iff.trans ?_ (mem_part_constCurves_iff k (middleSlice h k₀)).symm)
    exact and_congr mem_span_unitGrid
      (mem_part_middleSlice_iff h (p := CobordismGeneral.DimensionZero.pos p.1.1 p.2)).symm
  · exact (frame_shrinkCurves_one h _ u hu ⟨p, hp⟩).trans
      (frame_constCurves k _ ⟨p, hp'⟩).symm

end Curves

/-- **The stages commute with changes of parameters.** -/
theorem shrinkCurves_reindex {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b}
    (h : IsIncreasing σ) (J : IntervalGrid k b.len)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (shrinkCurves h J u).family.reindex some (fun _ ↦ OrderHom.id) f =
      (shrinkCurves (h.reindex some (fun _ ↦ OrderHom.id) f)
        (J.reindex (fun _ ↦ OrderHom.id) f) (u.comp (TopologicalSimplex.map f))).family := by
  rw [Curves.reindex_family]
  refine Curves.family_congr rfl (pullSheet σ some (fun _ ↦ OrderHom.id) f)
    (surjective_pullSheet some _ f h) (fun x ↦ sheetLabel_pullSheet σ some _ f x)
    (fun x q hq ↦ ?_) fun x q hq ↦ ?_
  · exact onPlane_pullSheet σ some _ f x (mapsTo_shrinkTime _ _ _ hq)
  · have hq₁ := mapsTo_shrinkTime (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) f)
      (J.reindex (fun _ ↦ OrderHom.id) f) (u.comp (TopologicalSimplex.map f)) hq
    have hq₂ := Curves.mapsTo_span_reindex (fun _ ↦ OrderHom.id) f (I := σ.family.intervals) hq₁
    refine congrArg (fun c : ℝ ↦ (1 - (u (TopologicalSimplex.map f q.2) : ℝ)) * c +
      u (TopologicalSimplex.map f q.2)) ?_
    refine (sheetScale_of_mem (pullSheet σ some _ f x) hq₁).trans
      (Eq.trans ?_ (sheetScale_of_mem x.1.1 hq₂).symm)
    refine congrArg (fun p ↦ (frameVec σ p).2 0)
      (a₁ := CobordismLow.Opens.basePoint σ some _ f _)
      (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
    exact onPlane_pullSheet σ some _ f x hq₁

end CobordismProgram.Strands
