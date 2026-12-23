import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.GridZoom
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.FoldIntrinsic
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleModel

/-!
# Zooming the intervals of a family of saddles onto the centres

The intervals of a family of saddles are zoomed about the times of the centres: those of the last
time until the lower end of the box is above the critical values of the fold over the intervals of
the first time, then those of the first time into the interval where the profile is above the lower
end of the old box.  All the way the members submerse over the intervals, and the intervals depend
on the family alone, so this deforms families of saddles naturally in the simplices.

## Main definitions

* `CobordismLow.Sites.FoldChart.zoomGrid`: the moving intervals.
* `CobordismLow.Sites.saddleZoom`: the deformation.

## Main results

* `CobordismLow.Sites.FoldChart.surjects_zoomGrid`, `zoomGrid_reindex`: regular and intrinsic.
* `CobordismLow.Sites.saddleZoom_mem`, `saddleZoom_zero`: it stays among the saddles of the part
  and slots, and starts at the given map.
* `CobordismLow.Sites.FoldChart.isSaddleGrid_zoomGrid`: the end grid is one of a moving saddle.
* `CobordismLow.Sites.FoldChart.lt_profile_of_mem_zoomGrid`: at the end the profile is above the
  old box over the whole span of the first time.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites.FoldChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : FoldChart σ)
  {s : Canon.TopologicalSimplex a.len}

/-- The profile is below the critical value away from the centre. -/
theorem profile_lt_value₀ {x : ℝ} (hx : x ≠ C.centre s) : C.profile (x, s) < C.value₀ s := by
  rcases hx.lt_or_gt with h | h
  · exact C.strictMonoOn_profile s h.le (mem_Iic.2 le_rfl) h
  · exact C.strictAntiOn_profile s (mem_Ici.2 le_rfl) h.le h

/-! ### The factors -/

/-- The part of the profile above the lower cut is an interval around the centre, with continuous
ends. -/
theorem exists_aboveEnds :
    ∃ e₀ e₁ : Canon.TopologicalSimplex a.len → ℝ, Continuous e₀ ∧ Continuous e₁ ∧
      ∀ s, C.centre s ∈ Ioo (e₀ s) (e₁ s) ∧
        {x | (σ.family.intervals 1).lo 0 s < C.profile (x, s)} = Ioo (e₀ s) (e₁ s) := by
  obtain ⟨e₀, e₁, h₀, h₁, h⟩ := C.exists_eq_Ioo ((σ.family.intervals 1).continuous_lo 0)
    fun s ↦ (C.centre_mem_box s).2.1
  exact ⟨e₀, e₁, h₀, h₁, fun s ↦ ⟨(h s).1, (h s).2.2.2⟩⟩

/-- Where the profile starts to be above the lower end of the box. -/
def lowerEnd : Canon.TopologicalSimplex a.len → ℝ := C.exists_aboveEnds.choose

/-- Where the profile ceases to be above the lower end of the box. -/
def upperEnd : Canon.TopologicalSimplex a.len → ℝ := C.exists_aboveEnds.choose_spec.choose

/-- The ends where the profile is above the lower end of the box. -/
theorem aboveEnds_spec : Continuous C.lowerEnd ∧ Continuous C.upperEnd ∧
    ∀ s, C.centre s ∈ Ioo (C.lowerEnd s) (C.upperEnd s) ∧
      {x | (σ.family.intervals 1).lo 0 s < C.profile (x, s)} =
        Ioo (C.lowerEnd s) (C.upperEnd s) :=
  C.exists_aboveEnds.choose_spec.choose_spec

/-- The factor of the first time: zoomed by it about the centre, the span is where the profile is
above the lower end of the box. -/
def timeFactor : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ min (1 / 2) (min
      ((C.centre s - C.lowerEnd s) / (2 * (C.centre s - (σ.family.intervals 0).lo 0 s)))
      ((C.upperEnd s - C.centre s) /
        (2 * ((σ.family.intervals 0).hi (Fin.last _) s - C.centre s)))), by
    have := C.continuous_centre
    have := C.aboveEnds_spec.1
    have := C.aboveEnds_spec.2.1
    have := (σ.family.intervals 0).continuous_lo 0
    have := (σ.family.intervals 0).continuous_hi (Fin.last _)
    refine continuous_const.min (.min (.div (by fun_prop) (by fun_prop) fun s ↦ ?_)
      (.div (by fun_prop) (by fun_prop) fun s ↦ ?_)) <;>
    · have := (C.centre_mem_box s).1.1
      have := (C.centre_mem_box s).1.2
      exact mul_ne_zero two_ne_zero (by linarith)⟩

/-- The factor of the first time is positive and at most a half. -/
theorem timeFactor_mem (s : Canon.TopologicalSimplex a.len) :
    C.timeFactor s ∈ Ioc (0 : ℝ) (1 / 2) := by
  obtain ⟨h₀, h₁⟩ := (C.aboveEnds_spec.2.2 s).1
  obtain ⟨h₂, h₃⟩ := (C.centre_mem_box s).1
  exact ⟨lt_min one_half_pos (lt_min (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith))), min_le_left _ _⟩

/-- Zoomed by at most the factor of the first time, the span is where the profile is above the
lower end of the box. -/
theorem lt_profile_zoom {Λ x : ℝ} (hΛ : 0 < Λ) (hle : Λ ≤ C.timeFactor s)
    (hx : x ∈ Icc ((σ.family.intervals 0).lo 0 s) ((σ.family.intervals 0).hi (Fin.last _) s)) :
    (σ.family.intervals 1).lo 0 s < C.profile (C.centre s + Λ * (x - C.centre s), s) := by
  obtain ⟨⟨h₀, h₁⟩, he⟩ := C.aboveEnds_spec.2.2 s
  obtain ⟨h₂, h₃⟩ := (C.centre_mem_box s).1
  have hA := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hB := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by linarith)] at hA hB
  refine (Set.ext_iff.1 he _).2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 hΛ.le]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 hΛ.le]

/-- A time of the first direction zoomed by the factor about the centre. -/
def zoomedTime (s : Canon.TopologicalSimplex a.len) (x : ℝ) : ℝ :=
  C.centre s + C.timeFactor s * (x - C.centre s)

/-- A bound of the profile on the zoomed intervals of the first time and of the lower end of the
box. -/
def level : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ max ((σ.family.intervals 1).lo 0 s)
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      max (C.profile (C.zoomedTime s ((σ.family.intervals 0).lo j s), s))
        (C.profile (C.zoomedTime s ((σ.family.intervals 0).hi j s), s))), by
    refine ((σ.family.intervals 1).continuous_lo 0).max
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ .max ?_ ?_) <;>
    · have := C.continuous_centre
      have := (σ.family.intervals 0).continuous_lo j
      have := (σ.family.intervals 0).continuous_hi j
      have := C.timeFactor.continuous
      exact C.continuous_profile.comp
        ((by unfold zoomedTime; fun_prop : Continuous _).prodMk continuous_id)⟩

/-- The bound is below the critical value. -/
theorem level_lt (s : Canon.TopologicalSimplex a.len) : C.level s < C.value₀ s := by
  refine max_lt (C.centre_mem_box s).2.1 ((Finset.sup'_lt_iff _).2 fun j _ ↦
    max_lt (C.profile_lt_value₀ ?_) (C.profile_lt_value₀ ?_)) <;>
  · intro h
    rw [zoomedTime, add_eq_left, mul_eq_zero, sub_eq_zero,
      or_iff_right (C.timeFactor_mem s).1.ne'] at h
    have h' := (σ.family.intervals 0).lo_lt_hi j s
    exact C.isBetween_centre s j ⟨by linarith, by linarith⟩

/-- Zoomed by at least the factor, the intervals of the first time are where the profile is at
most the bound. -/
theorem profile_zoom_le_level {Λ x : ℝ} (hle : C.timeFactor s ≤ Λ) {j : Fin (k 0 + 1)}
    (hx : x ∈ Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s)) :
    C.profile (C.centre s + Λ * (x - C.centre s), s) ≤ C.level s := by
  refine le_trans ?_ ((Finset.le_sup' _ (Finset.mem_univ j)).trans (le_max_right _ _))
  have hl := (C.timeFactor_mem s).1
  have hb := C.isBetween_centre s j
  by_cases hc : x < C.centre s
  · have hhi : (σ.family.intervals 0).hi j s < C.centre s :=
      not_le.1 fun h ↦ hb ⟨hx.1.trans hc.le, h⟩
    have h₀ : C.zoomedTime s ((σ.family.intervals 0).hi j s) ≤ C.centre s := by
      unfold zoomedTime
      nlinarith
    have h₁ : C.centre s + Λ * (x - C.centre s) ≤
        C.zoomedTime s ((σ.family.intervals 0).hi j s) := by
      unfold zoomedTime
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hl.le]
    exact ((C.strictMonoOn_profile s).monotoneOn (h₁.trans h₀) h₀ h₁).trans (le_max_right _ _)
  · have hlo : C.centre s < (σ.family.intervals 0).lo j s :=
      not_le.1 fun h ↦ hb ⟨h, (not_lt.1 hc).trans hx.2⟩
    have h₀ : C.centre s ≤ C.zoomedTime s ((σ.family.intervals 0).lo j s) := by
      unfold zoomedTime
      nlinarith
    have h₁ : C.zoomedTime s ((σ.family.intervals 0).lo j s) ≤
        C.centre s + Λ * (x - C.centre s) := by
      unfold zoomedTime
      nlinarith [mul_le_mul_of_nonneg_left hx.1 hl.le]
    exact ((C.strictAntiOn_profile s).antitoneOn h₀ (h₀.trans h₁) h₁).trans (le_max_left _ _)

/-- The factor of the last time: zoomed by it about the critical value, the lower end of the box
is half way from the bound to the critical value. -/
def valueFactor : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ⟨fun s ↦ (C.value₀ s - C.level s) / (2 * (C.value₀ s - (σ.family.intervals 1).lo 0 s)), by
    have := C.continuous_value₀
    have := (σ.family.intervals 1).continuous_lo 0
    refine .div (C.continuous_value₀.sub C.level.continuous) (by fun_prop) fun s ↦ ?_
    have := (C.centre_mem_box s).2.1
    exact mul_ne_zero two_ne_zero (by linarith)⟩

/-- The factor of the last time is positive and at most one. -/
theorem valueFactor_mem (s : Canon.TopologicalSimplex a.len) :
    C.valueFactor s ∈ Ioc (0 : ℝ) 1 := by
  have h₀ := (C.centre_mem_box s).2.1
  have h₁ : (σ.family.intervals 1).lo 0 s ≤ C.level s := le_max_left _ _
  refine ⟨div_pos (sub_pos.2 (C.level_lt s)) (by linarith), ?_⟩
  rw [valueFactor, ContinuousMap.coe_mk, div_le_one (by linarith)]
  linarith

/-! ### The moving intervals -/

/-- The times of the centre. -/
def centreTimes : Fin 2 → C(Canon.TopologicalSimplex a.len, ℝ) :=
  ![⟨C.centre, C.continuous_centre⟩, ⟨C.value₀, C.continuous_value₀⟩]

/-- The factors over the parameters times the interval: first the last time, then the first. -/
def zoomFactor : Fin 2 → C(Canon.TopologicalSimplex a.len × unitInterval, ℝ) :=
  ![⟨fun q ↦ 1 - max 0 (2 * (q.2 : ℝ) - 1) * (1 - C.timeFactor q.1), by fun_prop⟩,
    ⟨fun q ↦ 1 - min 1 (2 * (q.2 : ℝ)) * (1 - C.valueFactor q.1), by fun_prop⟩]

/-- The factors are positive and at most one. -/
theorem zoomFactor_mem (r : Fin 2) (q : Canon.TopologicalSimplex a.len × unitInterval) :
    C.zoomFactor r q ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨s, t, h₀, h₁⟩ := q
  obtain ⟨ha, ha'⟩ := C.timeFactor_mem s
  obtain ⟨hb, hb'⟩ := C.valueFactor_mem s
  fin_cases r <;> simp only [zoomFactor, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousMap.coe_mk]
  · have hm : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
    exact ⟨by nlinarith [le_max_left 0 (2 * t - 1)], by nlinarith [le_max_left 0 (2 * t - 1)]⟩
  · have hm : min 1 (2 * t) ≤ 1 := min_le_left _ _
    have hm' : 0 ≤ min 1 (2 * t) := le_min zero_le_one (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩

/-- The intervals zoomed about the times of the centre. -/
def zoomGrid : MovingGrid (Canon.TopologicalSimplex a.len × unitInterval) k :=
  (gridOf σ.family.intervals).zoom ContinuousMap.fst
    (fun r ↦ (C.centreTimes r).comp ContinuousMap.fst) C.zoomFactor
    fun r q ↦ (C.zoomFactor_mem r q).1

/-- The zoomed intervals stay in the spans. -/
theorem zoomGrid_span_bounds (q : Canon.TopologicalSimplex a.len × unitInterval) (r : Fin 2) :
    (σ.family.intervals r).lo 0 q.1 ≤ C.zoomGrid.lo r 0 q ∧
      C.zoomGrid.hi r (Fin.last _) q ≤ (σ.family.intervals r).hi (Fin.last _) q.1 := by
  refine MovingGrid.zoom_span_bounds (D := gridOf σ.family.intervals) (π := ContinuousMap.fst)
    (c := fun r ↦ (C.centreTimes r).comp ContinuousMap.fst) (Λ := C.zoomFactor)
    (hΛ := fun r q ↦ (C.zoomFactor_mem r q).1) ?_ (C.zoomFactor_mem r q).2
  obtain ⟨h₀, h₁⟩ := C.centre_mem_box q.1
  fin_cases r
  · exact Ioo_subset_Icc_self h₀
  · exact Ioo_subset_Icc_self h₁

/-- The members submerse over the zoomed intervals. -/
theorem surjects_zoomGrid (q : Canon.TopologicalSimplex a.len × unitInterval)
    {z : Bordism.Ambient 2}
    (hz : (z, q.1) ∈ σ.family.total) (hspan : z.2 ∈ C.zoomGrid.span q) (r : Fin 2)
    (j : Fin (k r + 1)) (hj : z.2 r ∈ Icc (C.zoomGrid.lo r j q) (C.zoomGrid.hi r j q)) :
    SurjectsOntoTimesFrom (verticalTangent σ.family.total (z, q.1)) r := by
  obtain ⟨s, t⟩ := q
  by_contra hn
  obtain ⟨u, hu, he⟩ := C.exists_point_eq hz
  change (u, s) ∈ C.dom at hu
  change C.point (u, s) = (z, s) at he
  change z.2 ∈ C.zoomGrid.span (s, t) at hspan
  change ¬SurjectsOntoTimesFrom (verticalTangent σ.family.total (z, s)) r at hn
  have ht : z.2 = (C.map (u, s)).2 := by rw [← C.point_time, he]
  obtain ⟨e₀, e₁⟩ := C.times (u, s) hu
  change (C.map (u, s)).2 0 = u 0 at e₀
  change (C.map (u, s)).2 1 = C.profile (u 0, s) + u 1 ^ 2 at e₁
  rw [← he] at hn
  have hj' := MovingGrid.mem_Icc_zoom_iff.1 hj
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] at hn hj'
  · change C.centre s + (z.2 0 - C.centre s) / C.zoomFactor 0 (s, t) ∈
      Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s) at hj'
    have hfold : u 1 = 0 := (fold_not_surjects_iff one_ne_zero C.isPatch C.smooth
      (fun q hq ↦ ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩) hu).1 hn
    have hx : z.2 0 = u 0 := by rw [ht]; exact e₀
    have hy : z.2 1 = C.profile (u 0, s) := by rw [ht]; simpa [hfold] using e₁
    rcases le_or_gt (2 * (t : ℝ)) 1 with hle | hgt
    · have hΛ : C.zoomFactor 0 (s, t) = 1 := by simp [zoomFactor, sub_nonpos.2 hle]
      have hb := isBetween_of_not_surjects (i := 0) (C.point_mem hu) le_rfl hn
      rw [he] at hb
      change IsBetween (σ.family.intervals 0) (z.2 0) s at hb
      exact hb j (by simpa [hΛ] using hj')
    set Λ := C.zoomFactor 0 (s, t) with hΛ
    have hpos : 0 < Λ := (C.zoomFactor_mem 0 (s, t)).1
    have hge : C.timeFactor s ≤ Λ := by
      have hm : max 0 (2 * (t : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [t.2.2])
      have := (C.timeFactor_mem s).2
      simp only [hΛ, zoomFactor, Matrix.cons_val_zero, ContinuousMap.coe_mk]
      nlinarith
    have hle := C.profile_zoom_le_level hge hj'
    rw [show C.centre s + Λ * (C.centre s + (z.2 0 - C.centre s) / Λ - C.centre s) = z.2 0 by
      field_simp; ring] at hle
    have hlow := (hspan 1).1
    have hv : C.zoomFactor 1 (s, t) = C.valueFactor s := by
      simp [zoomFactor, min_eq_left hgt.le]
    have hend : C.value₀ s + C.valueFactor s *
        ((σ.family.intervals 1).lo 0 s - C.value₀ s) = (C.value₀ s + C.level s) / 2 := by
      have := (C.centre_mem_box s).2.1
      simp only [valueFactor, ContinuousMap.coe_mk]
      field_simp
      ring
    change C.value₀ s + C.zoomFactor 1 (s, t) *
      ((σ.family.intervals 1).lo 0 s - C.value₀ s) < z.2 1 at hlow
    rw [hv, hend, hy, ← hx] at hlow
    linarith [C.level_lt s]
  · change C.value₀ s + (z.2 1 - C.value₀ s) / C.zoomFactor 1 (s, t) ∈
      Icc ((σ.family.intervals 1).lo j s) ((σ.family.intervals 1).hi j s) at hj'
    obtain ⟨h₀, h₁⟩ := (C.critical_iff hu).1 hn
    change u 0 = C.centre s at h₀
    change u 1 = 0 at h₁
    have hv : z.2 1 = C.value₀ s := by rw [ht, e₁, h₀, h₁, value₀]; ring
    refine C.isBetween_value₀ s j ?_
    simpa [hv] using hj'

/-- The end grid. -/
def endGrid : MovingGrid (Canon.TopologicalSimplex a.len) k :=
  C.zoomGrid.comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

/-- At the end the profile over the intervals of the first time is under the box. -/
theorem profile_le_endGrid (s : Canon.TopologicalSimplex a.len) (j : Fin (k 0 + 1)) {X : ℝ}
    (hX : X ∈ Icc (C.endGrid.lo 0 j s) (C.endGrid.hi 0 j s)) :
    C.profile (X, s) ≤ C.endGrid.lo 1 0 s := by
  have h₀ : C.zoomFactor 0 (s, 1) = C.timeFactor s := by simp [zoomFactor]; norm_num
  have h₁ : C.zoomFactor 1 (s, 1) = C.valueFactor s := by simp [zoomFactor]
  have hp := (C.timeFactor_mem s).1
  have hj : C.centre s + (X - C.centre s) / C.zoomFactor 0 (s, 1) ∈
      Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s) :=
    (MovingGrid.mem_Icc_zoom_iff (D := gridOf σ.family.intervals) (π := ContinuousMap.fst)
      (c := fun r ↦ (C.centreTimes r).comp ContinuousMap.fst) (Λ := C.zoomFactor)
      (hΛ := fun r q ↦ (C.zoomFactor_mem r q).1) (r := 0) (q := (s, 1))).1 hX
  rw [h₀] at hj
  have hle := C.profile_zoom_le_level le_rfl hj
  rw [show C.centre s + C.timeFactor s *
    (C.centre s + (X - C.centre s) / C.timeFactor s - C.centre s) = X by field_simp; ring] at hle
  show C.profile (X, s) ≤ C.value₀ s + C.zoomFactor 1 (s, 1) *
    ((σ.family.intervals 1).lo 0 s - C.value₀ s)
  have hb := (C.centre_mem_box s).2.1
  rw [h₁, show C.value₀ s + C.valueFactor s * ((σ.family.intervals 1).lo 0 s - C.value₀ s) =
    (C.value₀ s + C.level s) / 2 by
      simp only [valueFactor, ContinuousMap.coe_mk]
      field_simp
      ring]
  linarith [C.level_lt s]

/-- The end grid is one around the saddle, with the slots of the centres. -/
theorem isSaddleGrid_zoomGrid {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (hslot : ∀ s i, slot (σ.family.intervals i) ((C.centrePoint s).1.2 i) s = θ i) :
    IsSaddleGrid C.endGrid C.profile C.centre θ := by
  have ht : ∀ s i, (C.centrePoint s).1.2 i = C.centreTimes i s ∧
      IsBetween (σ.family.intervals i) (C.centreTimes i s) s ∧
      C.centreTimes i s ∈ Ioo ((σ.family.intervals i).lo 0 s)
        ((σ.family.intervals i).hi (Fin.last _) s) := fun s i ↦ by
    fin_cases i
    · exact ⟨(C.time_centrePoint s).1, C.isBetween_centre s, (C.centre_mem_box s).1⟩
    · exact ⟨(C.time_centrePoint s).2, C.isBetween_value₀ s, (C.centre_mem_box s).2⟩
  refine ⟨C.smooth, C.concave, C.deriv_centre, fun s i j ↦ ?_, fun i ↦ ?_, C.profile_le_endGrid⟩
  · obtain ⟨e, hb, -⟩ := ht s i
    beta_reduce
    rw [show (![C.centre s, C.profile (C.centre s, s)] : Fin 2 → ℝ) i = C.centreTimes i s by
      fin_cases i <;> rfl]
    rw [← hslot s i, e]
    have hΛ := (C.zoomFactor_mem i (s, 1)).1
    show if _ then C.centreTimes i s < C.centreTimes i s + C.zoomFactor i (s, 1) *
      ((σ.family.intervals i).lo j s - C.centreTimes i s) else
      C.centreTimes i s + C.zoomFactor i (s, 1) *
        ((σ.family.intervals i).hi j s - C.centreTimes i s) < C.centreTimes i s
    split_ifs with h
    · exact lt_add_of_pos_right _ (mul_pos hΛ (sub_pos.2 ((slot_eq_one_iff j).1 h)))
    · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hΛ
        (sub_neg.2 ((hb.slot_eq_zero_iff j).1 (by omega))))
  · obtain ⟨s⟩ : Nonempty (Canon.TopologicalSimplex a.len) := inferInstance
    obtain ⟨e, hb, hm⟩ := ht s i
    rw [← hslot s i, e]
    exact hb.mem_Ioo_iff.1 hm

/-- At the end the profile is above the lower end of the old box over the whole span. -/
theorem lt_profile_of_mem_zoomGrid {x : ℝ}
    (hx : x ∈ Icc (C.zoomGrid.lo 0 0 (s, 1)) (C.zoomGrid.hi 0 (Fin.last _) (s, 1))) :
    (σ.family.intervals 1).lo 0 s < C.profile (x, s) := by
  have hΛ : C.zoomFactor 0 (s, 1) = C.timeFactor s := by simp [zoomFactor]; norm_num
  obtain ⟨h₀, h₁⟩ := hx
  change C.centre s + C.zoomFactor 0 (s, 1) *
    ((σ.family.intervals 0).lo 0 s - C.centre s) ≤ x at h₀
  change x ≤ C.centre s + C.zoomFactor 0 (s, 1) *
    ((σ.family.intervals 0).hi (Fin.last _) s - C.centre s) at h₁
  rw [hΛ] at h₀ h₁
  have hp := (C.timeFactor_mem s).1
  have := C.lt_profile_zoom hp le_rfl (x := C.centre s + (x - C.centre s) / C.timeFactor s)
    ⟨by rw [← sub_le_iff_le_add', le_div_iff₀ hp]; linarith,
      by rw [← le_sub_iff_add_le', div_le_iff₀ hp]; linarith⟩
  rwa [show C.centre s + C.timeFactor s *
    (C.centre s + (x - C.centre s) / C.timeFactor s - C.centre s) = x by field_simp; ring] at this

/-- The ends where the profile is above the lower end of the box agree when the sets where it is
above agree. -/
theorem aboveEnds_eq {m' : ℕ} {k' : Fin 2 → ℕ} {b : SimplexCategory}
    {τ : StructuredFamily (fieldStructure labelType) m' k' b} (C' : FoldChart τ)
    {s' : Canon.TopologicalSimplex b.len}
    (h : {x | (τ.family.intervals 1).lo 0 s' < C'.profile (x, s')} =
      {x | (σ.family.intervals 1).lo 0 s < C.profile (x, s)}) :
    C'.lowerEnd s' = C.lowerEnd s ∧ C'.upperEnd s' = C.upperEnd s := by
  obtain ⟨hc, he⟩ := C.aboveEnds_spec.2.2 s
  obtain ⟨hc', he'⟩ := C'.aboveEnds_spec.2.2 s'
  have h' := he'.symm.trans (h.trans he)
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (hc'.1.trans hc'.2)).1 h'.subset
  obtain ⟨h₃, h₄⟩ := (Set.Ioo_subset_Ioo_iff (hc.1.trans hc.2)).1 h'.superset
  exact ⟨h₁.antisymm' h₃, h₂.antisymm h₄⟩

/-- The chart of a family gives one of its reindexing along a map of parameters. -/
def reindex {b : SimplexCategory} (f : b ⟶ a) :
    FoldChart (σ.reindex some (fun _ ↦ OrderHom.id) f) :=
  C.restrict (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f) fun t ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.point_mem (C.centre_mem (Canon.TopologicalSimplex.map f t)))
    refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
    rw [centrePoint]
    convert hβ using 2
    exact (C.point_snd (![C.centre (Canon.TopologicalSimplex.map f t), 0],
      Canon.TopologicalSimplex.map f t)).symm

/-- Charts of a family and of its reindexing along a map of parameters have the same centres and
factors. -/
theorem zoomData_reindex {b : SimplexCategory} (f : b ⟶ a)
    (C' : FoldChart (σ.reindex some (fun _ ↦ OrderHom.id) f))
    (s' : Canon.TopologicalSimplex b.len) :
    C'.centre s' = C.centre (Canon.TopologicalSimplex.map f s') ∧
      C'.value₀ s' = C.value₀ (Canon.TopologicalSimplex.map f s') ∧
      C'.timeFactor s' = C.timeFactor (Canon.TopologicalSimplex.map f s') ∧
      C'.valueFactor s' = C.valueFactor (Canon.TopologicalSimplex.map f s') := by
  set c := Canon.TopologicalSimplex.map f
  set D := C.reindex f
  have hc : C'.centre s' = C.centre (c s') := (centre_eq D C' s' :)
  have hset : {x | ((σ.reindex some (fun _ ↦ OrderHom.id) f).family.intervals 1).lo 0 s' <
      C'.profile (x, s')} =
      {x | (σ.family.intervals 1).lo 0 (c s') < C.profile (x, c s')} :=
    Set.ext fun x ↦ ⟨fun h ↦ (C'.profile_eq D h).1, fun h ↦ (D.profile_eq C' (s := s') h).1⟩
  obtain ⟨h₀, h₁⟩ := C.aboveEnds_eq C' hset
  have hv : C'.value₀ s' = C.value₀ (c s') := (value₀_eq D C' s' :)
  have ht : C'.timeFactor s' = C.timeFactor (c s') := by
    simp only [timeFactor, ContinuousMap.coe_mk, h₀, h₁, hc]
    rfl
  have hμ : ∀ j, ∀ x ∈ Icc ((σ.family.intervals 0).lo j (c s'))
      ((σ.family.intervals 0).hi j (c s')),
      C'.profile (C.zoomedTime (c s') x, s') = C.profile (C.zoomedTime (c s') x, c s') :=
    fun j x hx ↦ by
      have h := C.lt_profile_zoom (C.timeFactor_mem (c s')).1 le_rfl (x := x)
        ⟨((σ.family.intervals 0).monotone_lo _ (Fin.zero_le j)).trans hx.1,
          hx.2.trans ((σ.family.intervals 0).monotone_hi _ (Fin.le_last j))⟩
      have := (D.profile_eq C' (x := C.zoomedTime (c s') x) (s := s') h).2.2 0
      rwa [iteratedDeriv_zero, iteratedDeriv_zero] at this
  refine ⟨hc, hv, ht, ?_⟩
  have hlevel : C'.level s' = C.level (c s') := by
    simp only [level, ContinuousMap.coe_mk]
    refine congrArg₂ max rfl (Finset.sup'_congr _ rfl fun j _ ↦ ?_)
    have hz : C'.zoomedTime s' = C.zoomedTime (c s') := by
      funext x
      simp only [zoomedTime, ht, hc]
    rw [hz]
    exact congrArg₂ max (hμ j _ (left_mem_Icc.2 ((σ.family.intervals 0).lo_lt_hi j _).le))
      (hμ j _ (right_mem_Icc.2 ((σ.family.intervals 0).lo_lt_hi j _).le))
  simp only [valueFactor, ContinuousMap.coe_mk, hlevel, hv]
  rfl

/-- The zoomed intervals are natural in the parameters. -/
theorem zoomGrid_reindex {b : SimplexCategory} (f : b ⟶ a)
    (C' : FoldChart (σ.reindex some (fun _ ↦ OrderHom.id) f)) :
    C'.zoomGrid = C.zoomGrid.comap
      ((Canon.TopologicalSimplex.map f).prodMap (ContinuousMap.id unitInterval)) := by
  have key : ∀ r (q : Canon.TopologicalSimplex b.len × unitInterval),
      C'.centreTimes r q.1 = C.centreTimes r (Canon.TopologicalSimplex.map f q.1) ∧
        C'.zoomFactor r q = C.zoomFactor r (Canon.TopologicalSimplex.map f q.1, q.2) := by
    intro r q
    obtain ⟨h₀, h₁, h₂, h₃⟩ := C.zoomData_reindex f C' q.1
    fin_cases r
    · exact ⟨h₀, by simp [zoomFactor, h₂]⟩
    · exact ⟨h₁, by simp [zoomFactor, h₃]⟩
  simp only [zoomGrid, MovingGrid.zoom, MovingGrid.comap]
  congr 1 <;> funext r j <;> ext q <;>
    simp [(key r q).1, (key r q).2, gridOf] <;> rfl

/-- The zoomed intervals of a family equal to a reindexed one. -/
theorem zoomGrid_of_eq {b : SimplexCategory} (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (h : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C : FoldChart σ) (C' : FoldChart τ) :
    C'.zoomGrid = C.zoomGrid.comap
      ((Canon.TopologicalSimplex.map f).prodMap (ContinuousMap.id unitInterval)) := by
  subst h
  exact C.zoomGrid_reindex f C'

end CobordismLow.Sites.FoldChart

namespace CobordismLow.Sites

variable {d : Local.Index 2} {K : SSet.{0}}
  {τ : K ⟶ (CobordismLow.Opens.fieldBord labelType).obj d}
  (C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), FoldChart (familyOf τ x))

/-- **Zooming onto the saddles.** A map into the bordisms with a chart at every simplex deforms
through pieces keeping the centres to one whose intervals of the first time lie where the profile
is above the lower end of the box. -/
def saddleZoom : Sweep K ((CobordismLow.Opens.fieldBord labelType).obj d) :=
  Sweep.ofGrid τ (fun _ x ↦ (C x).zoomGrid)
    (fun _ _ f x ↦ FoldChart.zoomGrid_of_eq f.unop (NatTrans.naturality_apply τ f x) (C x)
      (C (K.map f x)))
    (fun _ x ↦ (C x).zoomGrid_span_bounds)
    fun _ x q _ hz hspan r j hj ↦ (C x).surjects_zoomGrid q hz hspan r j hj

/-- The deformed families are pieces keeping the centres. -/
theorem saddleZoom_piece {L : SimplexCategoryᵒᵖ} (x : K.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b,
      Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    Stage.IsPiece 0 (familyOf τ x) (a := L.unop) (b := ⦋b⦌)
      ((saddleZoom C).value x w) (ContinuousMap.fst.comp w) :=
  isPiece_regrid _

/-- The times of the centres lie in the zoomed box. -/
theorem centreTimes_mem_span {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    (q : Canon.TopologicalSimplex L.unop.len × unitInterval) :
    ((C x).centrePoint q.1).1.2 ∈ (C x).zoomGrid.span q := by
  obtain ⟨h₀, h₁⟩ := (C x).time_centrePoint q.1
  obtain ⟨⟨h₂, h₃⟩, h₄, h₅⟩ := (C x).centre_mem_box q.1
  intro r
  fin_cases r
  · have hΛ := ((C x).zoomFactor_mem 0 q).1
    change ((C x).centrePoint q.1).1.2 0 ∈ Ioo
      ((C x).centre q.1 + (C x).zoomFactor 0 q * (_ - (C x).centre q.1))
      ((C x).centre q.1 + (C x).zoomFactor 0 q * (_ - (C x).centre q.1))
    rw [h₀]
    exact ⟨add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hΛ (sub_neg.2 h₂)),
      lt_add_of_pos_right _ (mul_pos hΛ (sub_pos.2 h₃))⟩
  · have hΛ := ((C x).zoomFactor_mem 1 q).1
    change ((C x).centrePoint q.1).1.2 1 ∈ Ioo
      ((C x).value₀ q.1 + (C x).zoomFactor 1 q * (_ - (C x).value₀ q.1))
      ((C x).value₀ q.1 + (C x).zoomFactor 1 q * (_ - (C x).value₀ q.1))
    rw [h₁]
    exact ⟨add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hΛ (sub_neg.2 h₄)),
      lt_add_of_pos_right _ (mul_pos hΛ (sub_pos.2 h₅))⟩

variable {β : Fin (Bridge.toCanonGamma.obj d.1).card}
  {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}

/-- Saddles of one part and slots stay such. -/
theorem saddleZoom_mem {L : SimplexCategoryᵒᵖ} (x : K.obj L)
    (h : IsSaddleAt β θ (familyOf τ x)) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b,
      Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    (saddleZoom C).value x w ∈ (saddlePart d β θ).obj (op ⦋b⦌) := by
  have hp := saddleZoom_piece C x w
  have hcentre : ∀ (e : Bordism.Ambient 2) (s : Canon.TopologicalSimplex b),
      (e, (w s).1) ∈ criticalPoints (familyOf τ x).family 1 →
        timeParam ((e, s) : Point 2 b) ∈ ((C x).zoomGrid.grid w).box ∧
          e = ((C x).centrePoint (w s).1).1 := fun e s he ↦ by
    have hc : e = ((C x).centrePoint (w s).1).1 :=
      congrArg Prod.fst ((C x).eq_centrePoint he)
    exact ⟨(MovingGrid.mem_box_grid _ _).2 (hc ▸ centreTimes_mem_span C x (w s) :), hc⟩
  have hreg := isRegridding_of_movingGrid τ (fun _ y ↦ (C y).zoomGrid) (x := x)
    (C x).zoomGrid_span_bounds (fun q _ hz hs r j hj ↦ (C x).surjects_zoomGrid q hz hs r j hj)
    (b := ⦋b⦌) w
  obtain ⟨hτ, hiff⟩ := h.toIsSaddleFamily.piece hp fun e s he ↦
    (mem_total_regridFamily_iff hreg).2 ⟨(hcentre e s he).1, he.1⟩
  refine ⟨hτ, fun p hp' ↦ ?_, fun p hp' r ↦ ?_⟩
  · have he := (hiff p.1 p.2).1 hp'
    exact ⟨(hcentre _ _ he).1, h.mem_part _ he⟩
  · have he := (hiff p.1 p.2).1 hp'
    obtain ⟨-, hc⟩ := hcentre p.1 p.2 he
    rw [← h.slot_eq _ he r]
    have ht : p.1.2 r = (C x).centreTimes r (w p.2).1 := by
      rw [hc]
      obtain ⟨h₀, h₁⟩ := (C x).time_centrePoint (w p.2).1
      fin_cases r
      · exact h₀
      · exact h₁
    refine OrderHom.ext _ _ (funext fun j ↦ ?_)
    change (if p.1.2 r < _ + _ * (_ - _) then (1 : Fin 2) else 0) =
      if p.1.2 r < _ then (1 : Fin 2) else 0
    refine if_congr ?_ rfl rfl
    have hΛ := ((C x).zoomFactor_mem r (w p.2)).1
    simp only [ht, ContinuousMap.comp_apply, ContinuousMap.fst_apply, lt_add_iff_pos_right,
      mul_pos_iff_of_pos_left hΛ, sub_pos]
    rfl

/-- The deformation starts at the given map. -/
theorem saddleZoom_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (saddleZoom C).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = τ.app L x := by
  have hgrid : (C x).zoomGrid.grid ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (familyOf τ x).family.intervals := by
    funext r
    ext1 <;> funext j s <;> fin_cases r <;>
      simp [FoldChart.zoomGrid, MovingGrid.zoom, MovingGrid.grid, FoldChart.zoomFactor,
        FoldChart.centreTimes, gridOf]
  have h : IsRegridding (familyOf τ x) (a := L.unop) (ContinuousMap.id _)
      (familyOf τ x).family.intervals :=
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ hp i j hj ↦
      ((familyOf τ x).family.isBordismFamily_total.submersive _ hp i j hj :)⟩
  refine Eq.trans ?_ (regrid_self h)
  show regrid _ = regrid h
  congr 1

end CobordismLow.Sites
